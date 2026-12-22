/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayPolar
public import GeneralizedTwistedDrawings.RaySector

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)


def free := {p : Circle × ℝ | 0 < p.2 ∧
    (∀ i, p ≠ A.vertex i) ∧ ∀ i j h, p ∉ range (A.arc i j h)}

def spoke (v i j : Fin n) (x : ℝ) : Prop :=
  (v = i ∧ x ≤ A.θ v) ∨ (v = j ∧ A.θ v ≤ x)

def branch (v i j : Fin n) (h : i < j) (x : ℝ) :=
  A.rad i j h (if v = i then x + τ else x)

lemma branchCont (v i j : Fin n) (h : i < j) : Continuous (A.branch v i j h) := by
  unfold branch
  by_cases e : v = i
  · simp only [ite_eq_left e]
    exact (A.radCont i j h).comp (continuous_id.add continuous_const)
  simp only [ite_eq_right e]
  exact A.radCont i j h

lemma branchMem {v i j : Fin n} (h : i < j) {x : ℝ} (hx : x ∈ Ico 0 τ)
    (s : A.spoke v i j x) :
    (Circle.exp x, A.branch v i j h x) ∈ range (A.arc i j h) := by
  rcases s with ⟨rfl,le⟩|⟨rfl,le⟩
  · simpa [canon,branch,le] using A.onCanon h hx (.inl le)
  · simpa [canon,branch,h.ne', (h |> A.strict |>.trans_le le).not_ge] using
      A.onCanon h hx (.inr le)

lemma branchEnd {v i j : Fin n} (h : i < j) (s : v = i ∨ v = j) :
    A.branch v i j h (A.θ v) = A.r v :=
  A.uniqueR h (A.branchMem h (A.angles v) (s.imp (fun e => ⟨e,le_rfl⟩)
    (fun e => ⟨e,le_rfl⟩))) ((A.endpoint h).mpr s)

lemma localBox (hn : 3 ≤ n) (v : Fin n) :
    ∃ a b l u : ℝ, A.θ v ∈ Ioo a b ∧ A.r v ∈ Ioo l u ∧
      (∀ y ∈ Ioo l u, 0 < y) ∧ ∀ x ∈ Ioo a b, x ∈ Ico 0 τ ∧
        (∀ i j h, A.spoke v i j x → A.branch v i j h x ∈ Ioo l u) ∧
        ∀ y ∈ Ioo l u, ∀ i j h, (Circle.exp x,y) ∈ range (A.arc i j h) → A.spoke v i j x := by
  have ev : ∀ᶠ p in 𝓝 (A.vertex v), 0 < p.2 ∧
      ∀ i j h, p ∈ range (A.arc i j h) → v = i ∨ v = j := by
    refine ((continuous_snd.continuousAt (x := A.vertex v)).eventually
      (isOpen_Ioi.eventually_mem (show (A.vertex v).2 ∈ Ioi (0 : ℝ) from A.radius v))).and ?_
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun h => ?_
    by_cases inc : v = i ∨ v = j
    · exact Eventually.of_forall fun _ _ => inc
    have closed := (isCompact_range (A.cont i j h)).isClosed
    exact (closed.isOpen_compl.eventually_mem (mt (A.endpoint h).mp inc)).mono
      fun _ ne e => (ne e).elim
  obtain ⟨X,hX,Y,hY,small⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨l,u,rv,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hY
  have around : ∀ᶠ x in 𝓝 (A.θ v), x ∈ Ioo 0 τ ∧ Circle.exp x ∈ X ∧
      (∀ i, (i < v → A.θ i < x) ∧ (v < i → x < A.θ i)) ∧
      ∀ i j h, (v = i ∨ v = j) → A.branch v i j h x ∈ Ioo l u := by
    refine (isOpen_Ioo.eventually_mem ⟨A.anglePos hn v,(A.angles v).2⟩).and
      ((Circle.exp.continuous.continuousAt.eventually (eventually_mem_set.mpr hX)).and
        ((eventually_all.mpr fun i => ?_).and (eventually_all.mpr fun i =>
          eventually_all.mpr fun j => eventually_all.mpr fun h => ?_)))
    · exact (eventually_all.mpr fun e => isOpen_Ioi.eventually_mem (A.strict e)).and
        (eventually_all.mpr fun e => isOpen_Iio.eventually_mem (A.strict e))
    · refine eventually_all.mpr fun s => (A.branchCont v i j h).continuousAt.eventually
        (isOpen_Ioo.eventually_mem ?_)
      rwa [A.branchEnd h s]
  obtain ⟨a,b,av,subx⟩ := around.exists_Ioo_subset
  refine ⟨a,b,l,u,av,rv,fun y hy =>
    (small (show (Circle.exp (A.θ v),y) ∈ X ×ˢ Y from ⟨mem_of_mem_nhds hX,sub hy⟩)).1,?_⟩
  intro x hx
  obtain ⟨ic,xx,ord,br⟩ := subx hx
  refine ⟨Ioo_subset_Ico_self ic,fun i j h s => br i j h (s.imp And.left And.left),?_⟩
  intro y hy i j h mem
  obtain ⟨z,hz,act,ez⟩ := A.canonical h mem
  have eq := icoExp (Ioo_subset_Ico_self ic) hz ez
  subst z
  rcases (small (show (Circle.exp x,y) ∈ X ×ˢ Y from ⟨xx,sub hy⟩)).2 i j h mem with e|e
  · subst i
    exact .inl ⟨rfl,act.resolve_right ((ord j).2 h).not_ge⟩
  · subst j
    exact .inr ⟨rfl,act.resolve_left ((ord i).1 h).not_ge⟩

lemma freeOf (hn : 3 ≤ n) {p : Circle × ℝ} (pos : 0 < p.2)
    (off : ∀ i j h, p ∉ range (A.arc i j h)) : p ∈ A.free := by
  refine ⟨pos,?_,off⟩
  rintro v rfl
  by_cases e : v.val = 0
  · exact off v ⟨1,by omega⟩ (by change v.val < 1; omega) ⟨1,A.finish ..⟩
  exact off ⟨0,by omega⟩ v (by change 0 < v.val; omega) ⟨0,A.start ..⟩
