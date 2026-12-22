/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayBox

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)


def down (p : ℝ × ℝ) := (Circle.exp p.1, p.2)

lemma downCont : Continuous down :=
  (Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd

lemma vertexIff (hn : 3 ≤ n) (p : ℝ × ℝ) (v : Fin n) :
    (A.polar hn).OnVertex v p ↔ down p = A.vertex v := by
  change (∃ k : ℤ, p.1 = A.θ v + k * τ ∧ p.2 = A.r v) ↔
    (Circle.exp p.1,p.2) = (Circle.exp (A.θ v), A.r v)
  rw [Prod.mk.injEq,Circle.exp_eq_exp,exists_and_right]

lemma edgeIff (hn : 3 ≤ n) (p : ℝ × ℝ) (i j : Fin n) (h : i < j) :
    (A.polar hn).OnEdge i j h p ↔ down p ∈ range (A.arc i j h) := by
  constructor
  · rintro ⟨k,m,r⟩
    refine ⟨_,(A.graph i j h m).trans (Prod.ext ?_ r.symm)⟩
    exact (Circle.exp_eq_exp.mpr ⟨k,sub_add_cancel _ _ |>.symm⟩).symm
  · rintro ⟨t,e⟩
    rw [A.reprArc] at e
    have d : Circle.exp p.1 = Circle.exp (A.param i j h t).val := congrArg Prod.fst e.symm
    obtain ⟨k,eq⟩ := Circle.exp_eq_exp.mp d
    refine ⟨k,?_,?_⟩ <;> rw [eq,add_sub_cancel_right]
    · exact (A.param i j h t).property
    exact congrArg Prod.snd e.symm

lemma freeIff (hn : 3 ≤ n) (p : ℝ × ℝ) :
    down p ∈ A.free ↔ 0 < p.2 ∧ ¬ (A.polar hn).OnDrawing p := by
  simp only [free,mem_ofPred_eq,PolarGTDrawing.OnDrawing,A.vertexIff hn,A.edgeIff hn,
    not_or,not_exists,ne_eq]
  rfl

def region (P : Pole) (p : Circle × ℝ) : Prop :=
  match P with
  | .origin => 0 < p.2 ∧ (∀ i, p.2 < A.r i) ∧ ∀ i j h t, p.2 < (A.arc i j h t).2
  | .infinity => (∀ i, A.r i < p.2) ∧ ∀ i j h t, (A.arc i j h t).2 < p.2

lemma boundaryIff (P : Pole) (v : Fin n) :
    A.boundary P v ↔ A.vertex v ∈ closure {q | ∃ p, A.region P p ∧ JoinedIn A.free p q} := by
  cases P <;> rfl

lemma regionIff (hn : 3 ≤ n) (P : Pole) (p : ℝ × ℝ) :
    (A.polar hn).InPoleRegion P p ↔ A.region P (down p) := by
  cases P
  · constructor
    · rintro ⟨a,b,c⟩
      refine ⟨a,b,fun i j h t => ?_⟩
      rw [A.reprArc]
      exact c i j h _ (A.param i j h t).property
    · rintro ⟨a,b,c⟩
      exact ⟨a,b,fun i j h x _ => c i j h (A.timeAt i j h x)⟩
  · constructor
    · rintro ⟨b,c⟩
      refine ⟨b,fun i j h t => ?_⟩
      rw [A.reprArc]
      exact c i j h _ (A.param i j h t).property
    · rintro ⟨b,c⟩
      exact ⟨b,fun i j h x _ => c i j h (A.timeAt i j h x)⟩

lemma projectAccess (hn : 3 ≤ n) (P : Pole) (v : Fin n)
    (hp : (A.polar hn).IncidentWithPoleCell P v) : A.boundary P v := by
  obtain ⟨γ,c,pos,start,stop,off⟩ := hp
  let f := down ∘ γ
  have cf : ContinuousOn f (Icc (0 : ℝ) 1) := downCont.comp_continuousOn c
  rw [A.boundaryIff, ← (A.vertexIff hn _ _).mp stop]
  have cl : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  apply ((cf 1 (right_mem_Icc.mpr zero_le_one)).mono Ico_subset_Icc_self).mem_closure cl
  intro t ht
  refine ⟨_,(A.regionIff hn P _).mp start,?_⟩
  have m : MapsTo (fun u => u*t) (Icc (0 : ℝ) 1) (Ico (0 : ℝ) 1) := by
    intro u hu
    exact ⟨mul_nonneg hu.1 ht.1,(mul_le_of_le_one_left ht.1 hu.2).trans_lt ht.2⟩
  refine JoinedIn.ofLine (cf.comp (continuous_id.mul continuous_const).continuousOn
    (m.mono_right Ico_subset_Icc_self)) (by simp [f]) (by simp) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact (A.freeIff hn _).mpr ⟨pos _ (Ico_subset_Icc_self (m hu)),off _ (m hu)⟩

lemma liftAccess (hn : 3 ≤ n) (P : Pole) (v : Fin n) {p : Circle × ℝ}
    (reg : A.region P p) (γ : Path p (A.vertex v))
    (off : ∀ t : unitInterval, t < 1 → γ t ∈ A.free) :
    (A.polar hn).IncidentWithPoleCell P v := by
  let d : C(unitInterval,Circle) := ⟨_,γ.continuous.fst⟩
  obtain ⟨x,hx⟩ := Circle.exp_surjective (d 0)
  let z := Circle.isCoveringMap_exp.liftPath d x hx.symm
  let f : unitInterval → ℝ × ℝ := fun t => (z t,(γ t).2)
  have cf : Continuous f := z.continuous.prodMk γ.continuous.snd
  have df (t) : down (f t) = γ t :=
    Prod.ext (congrFun (Circle.isCoveringMap_exp.liftPath_lifts d x hx.symm) t) rfl
  let g := f ∘ projIcc 0 1 zero_le_one
  have dg (t) (ht : t ∈ Icc (0 : ℝ) 1) : down (g t) = γ ⟨t,ht⟩ := by
    simp only [g,Function.comp_apply,projIcc_of_mem _ ht]
    exact df _
  have d0 : down (g 0) = p := (dg 0 (left_mem_Icc.mpr zero_le_one)).trans γ.source
  have d1 : down (g 1) = A.vertex v := (dg 1 (right_mem_Icc.mpr zero_le_one)).trans γ.target
  have good (t) (ht : t ∈ Ico (0 : ℝ) 1) : down (g t) ∈ A.free := by
    rw [dg _ (Ico_subset_Icc_self ht)]
    exact off _ ht.2
  refine ⟨g,(cf.comp continuous_projIcc).continuousOn,?_,
    (A.regionIff hn P _).mpr (by rwa [d0]),(A.vertexIff hn _ _).mpr d1,
    fun t ht => ((A.freeIff hn _).mp (good t ht)).2⟩
  intro t ht
  rcases ht.2.eq_or_lt with e|e
  · subst t
    change 0 < (down (g 1)).2
    rw [d1]
    exact A.radius v
  exact (good t ⟨ht.1,e⟩).1
