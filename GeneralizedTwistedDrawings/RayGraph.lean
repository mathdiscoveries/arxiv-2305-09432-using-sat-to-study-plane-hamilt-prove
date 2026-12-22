/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayLift

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)


lemma reprArc (i j : Fin n) (h : i < j) (t : unitInterval) :
    A.arc i j h t = (Circle.exp (A.param i j h t).val, A.rad i j h (A.param i j h t).val) := by
  have e := A.graph i j h (A.param i j h t).property
  rwa [timeAt, projIcc_of_mem _ (A.param i j h t).property,
    Homeomorph.symm_apply_apply] at e

def vertex (v : Fin n) := (Circle.exp (A.θ v), A.r v)

lemma endpoint {i j : Fin n} (h : i < j) {v : Fin n} :
    A.vertex v ∈ range (A.arc i j h) ↔ v = i ∨ v = j := by
  constructor
  · rintro ⟨t, ht⟩
    rcases (bot_le : (0 : unitInterval) ≤ t).eq_or_lt with e|e
    · right
      change 0 = t at e
      rw [← e, A.start] at ht
      exact A.strict.injective (icoExp (A.angles v) (A.angles j) (congrArg Prod.fst ht.symm))
    rcases (le_top : t ≤ (1 : unitInterval)).eq_or_lt with d|d
    · left
      change t = 1 at d
      rw [d, A.finish] at ht
      exact A.strict.injective (icoExp (A.angles v) (A.angles i) (congrArg Prod.fst ht.symm))
    exact (A.avoid i j h v t ⟨e,d⟩ ht).elim
  · rintro (rfl|rfl)
    · exact ⟨1, A.finish ..⟩
    · exact ⟨0, A.start ..⟩

lemma uniqueR {i j : Fin n} (h : i < j) {x : Circle} {y z : ℝ}
    (p : (x,y) ∈ range (A.arc i j h)) (q : (x,z) ∈ range (A.arc i j h)) : y = z := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := q
  exact congrArg Prod.snd (ha.symm.trans ((A.ray i j h a b (by rw [ha,hb])).trans hb))

def canon (i j : Fin n) (h : i < j) (x : ℝ) :=
  if x ≤ A.θ i then A.rad i j h (x + τ) else A.rad i j h x

lemma onCanon {i j : Fin n} (h : i < j) {x : ℝ} (hx : x ∈ Ico 0 τ)
    (act : x ≤ A.θ i ∨ A.θ j ≤ x) :
    (Circle.exp x, A.canon i j h x) ∈ range (A.arc i j h) := by
  unfold canon
  split
  next le =>
    have m : x + τ ∈ Icc (A.θ j) (A.θ i + τ) :=
      ⟨by linarith [hx.1, (A.angles j).2], by linarith⟩
    exact ⟨_, by simpa only [Circle.exp_add_two_pi] using A.graph i j h m⟩
  next ne =>
    have m : x ∈ Icc (A.θ j) (A.θ i + τ) :=
      ⟨act.resolve_left ne, by linarith [hx.2, (A.angles i).1]⟩
    exact ⟨_, A.graph i j h m⟩

lemma canonical {i j : Fin n} (h : i < j) {p : Circle × ℝ}
    (hp : p ∈ range (A.arc i j h)) :
    ∃ x ∈ Ico 0 τ, (x ≤ A.θ i ∨ A.θ j ≤ x) ∧ p.1 = Circle.exp x := by
  obtain ⟨t,rfl⟩ := hp
  rw [A.reprArc i j h t]
  obtain ⟨x,hx⟩ := A.param i j h t
  change ∃ a ∈ Ico 0 τ, _ ∧ Circle.exp x = Circle.exp a
  rcases lt_or_ge x τ with lt|le
  · exact ⟨x, ⟨(A.angles j).1.trans hx.1, lt⟩, .inr hx.1, rfl⟩
  exact ⟨x - τ, ⟨by linarith, by linarith [hx.2,(A.angles i).2]⟩,
    .inl (by linarith [hx.2]), (Circle.periodic_exp.sub_eq x).symm⟩

lemma inner {i j : Fin n} (h : i < j) {x y : ℝ} (hx : x ∈ Ico 0 τ)
    (hi : x ≠ A.θ i) (hj : x ≠ A.θ j) (hp : (Circle.exp x,y) ∈ range (A.arc i j h)) :
    ∃ t ∈ Ioo (0 : unitInterval) 1, A.arc i j h t = (Circle.exp x,y) := by
  obtain ⟨t,ht⟩ := hp
  refine ⟨t, ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_⟩, ht⟩
  · intro e
    change 0 = t at e
    rw [← e, A.start] at ht
    exact hj (icoExp hx (A.angles j) (congrArg Prod.fst ht.symm))
  · intro e
    change t = 1 at e
    rw [e, A.finish] at ht
    exact hi (icoExp hx (A.angles i) (congrArg Prod.fst ht.symm))

lemma interior {i j k l : Fin n} (h : i < j) (g : k < l)
    (a : i ≠ k) (b : i ≠ l) (c : j ≠ k) (d : j ≠ l)
    {t : ℝ} (ht : t ∈ Icc (A.θ j) (A.θ i + τ))
    (p : (Circle.exp t, A.rad i j h t) ∈ range (A.arc k l g)) :
    t ∈ Ioo (A.θ j) (A.θ i + τ) := by
  have eq := A.graph i j h ht
  constructor
  · refine lt_of_le_of_ne ht.1 fun e => ?_
    subst t
    have r := A.uniqueR h ⟨_,eq⟩ ⟨0,A.start ..⟩
    rw [r] at p
    exact ((A.endpoint g).mp p).elim c d
  · refine lt_of_le_of_ne ht.2 fun e => ?_
    subst t
    rw [Circle.exp_add_two_pi] at eq p
    have r := A.uniqueR h ⟨_,eq⟩ ⟨1,A.finish ..⟩
    rw [r] at p
    exact ((A.endpoint g).mp p).elim a b
