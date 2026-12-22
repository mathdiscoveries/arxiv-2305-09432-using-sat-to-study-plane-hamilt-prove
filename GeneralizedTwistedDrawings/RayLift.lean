/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayInput
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)

lemma dirInj (i j : Fin n) (h : i < j) :
    Function.Injective (fun t => (A.arc i j h t).1) :=
  fun _ _ e => A.inj i j h (A.ray i j h _ _ e)

lemma strict : StrictMono A.θ := by
  intro i j h
  refine lt_of_le_of_ne (A.ordered h.le) fun e => zero_ne_one (A.dirInj i j h ?_)
  simp [A.start, A.finish, e]

lemma anglePos (hn : 3 ≤ n) (i : Fin n) : 0 < A.θ i := by
  refine lt_of_le_of_ne (A.angles i).1 fun e => ?_
  have ex : ∃ j : Fin n, i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun a => by have : i.val = 1 := congrArg Fin.val a; omega⟩
    · exact ⟨⟨0, by omega⟩, fun a => hi (congrArg Fin.val a)⟩
  obtain ⟨j, ne⟩ := ex
  rcases ne.lt_or_gt with h|h
  · obtain ⟨t, ht, et⟩ := A.common i j h
    exact ht.2.ne (A.dirInj i j h (by simp [A.finish, ← e, et]))
  · obtain ⟨t, ht, et⟩ := A.common j i h
    exact ht.1.ne (A.dirInj j i h (by simp [A.start, ← e, et]))

lemma icoExp : InjOn Circle.exp (Ico 0 τ) :=
  Circle.exp_injOn_Ico (by simp)

lemma span (i j : Fin n) : A.θ j ≤ A.θ i + τ := by
  linarith [(A.angles i).1, (A.angles j).2]

lemma paramExists (i j : Fin n) (h : i < j) :
    ∃ φ : unitInterval ≃ₜ Icc (A.θ j) (A.θ i + τ),
      StrictMono φ ∧ ∀ t, Circle.exp (φ t).val = (A.arc i j h t).1 := by
  let d : C(unitInterval, Circle) := ⟨_, (A.cont i j h).fst⟩
  have hd : d 0 = Circle.exp (A.θ j) := by simp [d, A.start]
  let f := Circle.isCoveringMap_exp.liftPath d (A.θ j) hd
  have hf (t) : Circle.exp (f t) = (A.arc i j h t).1 :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts d (A.θ j) hd) t
  have f0 : f 0 = A.θ j := Circle.isCoveringMap_exp.liftPath_zero ..
  have f1 : Circle.exp (f 1) = Circle.exp (A.θ i) := by rw [hf, A.finish]
  have fi : Function.Injective f := by
    intro x y e
    apply A.dirInj i j h
    exact (hf x).symm.trans ((congrArg Circle.exp e).trans (hf y))
  have hit (t) (e : Circle.exp (f t) = Circle.exp (A.θ i)) : t = 1 :=
    A.dirInj i j h ((hf t).symm.trans (e.trans (f1.symm.trans (hf 1))))
  have fm : StrictMono f := by
    rcases f.continuous.strictMono_of_inj_boundedOrder' fi with m|m
    · exact m
    have low : A.θ i ≤ f 1 := by
      by_contra! lt
      obtain ⟨t, _, et⟩ := intermediate_value_Icc' (zero_le_one : (0 : unitInterval) ≤ 1)
        f.continuous.continuousOn (show A.θ i ∈ Icc (f 1) (f 0) from
          ⟨lt.le, by rw [f0]; exact (A.strict h).le⟩)
      exact lt.ne (by rw [← hit t (congrArg Circle.exp et), et])
    obtain ⟨t, ht, et⟩ := A.common i j h
    have pl := low.trans_lt (m ht.2)
    have pu := m ht.1
    rw [f0] at pu
    have eq : f t = 0 := icoExp
      ⟨(A.angles i).1.trans pl.le, pu.trans (A.angles j).2⟩
      ⟨le_rfl, by positivity⟩ (by rw [hf, et, Circle.exp_zero])
    linarith [(A.angles i).1]
  have endval : f 1 = A.θ i + τ := by
    rcases lt_or_ge (f 1) (A.θ i + τ) with lt|le
    · have gt := fm (zero_lt_one : (0 : unitInterval) < 1)
      rw [f0] at gt
      have gi := (A.strict h).trans gt
      have inj := Circle.exp_injOn_Icc (show f 1 - A.θ i < τ by linarith)
      exact False.elim (gi.ne (inj ⟨le_rfl, gi.le⟩ ⟨gi.le, le_rfl⟩ f1.symm))
    obtain ⟨t, _, et⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      f.continuous.continuousOn (show A.θ i + τ ∈ Icc (f 0) (f 1) from
        ⟨by rw [f0]; exact A.span i j, le⟩)
    rwa [hit t (by rw [et, Circle.exp_add_two_pi])] at et

  let g : unitInterval → Icc (A.θ j) (A.θ i + τ) := fun t => ⟨f t,
    by rw [← f0, ← endval]; exact ⟨fm.monotone (bot_le : (0 : unitInterval) ≤ t),
      fm.monotone (le_top : t ≤ (1 : unitInterval))⟩⟩
  have gm : StrictMono g := fun _ _ e => fm e
  have gs : Function.Surjective g := by
    intro x
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      f.continuous.continuousOn (show x.val ∈ Icc (f 0) (f 1) by rw [f0, endval]; exact x.property)
    exact ⟨t, Subtype.ext ht⟩
  let e := Equiv.ofBijective g ⟨gm.injective, gs⟩
  have ec : Continuous e := f.continuous.subtype_mk _
  exact ⟨ec.homeoOfEquivCompactToT2, gm, hf⟩

def param (i j : Fin n) (h : i < j) := (A.paramExists i j h).choose

def timeAt (i j : Fin n) (h : i < j) (x : ℝ) :=
  (A.param i j h).symm (projIcc _ _ (A.span i j) x)

def rad (i j : Fin n) (h : i < j) (x : ℝ) := (A.arc i j h (A.timeAt i j h x)).2

lemma radCont (i j : Fin n) (h : i < j) : Continuous (A.rad i j h) :=
  (A.cont i j h).snd.comp ((A.param i j h).symm.continuous.comp continuous_projIcc)

lemma graph (i j : Fin n) (h : i < j) {x : ℝ} (hx : x ∈ Icc (A.θ j) (A.θ i + τ)) :
    A.arc i j h (A.timeAt i j h x) = (Circle.exp x, A.rad i j h x) := by
  refine Prod.ext ?_ rfl
  rw [← (A.paramExists i j h).choose_spec.2]
  change Circle.exp (A.param i j h ((A.param i j h).symm _)).val = Circle.exp x
  rw [Homeomorph.apply_symm_apply, projIcc_of_mem _ hx]

lemma timeLt (i j : Fin n) (h : i < j) {x y : ℝ}
    (hx : x ∈ Icc (A.θ j) (A.θ i + τ)) (hy : y ∈ Icc (A.θ j) (A.θ i + τ))
    (e : x < y) : A.timeAt i j h x < A.timeAt i j h y := by
  have m : StrictMono (A.param i j h) := (A.paramExists i j h).choose_spec.1
  rw [← m.lt_iff_lt, timeAt, timeAt, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
    projIcc_of_mem _ hx, projIcc_of_mem _ hy]
  exact e
