/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace GeneralizedTwistedDrawings.Sanity

open GeneralizedTwistedDrawings

/-!
# Hypothesis-Satisfiability Witnesses and Definition Sanity Tests

Provides:
1. Concrete models:
   - `emptyCS n : CrossSystem n` (no crossings),
   - `t5CS : CrossSystem 5` (standard twisted drawing `T_5`),
   - RayTriangle.drawing linearPolarGT3 (the corresponding parametrized arcs),
   - `linearPolarGT3 : PolarGTDrawing 3` (explicit linear polar generalized twisted drawing of `K_3`).
2. Canonical `∃ binders, True` hypothesis-satisfiability witnesses for all 8 compared theorems
   with outer input binders in `Challenge.lean` (A1, A1b and A4 have no outer input
   binders).
3. Dedicated affirmative and negative tests covering all 36 project-local definitions in
   `Challenge.lean` / `GeneralizedTwistedDrawings.Defs` and RayInput.
-/

/-! ## Concrete Witnesses -/

/-- Crossing-free abstract crossing system on `Fin n`. -/
def emptyCS (n : ℕ) : CrossSystem n where
  crosses _ _ := False
  symm h := h
  disjoint h _ _ := h
  nondeg h := False.elim h

/-- Standard twisted crossing system `T_5` on `Fin 5`. -/
def t5CS : CrossSystem 5 where
  crosses := standardT5Crosses
  symm := by
    rintro _ _ ⟨a, b, c, d, hab, hbc, hcd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨a, b, c, d, hab, hbc, hcd, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨a, b, c, d, hab, hbc, hcd, Or.inl ⟨rfl, rfl⟩⟩
  disjoint := by
    rintro _ _ ⟨a, b, c, d, hab, hbc, hcd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ v ⟨hv1, hv2⟩
    · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv2 with h | h <;> subst h <;> omega
    · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv2 with h | h <;> subst h <;> omega
  nondeg := by
    rintro _ _ ⟨a, b, c, d, hab, hbc, hcd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨fun h => by rw [Sym2.mk_isDiag_iff] at h; omega,
             fun h => by rw [Sym2.mk_isDiag_iff] at h; omega⟩
    · exact ⟨fun h => by rw [Sym2.mk_isDiag_iff] at h; omega,
             fun h => by rw [Sym2.mk_isDiag_iff] at h; omega⟩

theorem t5CS_locallyTwisted5 : LocallyTwisted5 t5CS := by
  intro S hS
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
  refine ⟨Function.Embedding.refl (Fin 5), fun i => by simp [hSuniv], fun a b c d hab hbc hcd => ?_⟩
  refine ⟨⟨a, b, c, d, hab, hbc, hcd, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨a', b', c', d', h1, h2, h3, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩
    · simp only [Function.Embedding.refl_apply] at he1 he2
      rw [Sym2.eq_iff] at he1 he2
      rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · simp only [Function.Embedding.refl_apply] at he1 he2
      rw [Sym2.eq_iff] at he1 he2
      rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨a', b', c', d', h1, h2, h3, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩
    · simp only [Function.Embedding.refl_apply] at he1 he2
      rw [Sym2.eq_iff] at he1 he2
      rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · simp only [Function.Embedding.refl_apply] at he1 he2
      rw [Sym2.eq_iff] at he1 he2
      rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Neighbor order `[1, 2, 3, 4]` at vertex `0` in `T_5`. -/
def t5Ord0 : Fin (5 - 1) ↪ Fin 5 :=
  ⟨fun i => i.succ, Fin.succ_injective 4⟩

theorem t5CS_validNeighborCut0 : IsValidNeighborCut t5CS 0 t5Ord0 := by
  refine ⟨fun i => Fin.succ_ne_zero i, ?_, ?_⟩
  · intro i j k hij hjk
    have hcr : t5CS.crosses s(0, t5Ord0 k) s(t5Ord0 i, t5Ord0 j) :=
      ⟨0, t5Ord0 i, t5Ord0 j, t5Ord0 k, Fin.succ_pos i,
        Fin.succ_lt_succ_iff.mpr hij, Fin.succ_lt_succ_iff.mpr hjk, Or.inl ⟨rfl, rfl⟩⟩
    have hno1 : ¬ t5CS.crosses s(0, t5Ord0 i) s(t5Ord0 j, t5Ord0 k) := by
      rintro ⟨a, b, c, d, h1, h2, h3, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩ <;>
        (rw [Sym2.eq_iff] at he1 he2;
         rcases he1 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rcases he2 with ⟨hC, hD⟩ | ⟨hC, hD⟩ <;>
           (have := congrArg Fin.val hA; have := congrArg Fin.val hB;
            have := congrArg Fin.val hC; have := congrArg Fin.val hD;
            simp only [t5Ord0, Function.Embedding.coeFn_mk, Fin.val_zero, Fin.val_succ] at *;
            have : i.1 < j.1 := hij; have : j.1 < k.1 := hjk;
            have : a.1 < b.1 := h1; have : b.1 < c.1 := h2; have : c.1 < d.1 := h3; omega))
    have hno2 : ¬ t5CS.crosses s(0, t5Ord0 j) s(t5Ord0 i, t5Ord0 k) := by
      rintro ⟨a, b, c, d, h1, h2, h3, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩ <;>
        (rw [Sym2.eq_iff] at he1 he2;
         rcases he1 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rcases he2 with ⟨hC, hD⟩ | ⟨hC, hD⟩ <;>
           (have := congrArg Fin.val hA; have := congrArg Fin.val hB;
            have := congrArg Fin.val hC; have := congrArg Fin.val hD;
            simp only [t5Ord0, Function.Embedding.coeFn_mk, Fin.val_zero, Fin.val_succ] at *;
            have : i.1 < j.1 := hij; have : j.1 < k.1 := hjk;
            have : a.1 < b.1 := h1; have : b.1 < c.1 := h2; have : c.1 < d.1 := h3; omega))
    exact ⟨Or.inr hcr, fun ⟨hL, _⟩ => hno1 hL, hno2⟩
  · intro a b c d hab hbc hcd
    have hno : ∀ p q r : Fin 4, p < q → q < r → ¬ t5CS.crosses s(0, t5Ord0 p) s(t5Ord0 q, t5Ord0 r) := by
      intro p q r hpq hqr
      rintro ⟨x, y, z, w, h1, h2, h3, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩ <;>
        (rw [Sym2.eq_iff] at he1 he2;
         rcases he1 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rcases he2 with ⟨hC, hD⟩ | ⟨hC, hD⟩ <;>
           (have := congrArg Fin.val hA; have := congrArg Fin.val hB;
            have := congrArg Fin.val hC; have := congrArg Fin.val hD;
            simp only [t5Ord0, Function.Embedding.coeFn_mk, Fin.val_zero, Fin.val_succ] at *;
            have : p.1 < q.1 := hpq; have : q.1 < r.1 := hqr;
            have : x.1 < y.1 := h1; have : y.1 < z.1 := h2; have : z.1 < w.1 := h3; omega))
    have h1 := hno a b d hab (lt_trans hbc hcd)
    have h2 := hno a c d (lt_trans hab hbc) hcd
    have h3 := hno a b c hab hbc
    have h4 := hno b c d hbc hcd
    have hadbc : t5CS.crosses s(t5Ord0 a, t5Ord0 d) s(t5Ord0 b, t5Ord0 c) :=
      ⟨t5Ord0 a, t5Ord0 b, t5Ord0 c, t5Ord0 d,
        Fin.succ_lt_succ_iff.mpr hab, Fin.succ_lt_succ_iff.mpr hbc,
        Fin.succ_lt_succ_iff.mpr hcd, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨⟨fun h => absurd h h1, fun h => absurd h h2⟩,
      fun _ => ⟨fun h => absurd h h1, fun h => absurd h h3⟩,
      fun _ => hadbc,
      fun hne => absurd ⟨fun h => absurd h h3, fun h => absurd h h4⟩ hne⟩

/-- Linear radial function for the explicit `PolarGTDrawing 3` witness. -/
noncomputable def linEdgeR3 (i j : Fin 3) (_ : i < j) (t : ℝ) : ℝ :=
  match (i.1, j.1) with
  | (0, 1) => 2 - 2 * (t - Real.pi) / (3 * Real.pi)
  | (0, 2) => 3 - 2 * (t - 3 * Real.pi / 2) / Real.pi
  | (1, 2) => 3 - 2 * (t - 3 * Real.pi / 2) / (3 * Real.pi)
  | _ => 1

noncomputable def linθ3 (i : Fin 3) : ℝ := ((i.1 : ℝ) + 1) * (Real.pi / 2)
def linR3 (i : Fin 3) : ℝ := (i.1 : ℝ) + 1

def linEdgeR3_adj_disjoint_pf :
    ∀ i₁ j₁ (h₁ : i₁ < j₁) i₂ j₂ (h₂ : i₂ < j₂),
      (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
      (i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂) →
      ∀ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        (α ≤ linθ3 i₁ ∨ linθ3 j₁ ≤ α) → (α ≤ linθ3 i₂ ∨ linθ3 j₂ ≤ α) →
        ¬ ((α = linθ3 i₁ ∨ α = linθ3 j₁) ∧ (α = linθ3 i₂ ∨ α = linθ3 j₂)) →
        (if α ≤ linθ3 i₁ then linEdgeR3 i₁ j₁ h₁ (α + 2 * Real.pi) else linEdgeR3 i₁ j₁ h₁ α) ≠
        (if α ≤ linθ3 i₂ then linEdgeR3 i₂ j₂ h₂ (α + 2 * Real.pi) else linEdgeR3 i₂ j₂ h₂ α) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  intro i₁ j₁ h₁ i₂ j₂ h₂ hne _ α hα ha₁ ha₂ hns heq
  fin_cases i₁ <;> fin_cases j₁ <;> first
    | exact absurd h₁ (by decide)
    | (fin_cases i₂ <;> fin_cases j₂ <;> first
        | exact absurd h₂ (by decide)
        | exact hne.elim (fun h => h rfl) (fun h => h rfl)
        | (simp [linθ3, linEdgeR3] at ha₁ ha₂ hns heq;
           split_ifs at heq <;>
           · first
               | (have : α = 0 + 1 * (Real.pi / 2) ∨ α = (0 + 1) * (Real.pi / 2) := by
                    field_simp [hpi_ne] at heq; linarith
                  exact (hns (Or.inl (by linarith))).1 (by linarith))
               | (field_simp [hpi_ne] at heq;
                  rcases ha₁ with h1 | h1 <;> rcases ha₂ with h2 | h2 <;>
                  first
                    | linarith [hα.1, hα.2]
                    | exact (hns (Or.inl (by linarith))).1 (by linarith)
                    | exact (hns (Or.inl (by linarith))).2 (by linarith)
                    | exact (hns (Or.inr (by linarith))).1 (by linarith)
                    | exact (hns (Or.inr (by linarith))).2 (by linarith))))

/-- Explicit linear polar generalized twisted drawing of `K_3`. -/
noncomputable def linearPolarGT3 : PolarGTDrawing 3 where
  θ := linθ3
  r := linR3
  θ_pos := fun i => by
    have hpi := Real.pi_pos
    fin_cases i <;> simp [linθ3] <;> linarith
  θ_lt_two_pi := fun i => by
    have hpi := Real.pi_pos
    fin_cases i <;> simp [linθ3] <;> linarith
  θ_strictMono := fun i j hij => by
    have hpi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> simp [linθ3] at hij ⊢ <;> linarith
  r_pos := fun i => by fin_cases i <;> simp [linR3] <;> norm_num
  edgeR := linEdgeR3
  edgeR_cont := fun i j h => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | (unfold linEdgeR3; dsimp only; fun_prop)
  edgeR_pos := fun i j h t ht => by
    have hpi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | (simp [linθ3, linEdgeR3] at ht ⊢; field_simp; linarith [ht.1, ht.2, hpi])
  edgeR_start := fun i j h => by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | (simp [linθ3, linR3, linEdgeR3]; field_simp [hpi_ne]; ring)
  edgeR_end := fun i j h => by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | (simp [linθ3, linR3, linEdgeR3]; field_simp [hpi_ne]; ring)
  avoid_vertex := fun i j h k hki hkj => by
    have hpi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd h (by decide)
      | exact absurd rfl hki
      | exact absurd rfl hkj
      | (constructor <;> intro hlt <;> first
           | exact absurd hlt (by decide)
           | (simp [linθ3, linR3, linEdgeR3];
              intro heq; field_simp [hpi_ne] at heq; linarith))
  adj_disjoint := linEdgeR3_adj_disjoint_pf
  disjoint_at_most_one := fun i₁ j₁ h₁ i₂ j₂ h₂ h12 h14 h32 h34 => by
    exfalso
    have := i₁.2; have := j₁.2; have := i₂.2; have := j₂.2
    have : i₁.1 ≠ i₂.1 := fun h => h12 (Fin.ext h)
    have : i₁.1 ≠ j₂.1 := fun h => h14 (Fin.ext h)
    have : j₁.1 ≠ i₂.1 := fun h => h32 (Fin.ext h)
    have : j₁.1 ≠ j₂.1 := fun h => h34 (Fin.ext h)
    have : i₁.1 < j₁.1 := h₁; have : i₂.1 < j₂.1 := h₂
    omega
  proper_crossing := fun i₁ j₁ h₁ i₂ j₂ h₂ h12 h14 h32 h34 => by
    exfalso
    have := i₁.2; have := j₁.2; have := i₂.2; have := j₂.2
    have : i₁.1 ≠ i₂.1 := fun h => h12 (Fin.ext h)
    have : i₁.1 ≠ j₂.1 := fun h => h14 (Fin.ext h)
    have : j₁.1 ≠ i₂.1 := fun h => h32 (Fin.ext h)
    have : j₁.1 ≠ j₂.1 := fun h => h34 (Fin.ext h)
    have : i₁.1 < j₁.1 := h₁; have : i₂.1 < j₂.1 := h₂
    omega
  no_triple_crossing := fun i₁ j₁ h₁ i₂ j₂ h₂ _ _ _ h12 _ _ α hα hni1 hnj1 hni2 hnj2 _ _ ha₁ ha₂ _ h => by
    have hadj : i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂ := by
      by_contra hno; push Not at hno
      have := i₁.2; have := j₁.2; have := i₂.2; have := j₂.2
      have : i₁.1 ≠ i₂.1 := fun h => hno.1 (Fin.ext h)
      have : i₁.1 ≠ j₂.1 := fun h => hno.2.1 (Fin.ext h)
      have : j₁.1 ≠ i₂.1 := fun h => hno.2.2.1 (Fin.ext h)
      have : j₁.1 ≠ j₂.1 := fun h => hno.2.2.2 (Fin.ext h)
      have : i₁.1 < j₁.1 := h₁; have : i₂.1 < j₂.1 := h₂
      omega
    have hns : ¬ ((α = linθ3 i₁ ∨ α = linθ3 j₁) ∧ (α = linθ3 i₂ ∨ α = linθ3 j₂)) := by
      rintro ⟨hL | hL, _⟩
      · exact hni1 hL
      · exact hnj1 hL
    exact linEdgeR3_adj_disjoint_pf i₁ j₁ h₁ i₂ j₂ h₂ h12 hadj α hα ha₁ ha₂ hns h.1

/-! Reparametrize the linear triangle by time on the unit interval. -/
noncomputable section
open Set
namespace RayTriangle
variable (D : PolarGTDrawing 3)
local notation "τ" => (2 * Real.pi)

def angle (i j : Fin 3) (t : unitInterval) : ℝ :=
  D.θ j + t.val * (D.θ i + τ - D.θ j)

lemma gap (D : PolarGTDrawing 3) (i j : Fin 3) : 0 < D.θ i + τ - D.θ j := by
  linarith [D.θ_pos i, D.θ_lt_two_pi j]

lemma bounds (D : PolarGTDrawing 3) (i j : Fin 3) (t : unitInterval) :
    angle D i j t ∈ Icc (D.θ j) (D.θ i + τ) := by
  unfold angle
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg t.property.1 (gap D i j).le)
  · linarith [mul_le_mul_of_nonneg_right t.property.2 (gap D i j).le]

def arc (i j : Fin 3) (h : i < j) (t : unitInterval) : Circle × ℝ :=
  (Circle.exp (angle D i j t), D.edgeR i j h (angle D i j t))

lemma dir (D : PolarGTDrawing 3) (i j : Fin 3) (h : i < j) {s t : unitInterval}
    (e : (arc D i j h s).1 = (arc D i j h t).1) : s = t := by
  have mem (a : unitInterval) : angle D i j a ∈ Ico (D.θ j) (D.θ j + τ) :=
    ⟨(bounds D i j a).1, (bounds D i j a).2.trans_lt (by linarith [D.θ_strictMono h])⟩
  have eq := Circle.exp_injOn_Ico (by linarith) (mem s) (mem t) e
  exact Subtype.ext (mul_right_cancel₀ (gap D i j).ne' (add_left_cancel eq))

lemma canonical (D : PolarGTDrawing 3) {i j : Fin 3} (h : i < j) (t : unitInterval) :
    ∃ x ∈ Ico 0 τ, (x ≤ D.θ i ∨ D.θ j ≤ x) ∧
      arc D i j h t = (Circle.exp x, D.radAt i j h x) := by
  have b := bounds D i j t
  rcases lt_or_ge (angle D i j t) τ with lt|ge
  · refine ⟨_, ⟨(D.θ_pos j).le.trans b.1,lt⟩, .inr b.1, ?_⟩
    simp only [arc, PolarGTDrawing.radAt, ite_eq_right ((D.θ_strictMono h).trans_le b.1).not_ge]
  · have le : angle D i j t - τ ≤ D.θ i := by linarith [b.2]
    refine ⟨_, ⟨sub_nonneg.mpr ge, le.trans_lt (D.θ_lt_two_pi i)⟩, .inl le, ?_⟩
    simp only [arc, PolarGTDrawing.radAt, ite_eq_left le, sub_add_cancel, Circle.periodic_exp.sub_eq]

lemma start (D : PolarGTDrawing 3) (i j : Fin 3) (h : i < j) :
    arc D i j h 0 = (Circle.exp (D.θ j), D.r j) := by
  simp [arc, angle, D.edgeR_start]

lemma finish (D : PolarGTDrawing 3) (i j : Fin 3) (h : i < j) :
    arc D i j h 1 = (Circle.exp (D.θ i), D.r i) := by
  simp [arc, angle, D.edgeR_end]

lemma interior (D : PolarGTDrawing 3) {i j : Fin 3} (h : i < j) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) {x : ℝ}
    (eq : (arc D i j h t).1 = Circle.exp x) : x ≠ D.θ i ∧ x ≠ D.θ j := by
  constructor
  · rintro rfl
    exact ht.2.ne (dir D i j h (by rw [eq, finish]))
  · rintro rfl
    exact ht.1.ne (dir D i j h (by rw [eq, start]))

lemma meet (D : PolarGTDrawing 3) {i j k l : Fin 3} (h : i < j) (g : k < l)
    (different : i ≠ k ∨ j ≠ l) {s t : unitInterval}
    (e : arc D i j h s = arc D k l g t) :
    ∃ v : Fin 3, (v = i ∨ v = j) ∧ (v = k ∨ v = l) ∧
      (arc D i j h s).1 = Circle.exp (D.θ v) := by
  obtain ⟨x,hx,a,p⟩ := canonical D h s
  obtain ⟨y,hy,b,q⟩ := canonical D g t
  have pair := p.symm.trans (e.trans q)
  have xy : x = y := Circle.exp_injOn_Ico (by simp) hx hy (congrArg Prod.fst pair)
  subst y
  have adj : i = k ∨ i = l ∨ j = k ∨ j = l := by omega
  have ends : (x = D.θ i ∨ x = D.θ j) ∧ (x = D.θ k ∨ x = D.θ l) := by
    by_contra ne
    exact D.adj_disjoint i j h k l g different adj x hx a b ne (congrArg Prod.snd pair)
  have aux (v : Fin 3) (he : x = D.θ v) :
      (v = k ∨ v = l) ∧ (arc D i j h s).1 = Circle.exp (D.θ v) := by
    refine ⟨?_, by rw [p,he]⟩
    exact ends.2.imp (fun u => D.θ_strictMono.injective (he.symm.trans u))
      (fun u => D.θ_strictMono.injective (he.symm.trans u))
  rcases ends.1 with a'|b'
  · exact ⟨i, .inl rfl, aux i a'⟩
  · exact ⟨j, .inr rfl, aux j b'⟩

def drawing : RayDrawing 3 where
  θ := D.θ
  r := D.r
  angles := fun i => ⟨(D.θ_pos i).le, D.θ_lt_two_pi i⟩
  ordered := D.θ_strictMono.monotone
  radius := D.r_pos
  arc := arc D
  cont := by
    intro i j h
    have c : Continuous (angle D i j) :=
      continuous_const.add (continuous_subtype_val.mul continuous_const)
    exact (Circle.exp.continuous.comp c).prodMk
      ((D.edgeR_cont i j h).comp_continuous c (bounds D i j))
  inj := fun i j h _ _ e => dir D i j h (congrArg Prod.fst e)
  start := start D
  finish := finish D
  positive := fun i j h t => D.edgeR_pos i j h _ (bounds D i j t)
  ray := fun i j h _ _ e => congrArg _ (dir D i j h e)
  common := by
    intro i j h
    let t := (τ - D.θ j) / (D.θ i + τ - D.θ j)
    have pos : 0 < t := div_pos (sub_pos.mpr (D.θ_lt_two_pi j)) (gap D i j)
    have lt : t < 1 := (div_lt_one (gap D i j)).mpr (by linarith [D.θ_pos i])
    refine ⟨⟨t, pos.le, lt.le⟩, ⟨pos,lt⟩, ?_⟩
    change Circle.exp (D.θ j + t * (D.θ i + τ - D.θ j)) = 1
    rw [show D.θ j + t * (D.θ i + τ - D.θ j) = τ by
      unfold t
      rw [div_mul_cancel₀ _ (gap D i j).ne', add_sub_cancel]]
    exact Circle.exp_two_pi
  avoid := by
    intro i j h k t ht e
    have ne := interior D h ht (x := D.θ k) (congrArg Prod.fst e)
    obtain ⟨a,ha,active,pa⟩ := canonical D h t
    have ak : a = D.θ k := Circle.exp_injOn_Ico (by simp) ha
      ⟨(D.θ_pos k).le,D.θ_lt_two_pi k⟩ (congrArg Prod.fst (pa.symm.trans e))
    subst a
    have avoid := D.avoid_vertex i j h k (fun r => ne.1 (congrArg D.θ r))
      (fun r => ne.2 (congrArg D.θ r))
    have eq : D.radAt i j h (D.θ k) = D.r k := congrArg Prod.snd (pa.symm.trans e)
    unfold PolarGTDrawing.radAt at eq
    split at eq
    next le => exact avoid.1 (D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne le ne.1)) eq
    next notle =>
      have lt := lt_of_le_of_ne (active.resolve_left notle) (Ne.symm ne.2)
      exact avoid.2 (D.θ_strictMono.lt_iff_lt.mp lt) eq
  simple := by
    intro i j h k l g different
    rintro _ ⟨⟨s, rfl⟩, ⟨t, et⟩⟩ _ ⟨⟨u,rfl⟩, ⟨v, ev⟩⟩
    obtain ⟨a, ha, ka, ea⟩ := meet D h g different et.symm
    obtain ⟨b, hb, kb, eb⟩ := meet D h g different ev.symm
    have ab : a = b := by omega
    subst b
    exact congrArg _ (dir D i j h (ea.trans eb.symm))
  proper := by
    intro i j h k l g a b c d
    omega
  no_three := by
    intro i j h k l g u v f different _ _ a b c ha _ _ eq
    obtain ⟨x,hx,_,ex⟩ := meet D h g different eq.1
    exact hx.elim (fun e => (interior D h ha ex).1 (congrArg D.θ e))
      (fun e => (interior D h ha ex).2 (congrArg D.θ e))

end RayTriangle
end

/-! ## Part 1: Canonical Hypothesis-Satisfiability Witnesses (8 Quantified Compared Theorems) -/

theorem ray_drawing_polar_input_hyp_sat :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : RayDrawing n), True :=
  ⟨3, le_rfl, RayTriangle.drawing linearPolarGT3, trivial⟩

/-- Hypothesis-satisfiability witness for Core 1 (`generalized_twisted_pole_triangulation`). -/
theorem generalized_twisted_pole_triangulation_hyp_sat :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : PolarGTDrawing n) (_ : Pole), True :=
  ⟨3, le_rfl, linearPolarGT3, .origin, trivial⟩

/-- Hypothesis-satisfiability witness for Core 2 (`generalized_twisted_max_plane_edges`). -/
theorem generalized_twisted_max_plane_edges_hyp_sat :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : PolarGTDrawing n), True :=
  ⟨3, le_rfl, linearPolarGT3, trivial⟩

/-- Hypothesis-satisfiability witness for Core 3a (`five_vertex_corollary_five_and_six`). -/
theorem five_vertex_corollary_five_and_six_hyp_sat :
    ∃ (n : ℕ) (_ : n = 5 ∨ n = 6) (C : CrossSystem n) (_ : LocallyTwisted5 C), True :=
  ⟨5, Or.inl rfl, t5CS, t5CS_locallyTwisted5, trivial⟩

/-- Hypothesis-satisfiability witness for Core 3b (`five_vertex_corollary`). -/
theorem five_vertex_corollary_hyp_sat :
    ∃ (n : ℕ) (_ : 5 ≤ n) (C : CrossSystem n) (_ : LocallyTwisted5 C)
      (_ : 7 ≤ n → ∃ (D : PolarGTDrawing n), CrossingsIso D.crossSystem C), True :=
  ⟨5, le_rfl, t5CS, t5CS_locallyTwisted5, fun h7 => absurd h7 (by omega), trivial⟩

/-- Hypothesis-satisfiability witness for Auxiliary 2 (`polar_gt_structure`). -/
theorem polar_gt_structure_hyp_sat :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : PolarGTDrawing n), True :=
  ⟨3, le_rfl, linearPolarGT3, trivial⟩

/-- Hypothesis-satisfiability witness for Auxiliary 3 (`pole_vertex_uncrossed_edges_combinatorial`),
    at `n = 5` so all 3-tuple and 4-tuple quantifiers in `IsValidNeighborCut` are inhabited. -/
theorem pole_vertex_uncrossed_edges_combinatorial_hyp_sat :
    ∃ (n : ℕ) (_ : 3 ≤ n) (C : CrossSystem n) (_ : LocallyTwisted5 C)
      (v : Fin n) (ord : Fin (n - 1) ↪ Fin n) (_ : IsValidNeighborCut C v ord), True :=
  ⟨5, by decide, t5CS, t5CS_locallyTwisted5, 0, t5Ord0, t5CS_validNeighborCut0, trivial⟩

/-! ## Part 2: Affirmative & Negative Sanity Tests for All 36 Definitions in `Challenge.lean` -/

-- 1. cycNext
theorem test_cycNext_pos : cycNext (2 : Fin 3) = 0 ∧ cycNext (0 : Fin 3) = 1 := by decide
theorem test_cycNext_neg : cycNext (0 : Fin 3) ≠ 0 := by decide

-- 2. CrossSystem
theorem test_CrossSystem_pos : CrossSystem.crosses t5CS s((0 : Fin 5), 3) s(1, 2) :=
  ⟨0, 1, 2, 3, by decide, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
theorem test_CrossSystem_neg : ¬ CrossSystem.crosses (emptyCS 5) s((0 : Fin 5), 3) s(1, 2) := id

-- 3. IsTwisted4On
theorem test_IsTwisted4On_pos : IsTwisted4On t5CS 0 1 2 3 := by
  have h := t5CS_locallyTwisted5 Finset.univ (by decide)
  refine ⟨⟨0, 1, 2, 3, by decide, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩ <;>
      (rw [Sym2.eq_iff] at he1 he2;
       rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
  · rintro ⟨a, b, c, d, h1, h2, h3, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩ <;>
      (rw [Sym2.eq_iff] at he1 he2;
       rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)

theorem test_IsTwisted4On_neg : ¬ IsTwisted4On t5CS 0 1 3 2 :=
  fun h => h.2.2 test_CrossSystem_pos

-- 4. LocallyTwisted5
theorem test_LocallyTwisted5_pos : LocallyTwisted5 t5CS := t5CS_locallyTwisted5
theorem test_LocallyTwisted5_neg : ¬ LocallyTwisted5 (emptyCS 5) := fun h => by
  obtain ⟨f, _, hf⟩ := h Finset.univ (by decide)
  exact (hf 0 1 2 3 (by decide) (by decide) (by decide)).1

-- 5. IsSimpleEdgeSet
theorem test_IsSimpleEdgeSet_pos : IsSimpleEdgeSet ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) := by
  intro e he; simp only [Finset.mem_singleton] at he; subst he; decide
theorem test_IsSimpleEdgeSet_neg : ¬ IsSimpleEdgeSet ({s((0 : Fin 3), 0)} : Finset (Sym2 (Fin 3))) :=
  fun h => h s(0, 0) (Finset.mem_singleton_self _) (Sym2.mk_isDiag_iff.mpr rfl)

-- 6. IsPlaneEdgeSet
theorem test_IsPlaneEdgeSet_pos :
    IsPlaneEdgeSet t5CS ({s((0 : Fin 5), 1), s(2, 3)} : Finset (Sym2 (Fin 5))) := by
  refine ⟨fun e he => by simp at he; rcases he with rfl | rfl <;> decide, ?_⟩
  intro e₁ he₁ e₂ he₂ hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
  rcases hc with ⟨a, b, c, d, h1, h2, h3, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩ <;>
    (rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
      rw [Sym2.eq_iff] at hA hB <;>
      rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)

theorem test_IsPlaneEdgeSet_neg :
    ¬ IsPlaneEdgeSet t5CS ({s((0 : Fin 5), 3), s(1, 2)} : Finset (Sym2 (Fin 5))) :=
  fun h => h.2 s(0, 3) (by simp) s(1, 2) (by simp) test_CrossSystem_pos

-- 7. IsHamiltonianCycle
def k3Edges : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(2, 0)}

theorem test_IsHamiltonianCycle_pos : IsHamiltonianCycle k3Edges (Equiv.refl (Fin 3)) := by
  refine ⟨le_rfl, fun i => ?_⟩
  fin_cases i <;> simp [k3Edges, cycNext]

theorem test_IsHamiltonianCycle_neg : ¬ IsHamiltonianCycle (∅ : Finset (Sym2 (Fin 3))) (Equiv.refl (Fin 3)) :=
  fun h => by simpa using h.2 0

-- 8. IsPolygonTriangulation
theorem test_IsPolygonTriangulation_pos : IsPolygonTriangulation k3Edges (Equiv.refl (Fin 3)) := by
  refine ⟨fun e he => by simp [k3Edges] at he; rcases he with rfl | rfl | rfl <;> decide,
    test_IsHamiltonianCycle_pos, by decide, fun i j k l hij hjk hkl => ?_⟩
  have := i.2; have := l.2; have : i.1 < j.1 := hij; have : j.1 < k.1 := hjk; have : k.1 < l.1 := hkl
  omega

theorem test_IsPolygonTriangulation_neg :
    ¬ IsPolygonTriangulation ({s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2), s(1, 3)} :
      Finset (Sym2 (Fin 4))) (Equiv.refl (Fin 4)) := fun h =>
  h.2.2.2 0 1 2 3 (by decide) (by decide) (by decide) ⟨by simp, by simp⟩

-- 9. edgeDegree
theorem test_edgeDegree_pos : edgeDegree k3Edges 0 = 2 := by decide
theorem test_edgeDegree_neg : edgeDegree ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) 2 ≠ 1 := by decide

-- 10. IsUncrossed
theorem test_IsUncrossed_pos : IsUncrossed t5CS 0 1 := by
  refine ⟨by decide, fun e hc => ?_⟩
  rcases hc with ⟨a, b, c, d, h1, h2, h3, ⟨he1, _⟩ | ⟨he1, _⟩⟩ <;>
    (rw [Sym2.eq_iff] at he1; rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)

theorem test_IsUncrossed_neg : ¬ IsUncrossed t5CS 0 3 :=
  fun h => h.2 s(1, 2) test_CrossSystem_pos

-- 11. uncrossedNeighbors
theorem test_uncrossedNeighbors_pos : (1 : Fin 5) ∈ uncrossedNeighbors t5CS 0 := by
  classical simp [uncrossedNeighbors, test_IsUncrossed_pos]
theorem test_uncrossedNeighbors_neg : (3 : Fin 5) ∉ uncrossedNeighbors t5CS 0 := by
  classical simp [uncrossedNeighbors, test_IsUncrossed_neg]

-- 12. Pole
theorem test_Pole_pos : Pole.origin ≠ Pole.infinity := by decide
theorem test_Pole_neg : ¬ (Pole.origin = Pole.infinity) := by decide

-- 13. PolarGTDrawing
theorem test_PolarGTDrawing_pos :
    PolarGTDrawing.θ linearPolarGT3 0 < PolarGTDrawing.θ linearPolarGT3 1 ∧
    PolarGTDrawing.r linearPolarGT3 0 = 1 :=
  ⟨linearPolarGT3.θ_strictMono (by decide), by simp [linearPolarGT3, linR3]⟩
theorem test_PolarGTDrawing_neg :
    PolarGTDrawing.r linearPolarGT3 0 ≠ PolarGTDrawing.r linearPolarGT3 2 := by
  simp [linearPolarGT3, linR3]

-- 14. PolarGTDrawing.radAt
theorem test_radAt_pos :
    PolarGTDrawing.radAt linearPolarGT3 0 1 (by decide) (Real.pi / 2) = 1 := by
  have hpi := Real.pi_pos
  simp [PolarGTDrawing.radAt, linearPolarGT3, linθ3, linEdgeR3]
  field_simp [ne_of_gt hpi]; ring
theorem test_radAt_neg :
    PolarGTDrawing.radAt linearPolarGT3 0 1 (by decide) 0 ≠ 1 := by
  have hpi := Real.pi_pos
  have hle : (0 : ℝ) ≤ linθ3 0 := by simp [linθ3]; linarith
  simp [PolarGTDrawing.radAt, linearPolarGT3, hle, linEdgeR3]
  intro heq; field_simp [ne_of_gt hpi] at heq; linarith [hpi]

-- 15. PolarGTDrawing.edgesCross
theorem test_edgesCross_pos :
    (PolarGTDrawing.crossSystem linearPolarGT3).crosses = PolarGTDrawing.edgesCross linearPolarGT3 := rfl
theorem test_edgesCross_neg :
    ¬ PolarGTDrawing.edgesCross linearPolarGT3 s(0, 1) s(0, 2) := by
  rintro ⟨i₁, j₁, h₁, i₂, j₂, h₂, he₁, he₂, h12, h14, h32, h34, _⟩
  have := i₁.2; have := j₁.2; have := i₂.2; have := j₂.2
  have : i₁.1 ≠ i₂.1 := fun h => h12 (Fin.ext h)
  have : i₁.1 ≠ j₂.1 := fun h => h14 (Fin.ext h)
  have : j₁.1 ≠ i₂.1 := fun h => h32 (Fin.ext h)
  have : j₁.1 ≠ j₂.1 := fun h => h34 (Fin.ext h)
  have : i₁.1 < j₁.1 := h₁; have : i₂.1 < j₂.1 := h₂
  omega

-- 16. PolarGTDrawing.crossSystem
theorem test_crossSystem_pos :
    IsPlaneEdgeSet (PolarGTDrawing.crossSystem linearPolarGT3) k3Edges := by
  refine ⟨test_IsPolygonTriangulation_pos.1, fun e₁ _ e₂ _ hc => ?_⟩
  rcases hc with ⟨i₁, j₁, h₁, i₂, j₂, h₂, _, _, h12, h14, h32, h34, _⟩
  have := i₁.2; have := j₁.2; have := i₂.2; have := j₂.2
  have : i₁.1 ≠ i₂.1 := fun h => h12 (Fin.ext h)
  have : i₁.1 ≠ j₂.1 := fun h => h14 (Fin.ext h)
  have : j₁.1 ≠ i₂.1 := fun h => h32 (Fin.ext h)
  have : j₁.1 ≠ j₂.1 := fun h => h34 (Fin.ext h)
  have : i₁.1 < j₁.1 := h₁; have : i₂.1 < j₂.1 := h₂
  omega
theorem test_crossSystem_neg :
    ¬ (PolarGTDrawing.crossSystem linearPolarGT3).crosses s(0, 1) s(0, 2) :=
  test_edgesCross_neg

-- 17. PolarGTDrawing.OnVertex
theorem test_OnVertex_pos :
    PolarGTDrawing.OnVertex linearPolarGT3 0 (Real.pi / 2, 1) :=
  ⟨0, by simp [linearPolarGT3, linθ3], by simp [linearPolarGT3, linR3]⟩
theorem test_OnVertex_neg :
    ¬ PolarGTDrawing.OnVertex linearPolarGT3 0 (Real.pi / 2, 2) := by
  rintro ⟨_, _, h⟩; simp [linearPolarGT3, linR3] at h

-- 18. PolarGTDrawing.OnEdge
theorem test_OnEdge_pos :
    PolarGTDrawing.OnEdge linearPolarGT3 0 1 (by decide) (Real.pi, 2) :=
  ⟨0, ⟨by simp [linearPolarGT3, linθ3]; linarith, by simp [linearPolarGT3, linθ3]; linarith [Real.pi_pos]⟩,
    by simp [linearPolarGT3, linEdgeR3]⟩
theorem test_OnEdge_neg :
    ¬ PolarGTDrawing.OnEdge linearPolarGT3 0 1 (by decide) (Real.pi, 10) := by
  have hpi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  rintro ⟨k, hmem, heq⟩
  simp [linearPolarGT3, linθ3, linEdgeR3] at hmem heq
  field_simp [hpi_ne] at heq
  nlinarith [hmem.1, hmem.2, hpi]

-- 19. PolarGTDrawing.OnEdgeSet
theorem test_OnEdgeSet_pos :
    PolarGTDrawing.OnEdgeSet linearPolarGT3 {s(0, 1)} (Real.pi, 2) :=
  ⟨0, 1, by decide, Finset.mem_singleton_self _, test_OnEdge_pos⟩
theorem test_OnEdgeSet_neg :
    ¬ PolarGTDrawing.OnEdgeSet linearPolarGT3 ∅ (Real.pi, 2) := by
  rintro ⟨_, _, _, h, _⟩; exact Finset.notMem_empty _ h

-- 20. PolarGTDrawing.OnDrawing
theorem test_OnDrawing_pos :
    PolarGTDrawing.OnDrawing linearPolarGT3 (Real.pi / 2, 1) :=
  Or.inl ⟨0, test_OnVertex_pos⟩
theorem test_OnDrawing_neg :
    ¬ PolarGTDrawing.OnDrawing linearPolarGT3 (0, 1 / 2) := by
  have hpi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  rintro (⟨v, _, _, hr⟩ | ⟨i, j, h, k, hmem, hr⟩)
  · fin_cases v <;> simp [linearPolarGT3, linR3] at hr <;> norm_num at hr
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | (simp [linearPolarGT3, linθ3, linEdgeR3] at hmem hr;
         field_simp [hpi_ne] at hr; nlinarith [hmem.1, hmem.2, hpi])

-- 21. PolarGTDrawing.InPoleRegion
theorem test_InPoleRegion_pos :
    PolarGTDrawing.InPoleRegion linearPolarGT3 .origin (0, 1 / 2) ∧
    PolarGTDrawing.InPoleRegion linearPolarGT3 .infinity (0, 10) := by
  have hpi := Real.pi_pos
  refine ⟨⟨by norm_num, fun v => by fin_cases v <;> simp [linearPolarGT3, linR3] <;> norm_num,
    fun i j h t ht => ?_⟩,
    ⟨fun v => by fin_cases v <;> simp [linearPolarGT3, linR3] <;> norm_num,
    fun i j h t ht => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | (simp [linearPolarGT3, linθ3, linEdgeR3] at ht ⊢;
         field_simp; linarith [ht.1, ht.2, hpi])
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | (simp [linearPolarGT3, linθ3, linEdgeR3] at ht ⊢;
         field_simp; linarith [ht.1, ht.2, hpi])

theorem test_InPoleRegion_origin_neg :
    ¬ PolarGTDrawing.InPoleRegion linearPolarGT3 .origin (0, 2) := fun h => by
  have := h.2.1 0; simp [linearPolarGT3, linR3] at this

theorem test_InPoleRegion_infinity_neg :
    ¬ PolarGTDrawing.InPoleRegion linearPolarGT3 .infinity (0, 2) := fun h => by
  have := h.1 2; simp [linearPolarGT3, linR3] at this; norm_num at this

-- 22. PolarGTDrawing.IncidentWithPoleCell
theorem test_IncidentWithPoleCell_pos :
    PolarGTDrawing.IncidentWithPoleCell linearPolarGT3 .origin 0 := by
  have hpi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  refine ⟨fun t => (Real.pi / 2, 1 / 2 + t / 2), by fun_prop,
    fun t ht => by dsimp; linarith [ht.1], ?_,
    ⟨0, by simp [linearPolarGT3, linθ3], by simp [linearPolarGT3, linR3]; norm_num⟩, ?_⟩
  · have h0 := test_InPoleRegion_pos.1
    refine ⟨by norm_num, fun v => by simpa using h0.2.1 v, fun i j h t ht => by simpa using h0.2.2 i j h t ht⟩
  · intro t ht hdraw
    rcases hdraw with ⟨v, _, _, hr⟩ | ⟨i, j, h, k, hmem, hr⟩
    · fin_cases v <;> simp [linearPolarGT3, linR3] at hr <;> linarith [ht.1, ht.2]
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd h (by decide)
        | (simp [linearPolarGT3, linθ3, linEdgeR3] at hmem hr;
           field_simp [hpi_ne] at hr; nlinarith [ht.1, ht.2, hmem.1, hmem.2, hpi])

theorem test_IncidentWithPoleCell_neg (D : PolarGTDrawing 4)
    (hrv : ∀ v : Fin 4, v.1 < 3 → D.r v < D.r 3)
    (hre : ∀ (i j : Fin 4) (h : i < j) (t : ℝ), j.1 < 3 →
      t ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi) → D.edgeR i j h t < D.r 3) :
    ¬ PolarGTDrawing.IncidentWithPoleCell D .origin 3 := by
  let S : Finset (Fin 4) := {0, 1, 2}
  let emb : Fin S.card ↪o Fin 4 := S.orderEmbOfFin rfl
  have hS3 : S.card = 3 := by decide
  have hemb_lt : ∀ i : Fin S.card, (emb i).1 < 3 := fun i => by
    have hm : emb i ∈ S := Finset.orderEmbOfFin_mem S rfl i
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> simp [h]
  rintro ⟨γ, hcont, hpos, h0, h1, havoid⟩
  have h0' : (D.restrict S).InPoleRegion .origin (γ 0) :=
    ⟨h0.1, fun v => h0.2.1 (emb v), fun i j h t ht => h0.2.2 (emb i) (emb j) (emb.strictMono h) t ht⟩
  have h1' : (D.restrict S).InPoleRegion .infinity (γ 1) := by
    rcases h1 with ⟨_, _, hr1⟩
    exact ⟨fun v => by rw [hr1]; exact hrv (emb v) (hemb_lt v),
      fun i j h t ht => by rw [hr1]; exact hre (emb i) (emb j) (emb.strictMono h) t (hemb_lt j) ht⟩
  let a : Fin S.card := ⟨0, by omega⟩
  let b : Fin S.card := ⟨1, by omega⟩
  let c : Fin S.card := ⟨2, by omega⟩
  have hsep := (polar_gt_structure S.card (by omega) (D.restrict S)).2.1 a b c
    (show (0 : ℕ) < 1 by omega) (show (1 : ℕ) < 2 by omega)
  obtain ⟨t, ht, i, j, hij, _, k, hk, hr⟩ := hsep γ hcont hpos h0' h1'
  have ht_lt : t < 1 := by
    refine lt_of_le_of_ne ht.2 fun ht1 => ?_
    rw [ht1] at hk hr
    rcases h1 with ⟨_, _, hr1⟩
    have hlt := hre (emb i) (emb j) (emb.strictMono hij) _ (hemb_lt j) hk
    change (γ 1).2 = D.edgeR (emb i) (emb j) (emb.strictMono hij) _ at hr
    linarith
  exact havoid t ⟨ht.1, ht_lt⟩ (Or.inr ⟨emb i, emb j, emb.strictMono hij, k, hk, hr⟩)

-- 23. PolarGTDrawing.TriangleSeparatesPoles
theorem test_TriangleSeparatesPoles_pos :
    PolarGTDrawing.TriangleSeparatesPoles linearPolarGT3 0 1 2 :=
  (polar_gt_structure 3 le_rfl linearPolarGT3).2.1 0 1 2 (by decide) (by decide)

theorem test_TriangleSeparatesPoles_neg :
    ¬ PolarGTDrawing.TriangleSeparatesPoles linearPolarGT3 0 0 0 := by
  intro hsep
  obtain ⟨t, _, i, j, hij, hmem, _⟩ :=
    hsep (fun t => (0, 1 / 2 + (19 / 2) * t)) (by fun_prop)
      (fun t ht => by dsimp; linarith [ht.1])
      (by simpa using test_InPoleRegion_pos.1)
      (by
        have h1 : ((0 : ℝ), (1 / 2 : ℝ) + (19 / 2) * 1) = (0, 10) := by norm_num
        rw [h1]; exact test_InPoleRegion_pos.2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hmem | hmem | hmem <;>
    (rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact lt_irrefl _ hij)

-- 24. PolarGTDrawing.IsPoleTriangularFace
theorem test_IsPoleTriangularFace_pos :
    PolarGTDrawing.IsPoleTriangularFace linearPolarGT3 .origin k3Edges 0 1 2 := by
  refine ⟨by decide, by decide, by decide, by simp [k3Edges], by simp [k3Edges], by simp [k3Edges], ?_⟩
  intro p hp
  exfalso
  rcases hp with ⟨i, j, _, hmem, _⟩ | ⟨u, h0, h1, h2, _⟩
  · have hsub : k3Edges \ {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} = ∅ := by decide
    rw [hsub] at hmem; exact Finset.notMem_empty _ hmem
  · fin_cases u <;> first | exact h0 rfl | exact h1 rfl | exact h2 rfl

theorem test_IsPoleTriangularFace_neg :
    ¬ PolarGTDrawing.IsPoleTriangularFace linearPolarGT3 .origin ∅ 0 1 2 :=
  fun h => Finset.notMem_empty _ h.2.2.2.1

-- 25. CrossingsIso
theorem test_CrossingsIso_pos : CrossingsIso t5CS t5CS :=
  ⟨Equiv.refl (Fin 5), fun e₁ e₂ => by
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d => exact Iff.rfl⟩
theorem test_CrossingsIso_neg : ¬ CrossingsIso t5CS (emptyCS 5) :=
  fun ⟨_, h⟩ => (h s(0, 3) s(1, 2)).mp test_CrossSystem_pos

-- 26. standardT5Crosses
theorem test_standardT5Crosses_pos : standardT5Crosses s((0 : Fin 5), 3) s(1, 2) :=
  test_CrossSystem_pos
theorem test_standardT5Crosses_neg : ¬ standardT5Crosses s((0 : Fin 5), 1) s(2, 3) := by
  rintro ⟨a, b, c, d, h1, h2, h3, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩ <;>
    (rw [Sym2.eq_iff] at he1 he2;
     rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)

-- 27. cyclicAfter
theorem test_cyclicAfter_pos : cyclicAfter [(0 : Fin 5), 1, 2, 3] 1 = [2, 3, 0] := by decide
theorem test_cyclicAfter_neg : cyclicAfter [(0 : Fin 5), 1, 2, 3] 1 ≠ [1, 2, 3] := by decide

-- 28. t5RimOrder
theorem test_t5RimOrder_pos : t5RimOrder 0 1 2 3 false = [0, 1, 3, 2] := rfl
theorem test_t5RimOrder_neg : t5RimOrder 0 1 2 3 false ≠ [0, 1, 2, 3] := by decide

-- 29. IsConsistentT5Rotation
theorem test_IsConsistentT5Rotation_pos : ∃ rot, IsConsistentT5Rotation (fun _ => false) rot :=
  t5_rotations_unique_and_cut_rows.2.1
theorem test_IsConsistentT5Rotation_neg :
    ∀ rot, ¬ IsConsistentT5Rotation (fun i : Fin 5 => decide (i = 0)) rot := fun rot h => by
  rcases t5_rotations_unique_and_cut_rows.1 _ rot h with hf | ht
  · exact absurd (hf 0) (by decide)
  · exact absurd (ht 1) (by decide)

-- 30. IsT5SurvivingCut
theorem test_IsT5SurvivingCut_pos : ∃ v p, IsT5SurvivingCut v p := by
  obtain ⟨rows, hcard, hmem, _⟩ := t5_rotations_unique_and_cut_rows.2.2.2
  obtain ⟨vp, hvp⟩ := Finset.card_pos.mp (by omega : 0 < rows.card)
  exact ⟨vp.1, vp.2, (hmem vp).mp hvp⟩
theorem test_IsT5SurvivingCut_neg : ¬ IsT5SurvivingCut 0 [1, 4, 2, 3] := fun h =>
  h.2 0 1 2 (by decide) (by decide) (by decide)
    ⟨0, 1, 2, 4, by decide, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩

-- 31. IsValidNeighborCut
theorem test_IsValidNeighborCut_pos : IsValidNeighborCut t5CS 0 t5Ord0 :=
  t5CS_validNeighborCut0
theorem test_IsValidNeighborCut_neg :
    ¬ IsValidNeighborCut t5CS 0 ⟨fun i : Fin 4 =>
      match i.1 with | 0 => 1 | 1 => 4 | 2 => 2 | _ => 3, by decide⟩ := fun h =>
  (h.2.1 0 1 2 (by decide) (by decide)).2.2
    ⟨0, 1, 2, 4, by decide, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩

-- 32. cutDigraphEdge
theorem test_cutDigraphEdge_pos : cutDigraphEdge t5CS 0 t5Ord0 3 0 :=
  Or.inr ⟨1, by decide, by decide,
    ⟨0, 1, 2, 4, by decide, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩⟩
theorem test_cutDigraphEdge_neg : ¬ cutDigraphEdge t5CS 0 t5Ord0 0 3 := by
  rintro (⟨k, _, _, hc⟩ | ⟨k, hk, _, _⟩)
  · exact test_IsUncrossed_pos.2 s(t5Ord0 k, t5Ord0 3) hc
  · have := k.2; change 3 < k.1 at hk; omega

-- 33. IsNormalizedLocallyTwisted6
theorem test_IsNormalizedLocallyTwisted6_pos : ∃ X, IsNormalizedLocallyTwisted6 X := by
  obtain ⟨tables, hcard, hmem, _⟩ := six_vertex_normalized_tables_witness
  obtain ⟨X, hX⟩ := Finset.card_pos.mp (by omega : 0 < tables.card)
  exact ⟨X, (hmem X).mp hX⟩
theorem test_IsNormalizedLocallyTwisted6_neg : ¬ IsNormalizedLocallyTwisted6 ∅ := by
  rintro ⟨C, _, hnorm, hX⟩
  have hc := (hnorm 0 1 2 3 (by decide) (by decide) (by decide) (by decide)).1
  exact Finset.notMem_empty _ ((hX s(0, 3) s(1, 2)).mp hc)


/-! ## Arbitrary parametrizations in direction and radius coordinates -/

/-- Four independent endpoints realize one of the two possible crossings. -/
theorem test_crosses_pos (A : RayDrawing 4) :
    A.crosses s(0, 3) s(1, 2) ∨ A.crosses s(0, 1) s(2, 3) := by
  obtain ⟨D, _, _, _, hcross, _⟩ := ray_drawing_polar_input 4 (by decide) A
  rcases (polar_gt_structure 4 (by decide) D).2.2.1 0 1 2 3
    (by decide) (by decide) (by decide) with h | h
  · exact Or.inl ((hcross _ _).mp h.1)
  · exact Or.inr ((hcross _ _).mp h.1)

theorem test_crosses_neg :
    ¬ RayDrawing.crosses (RayTriangle.drawing linearPolarGT3) s(0, 1) s(0, 2) := by
  rintro ⟨i, j, h, k, l, g, _, _, a, b, c, d, _⟩
  omega

theorem test_boundary_pos (P : Pole) :
    ∃ v, (RayTriangle.drawing linearPolarGT3).boundary P v := by
  obtain ⟨D, _, _, _, _, hb⟩ := ray_drawing_polar_input 3 le_rfl
    (RayTriangle.drawing linearPolarGT3)
  obtain ⟨v, hv⟩ := (polar_gt_structure 3 le_rfl D).1 P
  exact ⟨v, (hb P v).mpr hv⟩

/-- Vertex 3 outside the entire triangle cannot touch the cell of the origin. -/
theorem test_boundary_neg (A : RayDrawing 4)
    (hrv : ∀ v : Fin 4, v.1 < 3 → A.r v < A.r 3)
    (hre : ∀ (i j : Fin 4) (h : i < j), j.1 < 3 →
      ∀ t, (A.arc i j h t).2 < A.r 3) :
    ¬ A.boundary .origin 3 := by
  obtain ⟨D, θ, r, graph, _, hb⟩ := ray_drawing_polar_input 4 (by decide) A
  intro h
  refine test_IncidentWithPoleCell_neg D (by rw [r]; exact hrv) ?_ ((hb _ _).mp h)
  intro i j g t hj ht
  rw [θ] at ht
  obtain ⟨φ, _, eq⟩ := graph i j g
  obtain ⟨s, hs⟩ := φ.surjective ⟨t, ht⟩
  have le := hre i j g hj s
  rw [eq, hs] at le
  rw [r]
  exact le

theorem test_RayDrawing_pos :
    RayDrawing.θ (RayTriangle.drawing linearPolarGT3) 0 <
      RayDrawing.θ (RayTriangle.drawing linearPolarGT3) 1 := test_PolarGTDrawing_pos.1

theorem test_RayDrawing_neg :
    RayDrawing.r (RayTriangle.drawing linearPolarGT3) 0 ≠
      RayDrawing.r (RayTriangle.drawing linearPolarGT3) 2 := test_PolarGTDrawing_neg

theorem polar_cut_is_valid_neighbor_cut_hyp_sat :
    ∃ (n : ℕ) (D : PolarGTDrawing n) (P : Pole) (v : Fin n)
      (_ : D.IncidentWithPoleCell P v), True :=
  ⟨3, linearPolarGT3, .origin, 0, test_IncidentWithPoleCell_pos, trivial⟩

end GeneralizedTwistedDrawings.Sanity
