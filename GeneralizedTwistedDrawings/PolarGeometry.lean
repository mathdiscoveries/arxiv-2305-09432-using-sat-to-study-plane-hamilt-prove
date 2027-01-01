/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace GeneralizedTwistedDrawings

/-!
# Polar Geometry of Generalized Twisted Drawings (Inputs 1–2)

Proves `polar_gt_structure` (Auxiliary 2) and exports tools for `PolarCut.lean` and `Induction.lean`:
- Universal-cover canonical angle wrapping `wrapAngle` and radial inversion `PolarGTDrawing.invert`.
- Vertex deletion `PolarGTDrawing.deleteVertex`.
- Triangle orientation `triOrient` and strict radial ordering on `[θ c, θ a + 2π]` via 1D IVT.
- Complete 4-vertex classification (6 valid orientation quadruples, unique crossing `ad × bc` or
  `ab × cd`, never `ac × bd`) and 5-vertex `LocallyTwisted5` via the two forbidden 5-tuples.
- Eulerian half-open above-parity `edgeSetAboveParity` and local constancy on paths avoiding `Γ`,
  proving `TriangleSeparatesPoles`.
- Existence of a lower-envelope vertex via the 3-candidate induction `{k, m, k - 1}` and hence
  `∃ v, D.IncidentWithPoleCell P v` for both poles `P ∈ {.origin, .infinity}`.
-/

/-! ## 1. Canonical Angle Wrapping and Basic Helpers -/

/-- Canonical representative of `α ∈ ℝ` in `[0, 2π)`. -/
noncomputable def wrapAngle (α : ℝ) : ℝ :=
  α - (⌊α / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

lemma wrapAngle_mem_Ico (α : ℝ) : wrapAngle α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  have h2p : 0 < 2 * Real.pi := by positivity
  simp only [wrapAngle, Set.mem_Ico]
  constructor
  · have hle : (⌊α / (2 * Real.pi)⌋ : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt h2p)
    rw [div_mul_cancel₀ _ (ne_of_gt h2p)] at hmul
    linarith
  · have hlt : α / (2 * Real.pi) < (⌊α / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hlt h2p
    rw [div_mul_cancel₀ _ (ne_of_gt h2p)] at hmul
    linarith

lemma wrapAngle_eq_self {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    wrapAngle α = α := by
  have h2p : 0 < 2 * Real.pi := by positivity
  have h0 : 0 ≤ α / (2 * Real.pi) := div_nonneg hα.1 (le_of_lt h2p)
  have h1 : α / (2 * Real.pi) < 1 := (div_lt_one h2p).mpr hα.2
  have hfl : ⌊α / (2 * Real.pi)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  simp [wrapAngle, hfl]

lemma wrapAngle_add_int_mul (α : ℝ) (k : ℤ) :
    wrapAngle (α + (k : ℝ) * (2 * Real.pi)) = wrapAngle α := by
  have h2p : 2 * Real.pi ≠ 0 := by positivity
  have hdiv : (α + (k : ℝ) * (2 * Real.pi)) / (2 * Real.pi) = α / (2 * Real.pi) + (k : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ h2p]
  simp only [wrapAngle, hdiv, Int.floor_add_intCast, Int.cast_add]
  ring

lemma wrapAngle_sub_int_mul (α : ℝ) (k : ℤ) :
    wrapAngle (α - (k : ℝ) * (2 * Real.pi)) = wrapAngle α := by
  have := wrapAngle_add_int_mul α (-k)
  simpa [sub_eq_add_neg] using this

lemma int_eq_of_Ico_eq_add_mul {a b : ℝ} {k : ℤ}
    (ha : a ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hb : b ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (heq : a = b + (k : ℝ) * (2 * Real.pi)) : k = 0 ∧ a = b := by
  have h2p : 0 < 2 * Real.pi := by positivity
  have hlo : (-1 : ℝ) < (k : ℝ) := by
    have : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [ha.1, hb.2]
    nlinarith
  have hhi : (k : ℝ) < 1 := by
    have : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [ha.2, hb.1]
    nlinarith
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hlo
    have h2 : k < (1 : ℤ) := by exact_mod_cast hhi
    omega
  subst hk0
  simp at heq
  exact ⟨rfl, heq⟩

lemma PolarGTDrawing.onVertex_iff_wrap {n : ℕ} (D : PolarGTDrawing n) (v : Fin n) (p : ℝ × ℝ) :
    D.OnVertex v p ↔ wrapAngle p.1 = D.θ v ∧ p.2 = D.r v := by
  constructor
  · rintro ⟨k, h1, h2⟩
    rw [h1, wrapAngle_add_int_mul, wrapAngle_eq_self ⟨le_of_lt (D.θ_pos v), D.θ_lt_two_pi v⟩]
    exact ⟨rfl, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⌊p.1 / (2 * Real.pi)⌋, ?_, h2⟩
    unfold wrapAngle at h1
    linarith

lemma PolarGTDrawing.onEdge_iff_wrap {n : ℕ} (D : PolarGTDrawing n)
    {i j : Fin n} (h : i < j) (p : ℝ × ℝ) :
    D.OnEdge i j h p ↔
      (wrapAngle p.1 ≤ D.θ i ∨ D.θ j ≤ wrapAngle p.1) ∧
      p.2 = D.radAt i j h (wrapAngle p.1) := by
  have h2p : 0 < 2 * Real.pi := by positivity
  have hθij : D.θ i < D.θ j := D.θ_strictMono h
  constructor
  · rintro ⟨k, ht, hr⟩
    set t := p.1 - (k : ℝ) * (2 * Real.pi)
    have hw : wrapAngle p.1 = wrapAngle t := (wrapAngle_sub_int_mul p.1 k).symm
    by_cases hlt : t < 2 * Real.pi
    · have ht_Ico : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨le_trans (le_of_lt (D.θ_pos j)) ht.1, hlt⟩
      have hwt : wrapAngle p.1 = t := hw.trans (wrapAngle_eq_self ht_Ico)
      rw [hwt]
      have hnotle : ¬ t ≤ D.θ i := not_le.mpr (lt_of_lt_of_le hθij ht.1)
      refine ⟨Or.inr ht.1, ?_⟩
      simp [PolarGTDrawing.radAt, hnotle, hr]
    · push Not at hlt
      set s := t - 2 * Real.pi
      have hs_Ico : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith, by linarith [ht.2, D.θ_lt_two_pi i]⟩
      have hws : wrapAngle p.1 = s := by
        have : s = t - (1 : ℤ) * (2 * Real.pi) := by simp [s]
        rw [hw, ← wrapAngle_sub_int_mul t 1, ← this, wrapAngle_eq_self hs_Ico]
      rw [hws]
      have hle : s ≤ D.θ i := by linarith [ht.2]
      refine ⟨Or.inl hle, ?_⟩
      simp only [PolarGTDrawing.radAt, hle, ↓reduceIte]
      have hst : s + 2 * Real.pi = t := by ring
      rw [hst, hr]
  · rintro ⟨hact, hr⟩
    set w := wrapAngle p.1
    have hwIco := wrapAngle_mem_Ico p.1
    set k0 := ⌊p.1 / (2 * Real.pi)⌋
    have hp1 : p.1 = w + (k0 : ℝ) * (2 * Real.pi) := by simp [w, k0, wrapAngle]
    by_cases hle : w ≤ D.θ i
    · refine ⟨k0 - 1, ?_, ?_⟩
      · have hsub : p.1 - ((k0 - 1 : ℤ) : ℝ) * (2 * Real.pi) = w + 2 * Real.pi := by
          push_cast; linarith
        rw [hsub]
        exact ⟨by linarith [hwIco.1, D.θ_lt_two_pi j], by linarith⟩
      · have hsub : p.1 - ((k0 - 1 : ℤ) : ℝ) * (2 * Real.pi) = w + 2 * Real.pi := by
          push_cast; linarith
        rw [hsub]
        simpa [PolarGTDrawing.radAt, hle] using hr
    · have hjw : D.θ j ≤ w := hact.resolve_left hle
      refine ⟨k0, ?_, ?_⟩
      · have hsub : p.1 - (k0 : ℝ) * (2 * Real.pi) = w := by linarith
        rw [hsub]
        exact ⟨hjw, by linarith [hwIco.2, D.θ_pos i]⟩
      · have hsub : p.1 - (k0 : ℝ) * (2 * Real.pi) = w := by linarith
        rw [hsub]
        simpa [PolarGTDrawing.radAt, hle] using hr

/-! ## 2. Radial Inversion `D.invert` (Pole Symmetry `O ↔ Z`) and Vertex Deletion `D.deleteVertex` -/

/-- Radial inversion `ρ ↦ ρ⁻¹` exchanging `.origin` and `.infinity` while preserving all
    angles and edge crossings. -/
noncomputable def PolarGTDrawing.invert {n : ℕ} (D : PolarGTDrawing n) : PolarGTDrawing n where
  θ := D.θ
  r i := (D.r i)⁻¹
  θ_pos := D.θ_pos
  θ_lt_two_pi := D.θ_lt_two_pi
  θ_strictMono := D.θ_strictMono
  r_pos i := inv_pos.mpr (D.r_pos i)
  edgeR i j h t := (D.edgeR i j h t)⁻¹
  edgeR_cont i j h := (D.edgeR_cont i j h).inv₀ (fun t ht => ne_of_gt (D.edgeR_pos i j h t ht))
  edgeR_pos i j h t ht := inv_pos.mpr (D.edgeR_pos i j h t ht)
  edgeR_start i j h := congr_arg Inv.inv (D.edgeR_start i j h)
  edgeR_end i j h := congr_arg Inv.inv (D.edgeR_end i j h)
  avoid_vertex i j h k hki hkj :=
    ⟨fun hlt heq => (D.avoid_vertex i j h k hki hkj).1 hlt (inv_injective heq),
     fun hlt heq => (D.avoid_vertex i j h k hki hkj).2 hlt (inv_injective heq)⟩
  adj_disjoint i₁ j₁ h₁ i₂ j₂ h₂ hne hadj α hα ha₁ ha₂ hnot heq := by
    apply D.adj_disjoint i₁ j₁ h₁ i₂ j₂ h₂ hne hadj α hα ha₁ ha₂ hnot
    apply inv_injective
    split_ifs at heq ⊢ <;> exact heq
  disjoint_at_most_one i₁ j₁ h₁ i₂ j₂ h₂ h1 h2 h3 h4 := by
    intro α₁ hα₁ α₂ hα₂
    apply D.disjoint_at_most_one i₁ j₁ h₁ i₂ j₂ h₂ h1 h2 h3 h4
    · refine ⟨hα₁.1, hα₁.2.1, hα₁.2.2.1, ?_⟩
      have heq := hα₁.2.2.2
      apply inv_injective; split_ifs at heq ⊢ <;> exact heq
    · refine ⟨hα₂.1, hα₂.2.1, hα₂.2.2.1, ?_⟩
      have heq := hα₂.2.2.2
      apply inv_injective; split_ifs at heq ⊢ <;> exact heq
  proper_crossing i₁ j₁ h₁ i₂ j₂ h₂ h1 h2 h3 h4 := by
    have hpc := D.proper_crossing i₁ j₁ h₁ i₂ j₂ h₂ h1 h2 h3 h4
    constructor
    · intro t ht heq
      obtain ⟨ε, hε, hsign⟩ := hpc.1 t ht (inv_injective heq)
      have hlo1 : D.θ j₁ < t := by
        rcases lt_or_eq_of_le (le_trans (le_max_left _ _) ht.1) with hlt | heq'
        · exact hlt
        · exfalso
          subst heq'
          have heqD : D.r j₁ = D.edgeR i₂ j₂ h₂ (D.θ j₁) := (D.edgeR_start i₁ j₁ h₁).symm.trans (inv_injective heq)
          have hj2lt : D.θ j₂ < D.θ j₁ := lt_of_le_of_ne (le_trans (le_max_right _ _) ht.1)
            (fun h => h4 (D.θ_strictMono.injective h.symm))
          exact (D.avoid_vertex i₂ j₂ h₂ j₁ h3 h4).2
            (D.θ_strictMono.lt_iff_lt.mp hj2lt) heqD.symm
      have hlo2 : D.θ j₂ < t := by
        rcases lt_or_eq_of_le (le_trans (le_max_right _ _) ht.1) with hlt | heq'
        · exact hlt
        · exfalso
          subst heq'
          have heqD : D.edgeR i₁ j₁ h₁ (D.θ j₂) = D.r j₂ := (inv_injective heq).trans (D.edgeR_start i₂ j₂ h₂)
          have hj1lt : D.θ j₁ < D.θ j₂ := lt_of_le_of_ne (le_trans (le_max_left _ _) ht.1)
            (fun h => h4 (D.θ_strictMono.injective h))
          exact (D.avoid_vertex i₁ j₁ h₁ j₂ h2.symm h4.symm).2
            (D.θ_strictMono.lt_iff_lt.mp hj1lt) heqD
      have hhi1 : t < D.θ i₁ + 2 * Real.pi := by
        have hle1 : t ≤ D.θ i₁ + 2 * Real.pi := by linarith [ht.2, min_le_left (D.θ i₁) (D.θ i₂)]
        rcases lt_or_eq_of_le hle1 with hlt | heq'
        · exact hlt
        · exfalso
          subst heq'
          have heqD : D.r i₁ = D.edgeR i₂ j₂ h₂ (D.θ i₁ + 2 * Real.pi) :=
            (D.edgeR_end i₁ j₁ h₁).symm.trans (inv_injective heq)
          have hi1lt : D.θ i₁ < D.θ i₂ := lt_of_le_of_ne
            (by linarith [ht.2, min_le_right (D.θ i₁) (D.θ i₂)])
            (fun h => h1 (D.θ_strictMono.injective h))
          exact (D.avoid_vertex i₂ j₂ h₂ i₁ h1 h2).1
            (D.θ_strictMono.lt_iff_lt.mp hi1lt) heqD.symm
      have hhi2 : t < D.θ i₂ + 2 * Real.pi := by
        have hle2 : t ≤ D.θ i₂ + 2 * Real.pi := by linarith [ht.2, min_le_right (D.θ i₁) (D.θ i₂)]
        rcases lt_or_eq_of_le hle2 with hlt | heq'
        · exact hlt
        · exfalso
          subst heq'
          have heqD : D.edgeR i₁ j₁ h₁ (D.θ i₂ + 2 * Real.pi) = D.r i₂ :=
            (inv_injective heq).trans (D.edgeR_end i₂ j₂ h₂)
          have hi2lt : D.θ i₂ < D.θ i₁ := lt_of_le_of_ne
            (by linarith [ht.2, min_le_left (D.θ i₁) (D.θ i₂)])
            (fun h => h1 (D.θ_strictMono.injective h.symm))
          exact (D.avoid_vertex i₁ j₁ h₁ i₂ h1.symm h3.symm).1
            (D.θ_strictMono.lt_iff_lt.mp hi2lt) heqD
      let ε' := min ε (min (min (t - D.θ j₁) (t - D.θ j₂))
        (min (D.θ i₁ + 2 * Real.pi - t) (D.θ i₂ + 2 * Real.pi - t)))
      refine ⟨ε', by simp only [ε', lt_min_iff]; refine ⟨hε, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩, ?_⟩
      intro a ha b hb
      have hε'le : ε' ≤ ε := min_le_left _ _
      have ha' : a ∈ Set.Ioo (t - ε) t := ⟨by linarith [ha.1], ha.2⟩
      have hb' : b ∈ Set.Ioo t (t + ε) := ⟨hb.1, by linarith [hb.2]⟩
      have hs := hsign a ha' b hb'
      have ha1 : a ∈ Set.Icc (D.θ j₁) (D.θ i₁ + 2 * Real.pi) := by
        have h1' : ε' ≤ t - D.θ j₁ := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have ha2 : a ∈ Set.Icc (D.θ j₂) (D.θ i₂ + 2 * Real.pi) := by
        have h1' : ε' ≤ t - D.θ j₂ := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hb1 : b ∈ Set.Icc (D.θ j₁) (D.θ i₁ + 2 * Real.pi) := by
        have h1' : ε' ≤ D.θ i₁ + 2 * Real.pi - t :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hb2 : b ∈ Set.Icc (D.θ j₂) (D.θ i₂ + 2 * Real.pi) := by
        have h1' : ε' ≤ D.θ i₂ + 2 * Real.pi - t :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have pa1 := D.edgeR_pos i₁ j₁ h₁ a ha1
      have pa2 := D.edgeR_pos i₂ j₂ h₂ a ha2
      have pb1 := D.edgeR_pos i₁ j₁ h₁ b hb1
      have pb2 := D.edgeR_pos i₂ j₂ h₂ b hb2
      have hid : ((D.edgeR i₁ j₁ h₁ a)⁻¹ - (D.edgeR i₂ j₂ h₂ a)⁻¹) *
          ((D.edgeR i₁ j₁ h₁ b)⁻¹ - (D.edgeR i₂ j₂ h₂ b)⁻¹) =
          ((D.edgeR i₁ j₁ h₁ a - D.edgeR i₂ j₂ h₂ a) *
           (D.edgeR i₁ j₁ h₁ b - D.edgeR i₂ j₂ h₂ b)) /
          (D.edgeR i₁ j₁ h₁ a * D.edgeR i₂ j₂ h₂ a * D.edgeR i₁ j₁ h₁ b * D.edgeR i₂ j₂ h₂ b) := by
        field_simp; ring
      rw [hid]
      exact div_neg_of_neg_of_pos hs (by positivity)
    · intro hj1i2 t ht heq
      obtain ⟨ε, hε, hsign⟩ := hpc.2 hj1i2 t ht (inv_injective heq)
      have hlo : D.θ j₁ < t := by
        rcases lt_or_eq_of_le ht.1 with hlt | heq'
        · exact hlt
        · exfalso
          subst heq'
          have heqD : D.r j₁ = D.edgeR i₂ j₂ h₂ (D.θ j₁ + 2 * Real.pi) :=
            (D.edgeR_start i₁ j₁ h₁).symm.trans (inv_injective heq)
          exact (D.avoid_vertex i₂ j₂ h₂ j₁ h3 h4).1 hj1i2 heqD.symm
      have hhi : t < D.θ i₂ := by
        rcases lt_or_eq_of_le ht.2 with hlt | heq'
        · exact hlt
        · exfalso
          subst heq'
          have heqD : D.edgeR i₁ j₁ h₁ (D.θ i₂) = D.r i₂ :=
            (inv_injective heq).trans (D.edgeR_end i₂ j₂ h₂)
          exact (D.avoid_vertex i₁ j₁ h₁ i₂ h1.symm h3.symm).2 hj1i2 heqD
      let ε' := min ε (min (t - D.θ j₁) (D.θ i₂ - t))
      refine ⟨ε', by simp only [ε', lt_min_iff]; exact ⟨hε, by linarith, by linarith⟩, ?_⟩
      intro a ha b hb
      have hε'le : ε' ≤ ε := min_le_left _ _
      have ha' : a ∈ Set.Ioo (t - ε) t := ⟨by linarith [ha.1], ha.2⟩
      have hb' : b ∈ Set.Ioo t (t + ε) := ⟨hb.1, by linarith [hb.2]⟩
      have hs := hsign a ha' b hb'
      have h1' : ε' ≤ t - D.θ j₁ := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2' : ε' ≤ D.θ i₂ - t := le_trans (min_le_right _ _) (min_le_right _ _)
      have ha1 : a ∈ Set.Icc (D.θ j₁) (D.θ i₁ + 2 * Real.pi) :=
        ⟨by linarith [ha.1], by linarith [ha.2, D.θ_lt_two_pi i₂, D.θ_pos i₁]⟩
      have ha2 : a + 2 * Real.pi ∈ Set.Icc (D.θ j₂) (D.θ i₂ + 2 * Real.pi) :=
        ⟨by linarith [ha.1, D.θ_pos j₁, D.θ_lt_two_pi j₂], by linarith [ha.2]⟩
      have hb1 : b ∈ Set.Icc (D.θ j₁) (D.θ i₁ + 2 * Real.pi) :=
        ⟨by linarith [hb.1], by linarith [hb.2, D.θ_lt_two_pi i₂, D.θ_pos i₁]⟩
      have hb2 : b + 2 * Real.pi ∈ Set.Icc (D.θ j₂) (D.θ i₂ + 2 * Real.pi) :=
        ⟨by linarith [hb.1, D.θ_pos j₁, D.θ_lt_two_pi j₂], by linarith [hb.2]⟩
      have pa1 := D.edgeR_pos i₁ j₁ h₁ a ha1
      have pa2 := D.edgeR_pos i₂ j₂ h₂ (a + 2 * Real.pi) ha2
      have pb1 := D.edgeR_pos i₁ j₁ h₁ b hb1
      have pb2 := D.edgeR_pos i₂ j₂ h₂ (b + 2 * Real.pi) hb2
      have hid : ((D.edgeR i₁ j₁ h₁ a)⁻¹ - (D.edgeR i₂ j₂ h₂ (a + 2 * Real.pi))⁻¹) *
          ((D.edgeR i₁ j₁ h₁ b)⁻¹ - (D.edgeR i₂ j₂ h₂ (b + 2 * Real.pi))⁻¹) =
          ((D.edgeR i₁ j₁ h₁ a - D.edgeR i₂ j₂ h₂ (a + 2 * Real.pi)) *
           (D.edgeR i₁ j₁ h₁ b - D.edgeR i₂ j₂ h₂ (b + 2 * Real.pi))) /
          (D.edgeR i₁ j₁ h₁ a * D.edgeR i₂ j₂ h₂ (a + 2 * Real.pi) *
           D.edgeR i₁ j₁ h₁ b * D.edgeR i₂ j₂ h₂ (b + 2 * Real.pi)) := by
        field_simp; ring
      rw [hid]
      exact div_neg_of_neg_of_pos hs (by positivity)
  no_triple_crossing i₁ j₁ h₁ i₂ j₂ h₂ i₃ j₃ h₃ h12 h13 h23 α hα hn1 hn2 hn3 hn4 hn5 hn6 ha₁ ha₂ ha₃ := by
    dsimp only
    rintro ⟨he1, he2⟩
    have hD := D.no_triple_crossing i₁ j₁ h₁ i₂ j₂ h₂ i₃ j₃ h₃ h12 h13 h23 α hα hn1 hn2 hn3 hn4 hn5 hn6 ha₁ ha₂ ha₃
    dsimp only at hD
    rw [← apply_ite Inv.inv, ← apply_ite Inv.inv] at he1
    rw [← apply_ite Inv.inv, ← apply_ite Inv.inv] at he2
    exact hD ⟨inv_injective he1, inv_injective he2⟩

lemma PolarGTDrawing.invert_radAt {n : ℕ} (D : PolarGTDrawing n)
    (i j : Fin n) (h : i < j) (α : ℝ) :
    D.invert.radAt i j h α = (D.radAt i j h α)⁻¹ := by
  unfold PolarGTDrawing.radAt PolarGTDrawing.invert
  dsimp only
  split_ifs <;> rfl

lemma PolarGTDrawing.invert_sameCrossings {n : ℕ} (D : PolarGTDrawing n) :
    ∀ e₁ e₂ : Sym2 (Fin n), D.invert.crossSystem.crosses e₁ e₂ ↔ D.crossSystem.crosses e₁ e₂ := by
  intro e₁ e₂
  constructor
  · rintro ⟨i₁, j₁, h₁, i₂, j₂, h₂, he₁, he₂, h1, h2, h3, h4, α, hα, ha₁, ha₂, heq⟩
    rw [D.invert_radAt, D.invert_radAt] at heq
    exact ⟨i₁, j₁, h₁, i₂, j₂, h₂, he₁, he₂, h1, h2, h3, h4, α, hα, ha₁, ha₂, inv_injective heq⟩
  · rintro ⟨i₁, j₁, h₁, i₂, j₂, h₂, he₁, he₂, h1, h2, h3, h4, α, hα, ha₁, ha₂, heq⟩
    refine ⟨i₁, j₁, h₁, i₂, j₂, h₂, he₁, he₂, h1, h2, h3, h4, α, hα, ha₁, ha₂, ?_⟩
    rw [D.invert_radAt, D.invert_radAt, heq]

lemma PolarGTDrawing.invert_incidentWithPoleCell_origin {n : ℕ} (D : PolarGTDrawing n) (v : Fin n) :
    D.invert.IncidentWithPoleCell .origin v ↔ D.IncidentWithPoleCell .infinity v := by
  have fwd : ∀ (A B : PolarGTDrawing n), (∀ i, B.θ i = A.θ i) → (∀ i, B.r i = (A.r i)⁻¹) →
      (∀ i j h t, B.edgeR i j h t = (A.edgeR i j h t)⁻¹) →
      (∀ v, A.IncidentWithPoleCell .origin v → B.IncidentWithPoleCell .infinity v) := by
    intro A B hθ hr he v ⟨γ, hcont, hpos, h0, h1, havoid⟩
    let γ' : ℝ → ℝ × ℝ := fun t => ((γ t).1, ((γ t).2)⁻¹)
    refine ⟨γ', ?_, fun t ht => inv_pos.mpr (hpos t ht), ?_, ?_, ?_⟩
    · exact ContinuousOn.prodMk (continuous_fst.comp_continuousOn hcont)
        ((continuous_snd.comp_continuousOn hcont).inv₀ (fun t ht => ne_of_gt (hpos t ht)))
    · refine ⟨fun u => ?_, fun i j h t ht => ?_⟩
      · rw [hr u]; exact (inv_lt_inv₀ (A.r_pos u) h0.1).mpr (h0.2.1 u)
      · rw [he i j h t]
        have htA : t ∈ Set.Icc (A.θ j) (A.θ i + 2 * Real.pi) := by simpa [hθ] using ht
        exact (inv_lt_inv₀ (A.edgeR_pos i j h t htA) h0.1).mpr (h0.2.2 i j h t htA)
    · rcases h1 with ⟨k, hk1, hk2⟩
      exact ⟨k, by rw [hθ]; exact hk1, by rw [hr]; exact congr_arg Inv.inv hk2⟩
    · intro t ht hon
      apply havoid t ht
      rcases hon with ⟨u, k, hk1, hk2⟩ | ⟨i, j, h, k, hk1, hk2⟩
      · left; exact ⟨u, k, by rw [← hθ]; exact hk1, inv_injective (by rw [← hr]; exact hk2)⟩
      · right; exact ⟨i, j, h, k, by simpa [hθ] using hk1, inv_injective (by rw [← he]; exact hk2)⟩
  constructor
  · intro h
    exact fwd D.invert D (fun _ => rfl) (fun i => (inv_inv (D.r i)).symm)
      (fun i j h t => (inv_inv (D.edgeR i j h t)).symm) v h
  · intro ⟨γ, hcont, hpos, h0, h1, havoid⟩
    let γ' : ℝ → ℝ × ℝ := fun t => ((γ t).1, ((γ t).2)⁻¹)
    refine ⟨γ', ?_, fun t ht => inv_pos.mpr (hpos t ht), ?_, ?_, ?_⟩
    · exact ContinuousOn.prodMk (continuous_fst.comp_continuousOn hcont)
        ((continuous_snd.comp_continuousOn hcont).inv₀ (fun t ht => ne_of_gt (hpos t ht)))
    · refine ⟨inv_pos.mpr (hpos 0 ⟨le_rfl, zero_le_one⟩), fun u => ?_, fun i j h t ht => ?_⟩
      · exact (inv_lt_inv₀ (hpos 0 ⟨le_rfl, zero_le_one⟩) (D.r_pos u)).mpr (h0.1 u)
      · exact (inv_lt_inv₀ (hpos 0 ⟨le_rfl, zero_le_one⟩) (D.edgeR_pos i j h t ht)).mpr (h0.2 i j h t ht)
    · rcases h1 with ⟨k, hk1, hk2⟩
      exact ⟨k, hk1, congr_arg Inv.inv hk2⟩
    · intro t ht hon
      apply havoid t ht
      rcases hon with ⟨u, k, hk1, hk2⟩ | ⟨i, j, h, k, hk1, hk2⟩
      · left; exact ⟨u, k, hk1, inv_injective hk2⟩
      · right; exact ⟨i, j, h, k, hk1, inv_injective hk2⟩

/-- Delete vertex `v` from `D : PolarGTDrawing (n + 1)` via `v.succAbove`. -/
def PolarGTDrawing.deleteVertex {n : ℕ} (D : PolarGTDrawing (n + 1)) (v : Fin (n + 1)) :
    PolarGTDrawing n where
  θ i := D.θ (v.succAbove i)
  r i := D.r (v.succAbove i)
  θ_pos i := D.θ_pos (v.succAbove i)
  θ_lt_two_pi i := D.θ_lt_two_pi (v.succAbove i)
  θ_strictMono := D.θ_strictMono.comp v.strictMono_succAbove
  r_pos i := D.r_pos (v.succAbove i)
  edgeR i j h := D.edgeR (v.succAbove i) (v.succAbove j) (v.strictMono_succAbove h)
  edgeR_cont i j h := D.edgeR_cont _ _ _
  edgeR_pos i j h := D.edgeR_pos _ _ _
  edgeR_start i j h := D.edgeR_start _ _ _
  edgeR_end i j h := D.edgeR_end _ _ _
  avoid_vertex i j h k hki hkj :=
    ⟨fun hlt => (D.avoid_vertex _ _ _ _ (fun he => hki (v.succAbove_right_injective he))
        (fun he => hkj (v.succAbove_right_injective he))).1 (v.strictMono_succAbove hlt),
     fun hlt => (D.avoid_vertex _ _ _ _ (fun he => hki (v.succAbove_right_injective he))
        (fun he => hkj (v.succAbove_right_injective he))).2 (v.strictMono_succAbove hlt)⟩
  adj_disjoint i₁ j₁ h₁ i₂ j₂ h₂ hne hadj :=
    D.adj_disjoint _ _ _ _ _ _
      (hne.imp (fun h he => h (v.succAbove_right_injective he))
        (fun h he => h (v.succAbove_right_injective he)))
      (by rcases hadj with h | h | h | h
          · exact Or.inl (congr_arg _ h)
          · exact Or.inr (Or.inl (congr_arg _ h))
          · exact Or.inr (Or.inr (Or.inl (congr_arg _ h)))
          · exact Or.inr (Or.inr (Or.inr (congr_arg _ h))))
  disjoint_at_most_one i₁ j₁ h₁ i₂ j₂ h₂ h1 h2 h3 h4 :=
    D.disjoint_at_most_one _ _ _ _ _ _
      (fun he => h1 (v.succAbove_right_injective he))
      (fun he => h2 (v.succAbove_right_injective he))
      (fun he => h3 (v.succAbove_right_injective he))
      (fun he => h4 (v.succAbove_right_injective he))
  proper_crossing i₁ j₁ h₁ i₂ j₂ h₂ h1 h2 h3 h4 := by
    have hpc := D.proper_crossing _ _ (v.strictMono_succAbove h₁) _ _ (v.strictMono_succAbove h₂)
      (fun he => h1 (v.succAbove_right_injective he))
      (fun he => h2 (v.succAbove_right_injective he))
      (fun he => h3 (v.succAbove_right_injective he))
      (fun he => h4 (v.succAbove_right_injective he))
    exact ⟨hpc.1, fun hlt => hpc.2 (v.strictMono_succAbove hlt)⟩
  no_triple_crossing i₁ j₁ h₁ i₂ j₂ h₂ i₃ j₃ h₃ h12 h13 h23 α hα hn1 hn2 hn3 hn4 hn5 hn6 :=
    D.no_triple_crossing _ _ (v.strictMono_succAbove h₁) _ _ (v.strictMono_succAbove h₂)
      _ _ (v.strictMono_succAbove h₃)
      (h12.imp (fun h he => h (v.succAbove_right_injective he))
        (fun h he => h (v.succAbove_right_injective he)))
      (h13.imp (fun h he => h (v.succAbove_right_injective he))
        (fun h he => h (v.succAbove_right_injective he)))
      (h23.imp (fun h he => h (v.succAbove_right_injective he))
        (fun h he => h (v.succAbove_right_injective he)))
      α hα hn1 hn2 hn3 hn4 hn5 hn6

/-! ## 3. One-Dimensional IVT Helpers and Triangle Orientation `triOrient` -/

lemma lt_of_ne_of_lt_right {f g : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, f t ≠ g t) (hb : f b < g b) :
    ∀ t ∈ Set.Icc a b, f t < g t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hgt : g t < f t := lt_of_le_of_ne hle (hne t ht).symm
  have hsub : ContinuousOn (fun x => f x - g x) (Set.Icc t b) :=
    (hf.mono (Set.Icc_subset_Icc_left ht.1)).sub (hg.mono (Set.Icc_subset_Icc_left ht.1))
  have h0 : (0 : ℝ) ∈ Set.Icc (f b - g b) (f t - g t) := ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht.2 hsub h0
  exact hne s ⟨le_trans ht.1 hs.1, hs.2⟩ (sub_eq_zero.mp hfs)

lemma lt_of_ne_of_lt_left {f g : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, f t ≠ g t) (ha : f a < g a) :
    ∀ t ∈ Set.Icc a b, f t < g t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hgt : g t < f t := lt_of_le_of_ne hle (hne t ht).symm
  have hsub : ContinuousOn (fun x => f x - g x) (Set.Icc a t) :=
    (hf.mono (Set.Icc_subset_Icc_right ht.2)).sub (hg.mono (Set.Icc_subset_Icc_right ht.2))
  have h0 : (0 : ℝ) ∈ Set.Icc (f a - g a) (f t - g t) := ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1 hsub h0
  exact hne s ⟨hs.1, le_trans hs.2 ht.2⟩ (sub_eq_zero.mp hfs)

lemma lt_of_ne_of_lt_Ioc {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hne : ∀ t ∈ Set.Ioc a b, f t ≠ g t) (hb : f b < g b) :
    ∀ t ∈ Set.Ioc a b, f t < g t := by
  intro t ht
  exact lt_of_ne_of_lt_right ht.2
    (hf.mono (Set.Icc_subset_Icc_left (le_of_lt ht.1)))
    (hg.mono (Set.Icc_subset_Icc_left (le_of_lt ht.1)))
    (fun s hs => hne s ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩)
    hb t ⟨le_rfl, ht.2⟩

lemma lt_of_ne_of_lt_Ico {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hne : ∀ t ∈ Set.Ico a b, f t ≠ g t) (ha : f a < g a) :
    ∀ t ∈ Set.Ico a b, f t < g t := by
  intro t ht
  exact lt_of_ne_of_lt_left ht.1
    (hf.mono (Set.Icc_subset_Icc_right (le_of_lt ht.2)))
    (hg.mono (Set.Icc_subset_Icc_right (le_of_lt ht.2)))
    (fun s hs => hne s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
    ha t ⟨ht.1, le_rfl⟩

lemma exists_eq_of_sign_change {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfa : f a < g a) (hfb : g b < f b) :
    ∃ t ∈ Set.Ioo a b, f t = g t := by
  have hsub : ContinuousOn (fun x => f x - g x) (Set.Icc a b) := hf.sub hg
  have h0 : (0 : ℝ) ∈ Set.Icc (f a - g a) (f b - g b) := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hsub h0
  have heq : f t = g t := sub_eq_zero.mp hft
  have hne_a : t ≠ a := fun h => by subst h; linarith
  have hne_b : t ≠ b := fun h => by subst h; linarith
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 hne_a.symm, lt_of_le_of_ne ht.2 hne_b⟩, heq⟩

lemma no_crossing_same_side {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfa : f a < g a) (hfb : f b < g b)
    (hsub : Set.Subsingleton {t ∈ Set.Icc a b | f t = g t})
    (hprop : ∀ t ∈ Set.Icc a b, f t = g t →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Set.Ioo (t - ε) t, ∀ y ∈ Set.Ioo t (t + ε),
        (f x - g x) * (f y - g y) < 0) :
    ∀ t ∈ Set.Icc a b, f t ≠ g t := by
  intro t ht heq
  have hat : a < t := lt_of_le_of_ne ht.1 (fun h => by subst h; linarith)
  have htb : t < b := lt_of_le_of_ne ht.2 (fun h => by subst h; linarith)
  obtain ⟨ε, hε, hsign⟩ := hprop t ht heq
  let δ := min (ε / 2) (min ((t - a) / 2) ((b - t) / 2))
  have hδ : 0 < δ := by
    simp only [δ, lt_min_iff]; exact ⟨by linarith, by linarith, by linarith⟩
  have hδ_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_a : δ < t - a := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hδ_b : δ < b - t := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  have hmul := hsign (t - δ) ⟨by linarith, by linarith⟩ (t + δ) ⟨by linarith, by linarith⟩
  have hpos_one : g (t - δ) < f (t - δ) ∨ g (t + δ) < f (t + δ) := by
    by_contra h
    push Not at h
    have : 0 ≤ (f (t - δ) - g (t - δ)) * (f (t + δ) - g (t + δ)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [h.1]) (by linarith [h.2])
    linarith
  rcases hpos_one with hx | hy
  · obtain ⟨s, hs, hfs⟩ := exists_eq_of_sign_change (by linarith : a ≤ t - δ)
      (hf.mono (Set.Icc_subset_Icc_right (by linarith)))
      (hg.mono (Set.Icc_subset_Icc_right (by linarith))) hfa hx
    have hs_in : s ∈ {u ∈ Set.Icc a b | f u = g u} := ⟨⟨le_of_lt hs.1, by linarith [hs.2]⟩, hfs⟩
    have ht_in : t ∈ {u ∈ Set.Icc a b | f u = g u} := ⟨ht, heq⟩
    have hst : s = t := hsub hs_in ht_in
    linarith [hs.2]
  · obtain ⟨s, hs, hfs⟩ := exists_eq_of_sign_change (by linarith : t + δ ≤ b)
      (hg.mono (Set.Icc_subset_Icc_left (by linarith)))
      (hf.mono (Set.Icc_subset_Icc_left (by linarith))) hy hfb
    have hs_in : s ∈ {u ∈ Set.Icc a b | f u = g u} := ⟨⟨by linarith [hs.1], le_of_lt hs.2⟩, hfs.symm⟩
    have ht_in : t ∈ {u ∈ Set.Icc a b | f u = g u} := ⟨ht, heq⟩
    have hst : s = t := hsub hs_in ht_in
    linarith [hs.1]

/-- Helper: `edgeR` of two adjacent edges is unequal on the lifted interval `[θ j_max, θ i_min + 2π]`
    away from their shared endpoint. -/
lemma PolarGTDrawing.adj_edgeR_ne_same_lift {n : ℕ} (D : PolarGTDrawing n)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) (hadj : i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂)
    {t : ℝ} (ht₁ : t ∈ Set.Icc (D.θ j₁) (D.θ i₁ + 2 * Real.pi))
    (ht₂ : t ∈ Set.Icc (D.θ j₂) (D.θ i₂ + 2 * Real.pi))
    (hnot_start : ¬ (t = D.θ j₁ ∧ t = D.θ j₂))
    (hnot_end : ¬ (t = D.θ i₁ + 2 * Real.pi ∧ t = D.θ i₂ + 2 * Real.pi)) :
    D.edgeR i₁ j₁ h₁ t ≠ D.edgeR i₂ j₂ h₂ t := by
  by_cases hlt : t < 2 * Real.pi
  · have hα : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨le_trans (le_of_lt (D.θ_pos j₁)) ht₁.1, hlt⟩
    have h1 : ¬ t ≤ D.θ i₁ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₁) ht₁.1)
    have h2 : ¬ t ≤ D.θ i₂ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₂) ht₂.1)
    have hnot : ¬ ((t = D.θ i₁ ∨ t = D.θ j₁) ∧ (t = D.θ i₂ ∨ t = D.θ j₂)) := by
      rintro ⟨a, b⟩
      have ha : t = D.θ j₁ := a.resolve_left (fun h => h1 (le_of_eq h))
      have hb : t = D.θ j₂ := b.resolve_left (fun h => h2 (le_of_eq h))
      exact hnot_start ⟨ha, hb⟩
    have := D.adj_disjoint i₁ j₁ h₁ i₂ j₂ h₂ hne hadj t hα (Or.inr ht₁.1) (Or.inr ht₂.1) hnot
    simpa [h1, h2] using this
  · push Not at hlt
    set α := t - 2 * Real.pi
    have hα : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith, by linarith [ht₁.2, D.θ_lt_two_pi i₁]⟩
    have h1 : α ≤ D.θ i₁ := by linarith [ht₁.2]
    have h2 : α ≤ D.θ i₂ := by linarith [ht₂.2]
    have hnot : ¬ ((α = D.θ i₁ ∨ α = D.θ j₁) ∧ (α = D.θ i₂ ∨ α = D.θ j₂)) := by
      rintro ⟨a, b⟩
      have ha : α = D.θ i₁ := a.resolve_right (fun h => by linarith [D.θ_strictMono h₁])
      have hb : α = D.θ i₂ := b.resolve_right (fun h => by linarith [D.θ_strictMono h₂])
      exact hnot_end ⟨by linarith, by linarith⟩
    have := D.adj_disjoint i₁ j₁ h₁ i₂ j₂ h₂ hne hadj α hα (Or.inl h1) (Or.inl h2) hnot
    have hadd : α + 2 * Real.pi = t := by ring
    simpa [h1, h2, hadd] using this

/-- Triangle orientation `triOrient D a b c hab hbc`: `true` iff `r a < edgeR b c (θ a + 2π)`. -/
noncomputable def PolarGTDrawing.triOrient {n : ℕ} (D : PolarGTDrawing n)
    (a b c : Fin n) (_hab : a < b) (hbc : b < c) : Bool :=
  @decide (D.r a < D.edgeR b c hbc (D.θ a + 2 * Real.pi)) (Classical.dec _)

lemma PolarGTDrawing.triOrient_eq_true_iff {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    D.triOrient a b c hab hbc = true ↔ D.r a < D.edgeR b c hbc (D.θ a + 2 * Real.pi) := by
  simp [PolarGTDrawing.triOrient]

lemma PolarGTDrawing.triOrient_eq_false_iff {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    D.triOrient a b c hab hbc = false ↔ D.edgeR b c hbc (D.θ a + 2 * Real.pi) < D.r a := by
  have hne : D.edgeR b c hbc (D.θ a + 2 * Real.pi) ≠ D.r a :=
    (D.avoid_vertex b c hbc a (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc))).1 hab
  simp only [PolarGTDrawing.triOrient, decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hne, fun h => le_of_lt h⟩

lemma PolarGTDrawing.triOrient_invert {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    D.invert.triOrient a b c hab hbc = !D.triOrient a b c hab hbc := by
  have hta : D.θ a + 2 * Real.pi ∈ Set.Icc (D.θ c) (D.θ b + 2 * Real.pi) :=
    ⟨by linarith [D.θ_pos a, D.θ_lt_two_pi c], by linarith [D.θ_strictMono hab]⟩
  have hpos1 := D.r_pos a
  have hpos2 := D.edgeR_pos b c hbc (D.θ a + 2 * Real.pi) hta
  cases h : D.triOrient a b c hab hbc
  · rw [Bool.not_false, D.invert.triOrient_eq_true_iff]
    have hlt := (D.triOrient_eq_false_iff hab hbc).mp h
    exact (inv_lt_inv₀ hpos1 hpos2).mpr hlt
  · rw [Bool.not_true, D.invert.triOrient_eq_false_iff]
    have hlt := (D.triOrient_eq_true_iff hab hbc).mp h
    exact (inv_lt_inv₀ hpos2 hpos1).mpr hlt

/-- Strict radial ordering of the three edges of triangle `{a, b, c}` (`a < b < c`) on
    `[θ c, θ a + 2π]` when `triOrient = true`. -/
lemma PolarGTDrawing.triangle_order_true {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (htri : D.triOrient a b c hab hbc = true) :
    (∀ t ∈ Set.Icc (D.θ c) (D.θ a + 2 * Real.pi),
      D.edgeR a b hab t < D.edgeR b c hbc t) ∧
    (∀ t ∈ Set.Ioc (D.θ c) (D.θ a + 2 * Real.pi),
      D.edgeR a c (lt_trans hab hbc) t < D.edgeR b c hbc t) ∧
    (∀ t ∈ Set.Ico (D.θ c) (D.θ a + 2 * Real.pi),
      D.edgeR a b hab t < D.edgeR a c (lt_trans hab hbc) t) ∧
    D.edgeR a b hab (D.θ c) < D.r c := by
  have hac := lt_trans hab hbc
  have hθab : D.θ a < D.θ b := D.θ_strictMono hab
  have hθbc : D.θ b < D.θ c := D.θ_strictMono hbc
  have hca : D.θ c ≤ D.θ a + 2 * Real.pi := by linarith [D.θ_pos a, D.θ_lt_two_pi c]
  have hra : D.r a < D.edgeR b c hbc (D.θ a + 2 * Real.pi) :=
    (D.triOrient_eq_true_iff hab hbc).mp htri
  have hcont_ab : ContinuousOn (D.edgeR a b hab) (Set.Icc (D.θ c) (D.θ a + 2 * Real.pi)) :=
    (D.edgeR_cont a b hab).mono (Set.Icc_subset_Icc_left (le_of_lt hθbc))
  have hcont_ac : ContinuousOn (D.edgeR a c hac) (Set.Icc (D.θ c) (D.θ a + 2 * Real.pi)) :=
    D.edgeR_cont a c hac
  have hcont_bc : ContinuousOn (D.edgeR b c hbc) (Set.Icc (D.θ c) (D.θ a + 2 * Real.pi)) :=
    (D.edgeR_cont b c hbc).mono (Set.Icc_subset_Icc_right (by linarith))
  have hab_bc : ∀ t ∈ Set.Icc (D.θ c) (D.θ a + 2 * Real.pi), D.edgeR a b hab t < D.edgeR b c hbc t := by
    apply lt_of_ne_of_lt_right hca hcont_ab hcont_bc
    · intro t ht
      exact D.adj_edgeR_ne_same_lift hab hbc (Or.inl (ne_of_lt hab)) (Or.inr (Or.inr (Or.inl rfl)))
        ⟨le_trans (le_of_lt hθbc) ht.1, ht.2⟩ ⟨ht.1, by linarith [ht.2]⟩
        (fun ⟨h1, h2⟩ => by linarith) (fun ⟨h1, h2⟩ => by linarith)
    · rw [D.edgeR_end a b hab]; exact hra
  have hrc : D.edgeR a b hab (D.θ c) < D.r c := by
    have h := hab_bc (D.θ c) ⟨le_rfl, hca⟩
    rwa [D.edgeR_start b c hbc] at h
  have hac_bc : ∀ t ∈ Set.Ioc (D.θ c) (D.θ a + 2 * Real.pi), D.edgeR a c hac t < D.edgeR b c hbc t := by
    apply lt_of_ne_of_lt_Ioc hcont_ac hcont_bc
    · intro t ht
      exact D.adj_edgeR_ne_same_lift hac hbc (Or.inl (ne_of_lt hab)) (Or.inr (Or.inr (Or.inr rfl)))
        ⟨le_of_lt ht.1, ht.2⟩ ⟨le_of_lt ht.1, by linarith [ht.2]⟩
        (fun ⟨h1, _⟩ => ne_of_gt ht.1 h1) (fun ⟨h1, h2⟩ => by linarith)
    · rw [D.edgeR_end a c hac]; exact hra
  have hab_ac : ∀ t ∈ Set.Ico (D.θ c) (D.θ a + 2 * Real.pi), D.edgeR a b hab t < D.edgeR a c hac t := by
    apply lt_of_ne_of_lt_Ico hcont_ab hcont_ac
    · intro t ht
      exact D.adj_edgeR_ne_same_lift hab hac (Or.inr (ne_of_lt hbc)) (Or.inl rfl)
        ⟨le_trans (le_of_lt hθbc) ht.1, le_of_lt ht.2⟩ ⟨ht.1, le_of_lt ht.2⟩
        (fun ⟨h1, h2⟩ => by linarith) (fun ⟨h1, _⟩ => ne_of_lt ht.2 h1)
    · rw [D.edgeR_start a c hac]; exact hrc
  exact ⟨hab_bc, hac_bc, hab_ac, hrc⟩

/-- Strict radial ordering of triangle `{a, b, c}` when `triOrient = false` (via `D.invert`). -/
lemma PolarGTDrawing.triangle_order_false {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (htri : D.triOrient a b c hab hbc = false) :
    (∀ t ∈ Set.Icc (D.θ c) (D.θ a + 2 * Real.pi),
      D.edgeR b c hbc t < D.edgeR a b hab t) ∧
    (∀ t ∈ Set.Ioc (D.θ c) (D.θ a + 2 * Real.pi),
      D.edgeR b c hbc t < D.edgeR a c (lt_trans hab hbc) t) ∧
    (∀ t ∈ Set.Ico (D.θ c) (D.θ a + 2 * Real.pi),
      D.edgeR a c (lt_trans hab hbc) t < D.edgeR a b hab t) ∧
    D.r c < D.edgeR a b hab (D.θ c) := by
  have hac := lt_trans hab hbc
  have hθab : D.θ a < D.θ b := D.θ_strictMono hab
  have hθbc : D.θ b < D.θ c := D.θ_strictMono hbc
  have hinv : D.invert.triOrient a b c hab hbc = true := by rw [D.triOrient_invert, htri]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := D.invert.triangle_order_true hab hbc hinv
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact (inv_lt_inv₀ (D.edgeR_pos a b hab t ⟨le_trans (le_of_lt hθbc) ht.1, ht.2⟩)
      (D.edgeR_pos b c hbc t ⟨ht.1, by linarith [ht.2]⟩)).mp (h1 t ht)
  · exact (inv_lt_inv₀ (D.edgeR_pos a c hac t ⟨le_of_lt ht.1, ht.2⟩)
      (D.edgeR_pos b c hbc t ⟨le_of_lt ht.1, by linarith [ht.2]⟩)).mp (h2 t ht)
  · exact (inv_lt_inv₀ (D.edgeR_pos a b hab t ⟨le_trans (le_of_lt hθbc) ht.1, le_of_lt ht.2⟩)
      (D.edgeR_pos a c hac t ⟨ht.1, le_of_lt ht.2⟩)).mp (h3 t ht)
  · exact (inv_lt_inv₀ (D.edgeR_pos a b hab (D.θ c) ⟨le_of_lt hθbc, by linarith [D.θ_pos a, D.θ_lt_two_pi c]⟩)
      (D.r_pos c)).mp h4

/-! ## 4. Four-Vertex Classification and Five-Vertex `LocallyTwisted5` -/

/-- Valid 4-vertex orientation quadruple law (the exact 6 allowed patterns out of 16). -/
def quadValid (b1 b2 b3 b4 : Bool) : Bool :=
  (b1 == b2 && b2 == b3) || (b1 != b2 && b2 == b3 && b3 == b4)

/-- Helper: `edgesCross` witnessed on a lifted `t ∈ Icc (max (θ j₁) (θ j₂)) (min (θ i₁) (θ i₂) + 2π)`. -/
private lemma PolarGTDrawing.edgesCross_of_same_lift {n : ℕ} (D : PolarGTDrawing n)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (h1 : i₁ ≠ i₂) (h2 : i₁ ≠ j₂) (h3 : j₁ ≠ i₂) (h4 : j₁ ≠ j₂)
    {t : ℝ} (ht₁ : t ∈ Set.Icc (D.θ j₁) (D.θ i₁ + 2 * Real.pi))
    (ht₂ : t ∈ Set.Icc (D.θ j₂) (D.θ i₂ + 2 * Real.pi))
    (heq : D.edgeR i₁ j₁ h₁ t = D.edgeR i₂ j₂ h₂ t) :
    D.crossSystem.crosses s(i₁, j₁) s(i₂, j₂) := by
  by_cases hlt : t < 2 * Real.pi
  · have hα : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨le_trans (le_of_lt (D.θ_pos j₁)) ht₁.1, hlt⟩
    have hn1 : ¬ t ≤ D.θ i₁ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₁) ht₁.1)
    have hn2 : ¬ t ≤ D.θ i₂ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₂) ht₂.1)
    exact ⟨i₁, j₁, h₁, i₂, j₂, h₂, rfl, rfl, h1, h2, h3, h4, t, hα, Or.inr ht₁.1, Or.inr ht₂.1,
      by simp [PolarGTDrawing.radAt, hn1, hn2, heq]⟩
  · push Not at hlt
    set α := t - 2 * Real.pi
    have hα : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith, by linarith [ht₁.2, D.θ_lt_two_pi i₁]⟩
    have ha1 : α ≤ D.θ i₁ := by linarith [ht₁.2]
    have ha2 : α ≤ D.θ i₂ := by linarith [ht₂.2]
    have hadd : α + 2 * Real.pi = t := by ring
    exact ⟨i₁, j₁, h₁, i₂, j₂, h₂, rfl, rfl, h1, h2, h3, h4, α, hα, Or.inl ha1, Or.inl ha2,
      by simp [PolarGTDrawing.radAt, ha1, ha2, hadd, heq]⟩

/-- Helper: `edgesCross` witnessed on the middle interval `[θ j₁, θ i₂]` (`j₁ < i₂`). -/
private lemma PolarGTDrawing.edgesCross_of_shift_lift {n : ℕ} (D : PolarGTDrawing n)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hj1i2 : j₁ < i₂)
    {α : ℝ} (hα : α ∈ Set.Icc (D.θ j₁) (D.θ i₂))
    (heq : D.edgeR i₁ j₁ h₁ α = D.edgeR i₂ j₂ h₂ (α + 2 * Real.pi)) :
    D.crossSystem.crosses s(i₁, j₁) s(i₂, j₂) := by
  have h1 : i₁ ≠ i₂ := ne_of_lt (lt_trans h₁ hj1i2)
  have h2 : i₁ ≠ j₂ := ne_of_lt (lt_trans (lt_trans h₁ hj1i2) h₂)
  have h3 : j₁ ≠ i₂ := ne_of_lt hj1i2
  have h4 : j₁ ≠ j₂ := ne_of_lt (lt_trans hj1i2 h₂)
  have hαIco : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨le_trans (le_of_lt (D.θ_pos j₁)) hα.1, lt_of_le_of_lt hα.2 (D.θ_lt_two_pi i₂)⟩
  have hn1 : ¬ α ≤ D.θ i₁ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₁) hα.1)
  exact ⟨i₁, j₁, h₁, i₂, j₂, h₂, rfl, rfl, h1, h2, h3, h4, α, hαIco, Or.inr hα.1, Or.inl hα.2,
    by simp [PolarGTDrawing.radAt, hn1, hα.2, heq]⟩

/-- Helper: unpack `D.crossSystem.crosses s(i₁, j₁) s(i₂, j₂)` for `i₁ < j₁`, `i₂ < j₂`, disjoint. -/
private lemma PolarGTDrawing.edgesCross_unpack {n : ℕ} (D : PolarGTDrawing n)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (_h1 : i₁ ≠ i₂) (_h2 : i₁ ≠ j₂) (_h3 : j₁ ≠ i₂) (_h4 : j₁ ≠ j₂)
    (hcr : D.crossSystem.crosses s(i₁, j₁) s(i₂, j₂)) :
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (α ≤ D.θ i₁ ∨ D.θ j₁ ≤ α) ∧ (α ≤ D.θ i₂ ∨ D.θ j₂ ≤ α) ∧
      D.radAt i₁ j₁ h₁ α = D.radAt i₂ j₂ h₂ α := by
  rcases hcr with ⟨a₁, b₁, ha₁, a₂, b₂, ha₂, he₁, he₂, _, _, _, _, α, hα, hact₁, hact₂, heq⟩
  have heq_ord : ∀ {u v x y : Fin n}, u < v → x < y → s(u, v) = s(x, y) → u = x ∧ v = y := by
    intro u v x y huv hxy h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (lt_trans huv hxy) (lt_irrefl u)
  obtain ⟨rfl, rfl⟩ := heq_ord h₁ ha₁ he₁
  obtain ⟨rfl, rfl⟩ := heq_ord h₂ ha₂ he₂
  exact ⟨α, hα, hact₁, hact₂, heq⟩

/-- Subsingleton on the same-lift interval derived from `D.disjoint_at_most_one`. -/
private lemma PolarGTDrawing.subsingleton_same_lift {n : ℕ} (D : PolarGTDrawing n)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (h1 : i₁ ≠ i₂) (h2 : i₁ ≠ j₂) (h3 : j₁ ≠ i₂) (h4 : j₁ ≠ j₂) :
    Set.Subsingleton {t ∈ Set.Icc (max (D.θ j₁) (D.θ j₂)) (min (D.θ i₁) (D.θ i₂) + 2 * Real.pi) |
      D.edgeR i₁ j₁ h₁ t = D.edgeR i₂ j₂ h₂ t} := by
  have to_alpha : ∀ t ∈ Set.Icc (max (D.θ j₁) (D.θ j₂)) (min (D.θ i₁) (D.θ i₂) + 2 * Real.pi),
      D.edgeR i₁ j₁ h₁ t = D.edgeR i₂ j₂ h₂ t →
      let α := if t < 2 * Real.pi then t else t - 2 * Real.pi
      α ∈ {α : ℝ | α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (α ≤ D.θ i₁ ∨ D.θ j₁ ≤ α) ∧ (α ≤ D.θ i₂ ∨ D.θ j₂ ≤ α) ∧
        (if α ≤ D.θ i₁ then D.edgeR i₁ j₁ h₁ (α + 2 * Real.pi) else D.edgeR i₁ j₁ h₁ α) =
        (if α ≤ D.θ i₂ then D.edgeR i₂ j₂ h₂ (α + 2 * Real.pi) else D.edgeR i₂ j₂ h₂ α)} := by
    intro t ht heq
    have hj1 : D.θ j₁ ≤ t := le_trans (le_max_left _ _) ht.1
    have hj2 : D.θ j₂ ≤ t := le_trans (le_max_right _ _) ht.1
    have hi1 : t ≤ D.θ i₁ + 2 * Real.pi := by linarith [ht.2, min_le_left (D.θ i₁) (D.θ i₂)]
    have hi2 : t ≤ D.θ i₂ + 2 * Real.pi := by linarith [ht.2, min_le_right (D.θ i₁) (D.θ i₂)]
    dsimp only
    split_ifs with hlt
    · have hn1 : ¬ t ≤ D.θ i₁ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₁) hj1)
      have hn2 : ¬ t ≤ D.θ i₂ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₂) hj2)
      refine ⟨⟨le_trans (le_of_lt (D.θ_pos j₁)) hj1, hlt⟩, Or.inr hj1, Or.inr hj2, ?_⟩
      simp [hn1, hn2, heq]
    · push Not at hlt
      have ha1 : t - 2 * Real.pi ≤ D.θ i₁ := by linarith
      have ha2 : t - 2 * Real.pi ≤ D.θ i₂ := by linarith
      refine ⟨⟨by linarith, by linarith [D.θ_lt_two_pi i₁]⟩, Or.inl ha1, Or.inl ha2, ?_⟩
      have hadd : t - 2 * Real.pi + 2 * Real.pi = t := by ring
      simp [ha1, ha2, hadd, heq]
  intro t₁ ⟨ht₁, he₁⟩ t₂ ⟨ht₂, he₂⟩
  have hα := D.disjoint_at_most_one i₁ j₁ h₁ i₂ j₂ h₂ h1 h2 h3 h4
    (to_alpha t₁ ht₁ he₁) (to_alpha t₂ ht₂ he₂)
  have hi1_lt : min (D.θ i₁) (D.θ i₂) < max (D.θ j₁) (D.θ j₂) := by
    calc min (D.θ i₁) (D.θ i₂) ≤ D.θ i₁ := min_le_left _ _
      _ < D.θ j₁ := D.θ_strictMono h₁
      _ ≤ max (D.θ j₁) (D.θ j₂) := le_max_left _ _
  split_ifs at hα with hlt1 hlt2
  · exact hα
  · linarith [ht₁.1, ht₂.2]
  · linarith [ht₂.1, ht₁.2]
  · linarith

/-- Subsingleton on the shifted-lift interval `[θ j₁, θ i₂]` (`j₁ < i₂`). -/
private lemma PolarGTDrawing.subsingleton_shift_lift {n : ℕ} (D : PolarGTDrawing n)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hj1i2 : j₁ < i₂) :
    Set.Subsingleton {t ∈ Set.Icc (D.θ j₁) (D.θ i₂) |
      D.edgeR i₁ j₁ h₁ t = D.edgeR i₂ j₂ h₂ (t + 2 * Real.pi)} := by
  have h1 : i₁ ≠ i₂ := ne_of_lt (lt_trans h₁ hj1i2)
  have h2 : i₁ ≠ j₂ := ne_of_lt (lt_trans (lt_trans h₁ hj1i2) h₂)
  have h3 : j₁ ≠ i₂ := ne_of_lt hj1i2
  have h4 : j₁ ≠ j₂ := ne_of_lt (lt_trans hj1i2 h₂)
  intro t₁ ⟨ht₁, he₁⟩ t₂ ⟨ht₂, he₂⟩
  apply D.disjoint_at_most_one i₁ j₁ h₁ i₂ j₂ h₂ h1 h2 h3 h4
  · have hn1 : ¬ t₁ ≤ D.θ i₁ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₁) ht₁.1)
    exact ⟨⟨le_trans (le_of_lt (D.θ_pos j₁)) ht₁.1, lt_of_le_of_lt ht₁.2 (D.θ_lt_two_pi i₂)⟩,
      Or.inr ht₁.1, Or.inl ht₁.2, by simp [hn1, ht₁.2, he₁]⟩
  · have hn1 : ¬ t₂ ≤ D.θ i₁ := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono h₁) ht₂.1)
    exact ⟨⟨le_trans (le_of_lt (D.θ_pos j₁)) ht₂.1, lt_of_le_of_lt ht₂.2 (D.θ_lt_two_pi i₂)⟩,
      Or.inr ht₂.1, Or.inl ht₂.2, by simp [hn1, ht₂.2, he₂]⟩

/-- Core 4-vertex classification when `triOrient D a b c = true`. -/
private lemma PolarGTDrawing.four_vertex_class_true {n : ℕ} (D : PolarGTDrawing n)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hs_abc : D.triOrient a b c hab hbc = true) :
    quadValid true (D.triOrient a b d hab (lt_trans hbc hcd))
      (D.triOrient a c d (lt_trans hab hbc) hcd) (D.triOrient b c d hbc hcd) = true ∧
    (D.crossSystem.crosses s(a, d) s(b, c) ↔ D.triOrient b c d hbc hcd = true) ∧
    (D.crossSystem.crosses s(a, b) s(c, d) ↔ D.triOrient b c d hbc hcd = false) ∧
    ¬ D.crossSystem.crosses s(a, c) s(b, d) := by
  have hac := lt_trans hab hbc
  have had := lt_trans hac hcd
  have hbd := lt_trans hbc hcd
  have hθab := D.θ_strictMono hab
  have hθbc := D.θ_strictMono hbc
  have hθcd := D.θ_strictMono hcd
  have hda : D.θ d ≤ D.θ a + 2 * Real.pi := by linarith [D.θ_pos a, D.θ_lt_two_pi d]
  have hdb : D.θ d ≤ D.θ b + 2 * Real.pi := by linarith [D.θ_pos b, D.θ_lt_two_pi d]
  obtain ⟨hab_bc, hac_bc, hab_ac, hrc⟩ := D.triangle_order_true hab hbc hs_abc
  have hra_bc : D.r a < D.edgeR b c hbc (D.θ a + 2 * Real.pi) :=
    (D.triOrient_eq_true_iff hab hbc).mp hs_abc
  have hθd_in : D.θ d ∈ Set.Ioo (D.θ c) (D.θ a + 2 * Real.pi) :=
    ⟨hθcd, by linarith [D.θ_pos a, D.θ_lt_two_pi d]⟩
  have hab_lt_ac : D.edgeR a b hab (D.θ d) < D.edgeR a c hac (D.θ d) :=
    hab_ac (D.θ d) ⟨le_of_lt hθd_in.1, hθd_in.2⟩
  have hac_lt_bc : D.edgeR a c hac (D.θ d) < D.edgeR b c hbc (D.θ d) :=
    hac_bc (D.θ d) ⟨hθd_in.1, le_of_lt hθd_in.2⟩
  have hne_ab : D.edgeR a b hab (D.θ d) ≠ D.r d :=
    (D.avoid_vertex a b hab d (ne_of_lt had).symm (ne_of_lt hbd).symm).2 hbd
  have hne_ac : D.edgeR a c hac (D.θ d) ≠ D.r d :=
    (D.avoid_vertex a c hac d (ne_of_lt had).symm (ne_of_lt hcd).symm).2 hcd
  have hne_bc : D.edgeR b c hbc (D.θ d) ≠ D.r d :=
    (D.avoid_vertex b c hbc d (ne_of_lt hbd).symm (ne_of_lt hcd).symm).2 hcd
  -- Common helper comparisons from r d relative to edgeR at θ d
  have hcont_ab_da : ContinuousOn (D.edgeR a b hab) (Set.Icc (D.θ d) (D.θ a + 2 * Real.pi)) :=
    (D.edgeR_cont a b hab).mono (Set.Icc_subset_Icc_left (le_of_lt (lt_trans hθbc hθcd)))
  have hcont_ac_da : ContinuousOn (D.edgeR a c hac) (Set.Icc (D.θ d) (D.θ a + 2 * Real.pi)) :=
    (D.edgeR_cont a c hac).mono (Set.Icc_subset_Icc_left (le_of_lt hθcd))
  have hcont_bc_da : ContinuousOn (D.edgeR b c hbc) (Set.Icc (D.θ d) (D.θ a + 2 * Real.pi)) :=
    (D.edgeR_cont b c hbc).mono (Set.Icc_subset_Icc (le_of_lt hθcd) (by linarith))
  have hcont_ad_da : ContinuousOn (D.edgeR a d had) (Set.Icc (D.θ d) (D.θ a + 2 * Real.pi)) :=
    D.edgeR_cont a d had
  have hcont_bd_da : ContinuousOn (D.edgeR b d hbd) (Set.Icc (D.θ d) (D.θ a + 2 * Real.pi)) :=
    (D.edgeR_cont b d hbd).mono (Set.Icc_subset_Icc_right (by linarith))
  have hcont_cd_da : ContinuousOn (D.edgeR c d hcd) (Set.Icc (D.θ d) (D.θ a + 2 * Real.pi)) :=
    (D.edgeR_cont c d hcd).mono (Set.Icc_subset_Icc_right (by linarith))
  have hcont_bc_db : ContinuousOn (D.edgeR b c hbc) (Set.Icc (D.θ d) (D.θ b + 2 * Real.pi)) :=
    (D.edgeR_cont b c hbc).mono (Set.Icc_subset_Icc_left (le_of_lt hθcd))
  have hcont_cd_db : ContinuousOn (D.edgeR c d hcd) (Set.Icc (D.θ d) (D.θ b + 2 * Real.pi)) :=
    (D.edgeR_cont c d hcd).mono (Set.Icc_subset_Icc_right (by linarith))
  -- Disjointness of adjacent pairs on [θ d, θ a + 2π] and [θ d, θ b + 2π]
  have hne_bd_ab : ∀ t ∈ Set.Icc (D.θ d) (D.θ a + 2 * Real.pi), D.edgeR b d hbd t ≠ D.edgeR a b hab t := by
    intro t ht
    exact D.adj_edgeR_ne_same_lift hbd hab (Or.inl (ne_of_lt hab).symm) (Or.inr (Or.inl rfl))
      ⟨ht.1, by linarith [ht.2]⟩ ⟨le_trans (le_of_lt (lt_trans hθbc hθcd)) ht.1, ht.2⟩
      (fun ⟨h1, h2⟩ => by linarith) (fun ⟨h1, h2⟩ => by linarith)
  have hne_cd_ac : ∀ t ∈ Set.Icc (D.θ d) (D.θ a + 2 * Real.pi), D.edgeR c d hcd t ≠ D.edgeR a c hac t := by
    intro t ht
    exact D.adj_edgeR_ne_same_lift hcd hac (Or.inl (ne_of_lt hac).symm) (Or.inr (Or.inl rfl))
      ⟨ht.1, by linarith [ht.2]⟩ ⟨le_trans (le_of_lt hθcd) ht.1, ht.2⟩
      (fun ⟨h1, h2⟩ => by linarith) (fun ⟨h1, h2⟩ => by linarith)
  have hne_cd_bc : ∀ t ∈ Set.Icc (D.θ d) (D.θ b + 2 * Real.pi), D.edgeR c d hcd t ≠ D.edgeR b c hbc t := by
    intro t ht
    exact D.adj_edgeR_ne_same_lift hcd hbc (Or.inl (ne_of_lt hbc).symm) (Or.inr (Or.inl rfl))
      ⟨ht.1, by linarith [ht.2]⟩ ⟨le_trans (le_of_lt hθcd) ht.1, ht.2⟩
      (fun ⟨h1, h2⟩ => by linarith) (fun ⟨h1, h2⟩ => by linarith)
  -- Helper: no crossing of ad×bc or ac×bd reduces to checking [θ d, θ a + 2π]
  have no_ad_bc_of : (∀ t ∈ Set.Icc (D.θ d) (D.θ a + 2 * Real.pi),
      D.edgeR a d had t ≠ D.edgeR b c hbc t) → ¬ D.crossSystem.crosses s(a, d) s(b, c) := by
    intro hall hcr
    obtain ⟨α, hα, ha1, ha2, heq⟩ :=
      D.edgesCross_unpack had hbc (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbd).symm (ne_of_lt hcd).symm hcr
    by_cases hle : α ≤ D.θ a
    · have hleb : α ≤ D.θ b := le_trans hle (le_of_lt hθab)
      simp only [PolarGTDrawing.radAt, hle, hleb, ↓reduceIte] at heq
      exact hall (α + 2 * Real.pi) ⟨by linarith [hα.1, D.θ_lt_two_pi d], by linarith⟩ heq
    · have hda' : D.θ d ≤ α := ha1.resolve_left hle
      have hn2 : ¬ α ≤ D.θ b := not_le.mpr (lt_of_lt_of_le (lt_trans hθbc hθcd) hda')
      simp only [PolarGTDrawing.radAt, hle, hn2, ↓reduceIte] at heq
      exact hall α ⟨hda', by linarith [hα.2, D.θ_pos a]⟩ heq
  have no_ac_bd_of : (∀ t ∈ Set.Icc (D.θ d) (D.θ a + 2 * Real.pi),
      D.edgeR a c hac t ≠ D.edgeR b d hbd t) → ¬ D.crossSystem.crosses s(a, c) s(b, d) := by
    intro hall hcr
    obtain ⟨α, hα, ha1, ha2, heq⟩ :=
      D.edgesCross_unpack hac hbd (ne_of_lt hab) (ne_of_lt had) (ne_of_lt hbc).symm (ne_of_lt hcd) hcr
    by_cases hle : α ≤ D.θ a
    · have hleb : α ≤ D.θ b := le_trans hle (le_of_lt hθab)
      simp only [PolarGTDrawing.radAt, hle, hleb, ↓reduceIte] at heq
      exact hall (α + 2 * Real.pi) ⟨by linarith [hα.1, D.θ_lt_two_pi d], by linarith⟩ heq
    · have hca' : D.θ c ≤ α := ha1.resolve_left hle
      have hn2 : ¬ α ≤ D.θ b := not_le.mpr (lt_of_lt_of_le hθbc hca')
      have hda' : D.θ d ≤ α := ha2.resolve_left hn2
      simp only [PolarGTDrawing.radAt, hle, hn2, ↓reduceIte] at heq
      exact hall α ⟨hda', by linarith [hα.2, D.θ_pos a]⟩ heq
  -- Helper: when s_bcd = false, ab × cd crosses on [θ b, θ c]
  have ab_cd_of_bcd_false : D.triOrient b c d hbc hcd = false →
      D.crossSystem.crosses s(a, b) s(c, d) := by
    intro hbcd_f
    have hlt_b : D.edgeR c d hcd (D.θ b + 2 * Real.pi) < D.r b :=
      (D.triOrient_eq_false_iff hbc hcd).mp hbcd_f
    have hcont1 : ContinuousOn (D.edgeR a b hab) (Set.Icc (D.θ b) (D.θ c)) :=
      (D.edgeR_cont a b hab).mono (Set.Icc_subset_Icc_right (by linarith [D.θ_pos a, D.θ_lt_two_pi c]))
    have hcont2 : ContinuousOn (fun α => D.edgeR c d hcd (α + 2 * Real.pi)) (Set.Icc (D.θ b) (D.θ c)) :=
      (D.edgeR_cont c d hcd).comp (continuous_id.add continuous_const).continuousOn
        (fun x hx => ⟨by linarith [hx.1, D.θ_pos b, D.θ_lt_two_pi d], by linarith [hx.2]⟩)
    obtain ⟨α, hα, heq⟩ := exists_eq_of_sign_change (le_of_lt hθbc) hcont2 hcont1
      (by rwa [D.edgeR_start a b hab]) (by rwa [D.edgeR_end c d hcd])
    exact D.edgesCross_of_shift_lift hab hcd hbc ⟨le_of_lt hα.1, le_of_lt hα.2⟩ heq.symm
  -- Split on the 4 intervals for r d!
  by_cases h1 : D.r d < D.edgeR a b hab (D.θ d)
  · -- Case 1: r d < edgeR a b (θ d) -> (T, F, F, F)
    have hbd_lt_ab := lt_of_ne_of_lt_left hda hcont_bd_da hcont_ab_da hne_bd_ab (by rwa [D.edgeR_start b d hbd])
    have hcd_lt_ac := lt_of_ne_of_lt_left hda hcont_cd_da hcont_ac_da hne_cd_ac
      (by rw [D.edgeR_start c d hcd]; linarith)
    have hcd_lt_bc := lt_of_ne_of_lt_left hdb hcont_cd_db hcont_bc_db hne_cd_bc
      (by rw [D.edgeR_start c d hcd]; linarith)
    have hs_abd : D.triOrient a b d hab hbd = false := by
      rw [D.triOrient_eq_false_iff]
      have h := hbd_lt_ab (D.θ a + 2 * Real.pi) ⟨hda, le_rfl⟩
      rwa [D.edgeR_end a b hab] at h
    have hs_acd : D.triOrient a c d hac hcd = false := by
      rw [D.triOrient_eq_false_iff]
      have h := hcd_lt_ac (D.θ a + 2 * Real.pi) ⟨hda, le_rfl⟩
      rwa [D.edgeR_end a c hac] at h
    have hs_bcd : D.triOrient b c d hbc hcd = false := by
      rw [D.triOrient_eq_false_iff]
      have h := hcd_lt_bc (D.θ b + 2 * Real.pi) ⟨hdb, le_rfl⟩
      rwa [D.edgeR_end b c hbc] at h
    refine ⟨by simp [hs_abd, hs_acd, hs_bcd, quadValid], ?_, ?_, ?_⟩
    · simp only [hs_bcd, Bool.false_eq_true, iff_false]
      apply no_ad_bc_of
      apply no_crossing_same_side hda hcont_ad_da hcont_bc_da
        (by rw [D.edgeR_start a d had]; linarith) (by rw [D.edgeR_end a d had]; exact hra_bc)
        (by simpa [max_eq_left (le_of_lt hθcd), min_eq_left (le_of_lt hθab)] using
          D.subsingleton_same_lift had hbc (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbd).symm (ne_of_lt hcd).symm)
        (by simpa [max_eq_left (le_of_lt hθcd), min_eq_left (le_of_lt hθab)] using
          (D.proper_crossing a d had b c hbc (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbd).symm (ne_of_lt hcd).symm).1)
    · simp only [hs_bcd, iff_true]; exact ab_cd_of_bcd_false hs_bcd
    · apply no_ac_bd_of
      intro t ht heq
      have h_bd_ab := hbd_lt_ab t ht
      by_cases hlast : t = D.θ a + 2 * Real.pi
      · subst hlast
        rw [D.edgeR_end a c hac] at heq
        rw [D.edgeR_end a b hab] at h_bd_ab
        linarith
      · have h_ab_ac := hab_ac t ⟨le_trans (le_of_lt hθcd) ht.1, lt_of_le_of_ne ht.2 hlast⟩
        linarith
  · push Not at h1
    have hab_lt_rd : D.edgeR a b hab (D.θ d) < D.r d := lt_of_le_of_ne h1 hne_ab
    by_cases h2 : D.r d < D.edgeR a c hac (D.θ d)
    · -- Case 2: edgeR a b (θ d) < r d < edgeR a c (θ d) -> IMPOSSIBLE (ab crosses cd TWICE!)
      exfalso
      have hcd_lt_ac := lt_of_ne_of_lt_left hda hcont_cd_da hcont_ac_da hne_cd_ac
        (by rw [D.edgeR_start c d hcd]; exact h2)
      have hcd_lt_bc := lt_of_ne_of_lt_left hdb hcont_cd_db hcont_bc_db hne_cd_bc
        (by rw [D.edgeR_start c d hcd]; linarith)
      -- Crossing 1 on [θ d, θ a + 2π]
      have hcd_end : D.edgeR c d hcd (D.θ a + 2 * Real.pi) < D.edgeR a b hab (D.θ a + 2 * Real.pi) := by
        rw [D.edgeR_end a b hab]
        have h := hcd_lt_ac (D.θ a + 2 * Real.pi) ⟨hda, le_rfl⟩
        rwa [D.edgeR_end a c hac] at h
      obtain ⟨t₁, ht₁, heq₁⟩ := exists_eq_of_sign_change hda hcont_ab_da hcont_cd_da
        (by rwa [D.edgeR_start c d hcd]) hcd_end
      -- Crossing 2 on [θ b, θ c]
      have hlt_b : D.edgeR c d hcd (D.θ b + 2 * Real.pi) < D.r b := by
        have h := hcd_lt_bc (D.θ b + 2 * Real.pi) ⟨hdb, le_rfl⟩
        rwa [D.edgeR_end b c hbc] at h
      have hcont1 : ContinuousOn (D.edgeR a b hab) (Set.Icc (D.θ b) (D.θ c)) :=
        (D.edgeR_cont a b hab).mono (Set.Icc_subset_Icc_right (by linarith [D.θ_pos a, D.θ_lt_two_pi c]))
      have hcont2 : ContinuousOn (fun α => D.edgeR c d hcd (α + 2 * Real.pi)) (Set.Icc (D.θ b) (D.θ c)) :=
        (D.edgeR_cont c d hcd).comp (continuous_id.add continuous_const).continuousOn
          (fun x hx => ⟨by linarith [hx.1, D.θ_pos b, D.θ_lt_two_pi d], by linarith [hx.2]⟩)
      obtain ⟨α₂, hα₂, heq₂⟩ := exists_eq_of_sign_change (le_of_lt hθbc) hcont2 hcont1
        (by rwa [D.edgeR_start a b hab]) (by rwa [D.edgeR_end c d hcd])
      -- Both give distinct angles in disjoint_at_most_one for ab and cd!
      have hsub := D.disjoint_at_most_one a b hab c d hcd
        (ne_of_lt hac) (ne_of_lt had) (ne_of_lt hbc) (ne_of_lt hbd)
      have hα₂_mem : α₂ ∈ {α : ℝ | α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (α ≤ D.θ a ∨ D.θ b ≤ α) ∧ (α ≤ D.θ c ∨ D.θ d ≤ α) ∧
          (if α ≤ D.θ a then D.edgeR a b hab (α + 2 * Real.pi) else D.edgeR a b hab α) =
          (if α ≤ D.θ c then D.edgeR c d hcd (α + 2 * Real.pi) else D.edgeR c d hcd α)} := by
        have hn1 : ¬ α₂ ≤ D.θ a := not_le.mpr (lt_trans hθab hα₂.1)
        exact ⟨⟨le_of_lt (lt_trans (D.θ_pos b) hα₂.1), lt_trans hα₂.2 (D.θ_lt_two_pi c)⟩,
          Or.inr (le_of_lt hα₂.1), Or.inl (le_of_lt hα₂.2), by simp [hn1, le_of_lt hα₂.2, heq₂.symm]⟩
      by_cases ht₁_lt : t₁ < 2 * Real.pi
      · have h1_mem : t₁ ∈ {α : ℝ | α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
            (α ≤ D.θ a ∨ D.θ b ≤ α) ∧ (α ≤ D.θ c ∨ D.θ d ≤ α) ∧
            (if α ≤ D.θ a then D.edgeR a b hab (α + 2 * Real.pi) else D.edgeR a b hab α) =
            (if α ≤ D.θ c then D.edgeR c d hcd (α + 2 * Real.pi) else D.edgeR c d hcd α)} := by
          have hn1 : ¬ t₁ ≤ D.θ a := not_le.mpr (lt_trans (lt_trans hθab (lt_trans hθbc hθcd)) ht₁.1)
          have hn2 : ¬ t₁ ≤ D.θ c := not_le.mpr (lt_trans hθcd ht₁.1)
          exact ⟨⟨le_of_lt (lt_trans (D.θ_pos d) ht₁.1), ht₁_lt⟩,
            Or.inr (le_of_lt (lt_trans (lt_trans hθbc hθcd) ht₁.1)), Or.inr (le_of_lt ht₁.1),
            by simp [hn1, hn2, heq₁]⟩
        have := hsub h1_mem hα₂_mem
        linarith [ht₁.1, hα₂.2]
      · push Not at ht₁_lt
        set α₁ := t₁ - 2 * Real.pi
        have h1_mem : α₁ ∈ {α : ℝ | α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
            (α ≤ D.θ a ∨ D.θ b ≤ α) ∧ (α ≤ D.θ c ∨ D.θ d ≤ α) ∧
            (if α ≤ D.θ a then D.edgeR a b hab (α + 2 * Real.pi) else D.edgeR a b hab α) =
            (if α ≤ D.θ c then D.edgeR c d hcd (α + 2 * Real.pi) else D.edgeR c d hcd α)} := by
          have ha1 : α₁ ≤ D.θ a := by linarith [ht₁.2]
          have ha2 : α₁ ≤ D.θ c := by linarith [ht₁.2]
          have hadd : α₁ + 2 * Real.pi = t₁ := by ring
          exact ⟨⟨by linarith, by linarith [D.θ_lt_two_pi a]⟩, Or.inl ha1, Or.inl ha2,
            by simp [ha1, ha2, hadd, heq₁]⟩
        have := hsub h1_mem hα₂_mem
        linarith [ht₁.2, hα₂.1]
    · push Not at h2
      have hac_lt_rd : D.edgeR a c hac (D.θ d) < D.r d := lt_of_le_of_ne h2 hne_ac
      have hab_lt_bd := lt_of_ne_of_lt_left hda hcont_ab_da hcont_bd_da
        (fun t ht => (hne_bd_ab t ht).symm) (by rwa [D.edgeR_start b d hbd])
      have hac_lt_cd := lt_of_ne_of_lt_left hda hcont_ac_da hcont_cd_da
        (fun t ht => (hne_cd_ac t ht).symm) (by rwa [D.edgeR_start c d hcd])
      have hs_abd : D.triOrient a b d hab hbd = true := by
        rw [D.triOrient_eq_true_iff]
        have h := hab_lt_bd (D.θ a + 2 * Real.pi) ⟨hda, le_rfl⟩
        rwa [D.edgeR_end a b hab] at h
      have hs_acd : D.triOrient a c d hac hcd = true := by
        rw [D.triOrient_eq_true_iff]
        have h := hac_lt_cd (D.θ a + 2 * Real.pi) ⟨hda, le_rfl⟩
        rwa [D.edgeR_end a c hac] at h
      have hra_bd : D.r a < D.edgeR b d hbd (D.θ a + 2 * Real.pi) :=
        (D.triOrient_eq_true_iff hab hbd).mp hs_abd
      have hno_ac_bd : ¬ D.crossSystem.crosses s(a, c) s(b, d) := by
        apply no_ac_bd_of
        apply no_crossing_same_side hda hcont_ac_da hcont_bd_da
          (by rwa [D.edgeR_start b d hbd]) (by rw [D.edgeR_end a c hac]; exact hra_bd)
          (by simpa [max_eq_right (le_of_lt hθcd), min_eq_left (le_of_lt hθab)] using
            D.subsingleton_same_lift hac hbd (ne_of_lt hab) (ne_of_lt had) (ne_of_lt hbc).symm (ne_of_lt hcd))
          (by simpa [max_eq_right (le_of_lt hθcd), min_eq_left (le_of_lt hθab)] using
            (D.proper_crossing a c hac b d hbd (ne_of_lt hab) (ne_of_lt had) (ne_of_lt hbc).symm (ne_of_lt hcd)).1)
      by_cases h3 : D.r d < D.edgeR b c hbc (D.θ d)
      · -- Case 3: edgeR a c (θ d) < r d < edgeR b c (θ d) -> (T, T, T, F)
        have hcd_lt_bc := lt_of_ne_of_lt_left hdb hcont_cd_db hcont_bc_db hne_cd_bc
          (by rwa [D.edgeR_start c d hcd])
        have hs_bcd : D.triOrient b c d hbc hcd = false := by
          rw [D.triOrient_eq_false_iff]
          have h := hcd_lt_bc (D.θ b + 2 * Real.pi) ⟨hdb, le_rfl⟩
          rwa [D.edgeR_end b c hbc] at h
        refine ⟨by simp [hs_abd, hs_acd, hs_bcd, quadValid], ?_, ?_, hno_ac_bd⟩
        · simp only [hs_bcd, Bool.false_eq_true, iff_false]
          apply no_ad_bc_of
          apply no_crossing_same_side hda hcont_ad_da hcont_bc_da
            (by rwa [D.edgeR_start a d had]) (by rw [D.edgeR_end a d had]; exact hra_bc)
            (by simpa [max_eq_left (le_of_lt hθcd), min_eq_left (le_of_lt hθab)] using
              D.subsingleton_same_lift had hbc (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbd).symm (ne_of_lt hcd).symm)
            (by simpa [max_eq_left (le_of_lt hθcd), min_eq_left (le_of_lt hθab)] using
              (D.proper_crossing a d had b c hbc (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbd).symm (ne_of_lt hcd).symm).1)
        · simp only [hs_bcd, iff_true]; exact ab_cd_of_bcd_false hs_bcd
      · -- Case 4: edgeR b c (θ d) < r d -> (T, T, T, T)
        push Not at h3
        have hbc_lt_rd : D.edgeR b c hbc (D.θ d) < D.r d := lt_of_le_of_ne h3 hne_bc
        have hbc_lt_cd := lt_of_ne_of_lt_left hdb hcont_bc_db hcont_cd_db
          (fun t ht => (hne_cd_bc t ht).symm) (by rwa [D.edgeR_start c d hcd])
        have hs_bcd : D.triOrient b c d hbc hcd = true := by
          rw [D.triOrient_eq_true_iff]
          have h := hbc_lt_cd (D.θ b + 2 * Real.pi) ⟨hdb, le_rfl⟩
          rwa [D.edgeR_end b c hbc] at h
        refine ⟨by simp [hs_abd, hs_acd, hs_bcd, quadValid], ?_, ?_, hno_ac_bd⟩
        · simp only [hs_bcd, iff_true]
          obtain ⟨t, ht, heq⟩ := exists_eq_of_sign_change hda hcont_bc_da hcont_ad_da
            (by rwa [D.edgeR_start a d had]) (by rw [D.edgeR_end a d had]; exact hra_bc)
          exact D.edgesCross_of_same_lift had hbc (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbd).symm
            (ne_of_lt hcd).symm ⟨le_of_lt ht.1, le_of_lt ht.2⟩
            ⟨le_of_lt (lt_trans hθcd ht.1), by linarith [ht.2]⟩ heq.symm
        · simp only [hs_bcd, Bool.true_eq_false, iff_false]
          intro hcr
          obtain ⟨α, hα, ha1, ha2, heq⟩ :=
            D.edgesCross_unpack hab hcd (ne_of_lt hac) (ne_of_lt had) (ne_of_lt hbc) (ne_of_lt hbd) hcr
          have hno1 : ∀ t ∈ Set.Icc (D.θ d) (D.θ a + 2 * Real.pi), D.edgeR a b hab t ≠ D.edgeR c d hcd t := by
            apply no_crossing_same_side hda hcont_ab_da hcont_cd_da
              (by rwa [D.edgeR_start c d hcd])
              (by rw [D.edgeR_end a b hab]; exact (D.triOrient_eq_true_iff hac hcd).mp hs_acd)
              (by simpa [max_eq_right (le_of_lt (lt_trans hθbc hθcd)), min_eq_left (le_of_lt (D.θ_strictMono hac))] using
                D.subsingleton_same_lift hab hcd (ne_of_lt hac) (ne_of_lt had) (ne_of_lt hbc) (ne_of_lt hbd))
              (by simpa [max_eq_right (le_of_lt (lt_trans hθbc hθcd)), min_eq_left (le_of_lt (D.θ_strictMono hac))] using
                (D.proper_crossing a b hab c d hcd (ne_of_lt hac) (ne_of_lt had) (ne_of_lt hbc) (ne_of_lt hbd)).1)
          have hno2 : ∀ t ∈ Set.Icc (D.θ b) (D.θ c), D.edgeR a b hab t ≠ D.edgeR c d hcd (t + 2 * Real.pi) := by
            have hcont1 : ContinuousOn (D.edgeR a b hab) (Set.Icc (D.θ b) (D.θ c)) :=
              (D.edgeR_cont a b hab).mono (Set.Icc_subset_Icc_right (by linarith [D.θ_pos a, D.θ_lt_two_pi c]))
            have hcont2 : ContinuousOn (fun x => D.edgeR c d hcd (x + 2 * Real.pi)) (Set.Icc (D.θ b) (D.θ c)) :=
              (D.edgeR_cont c d hcd).comp (continuous_id.add continuous_const).continuousOn
                (fun x hx => ⟨by linarith [hx.1, D.θ_pos b, D.θ_lt_two_pi d], by linarith [hx.2]⟩)
            apply no_crossing_same_side (le_of_lt hθbc) hcont1 hcont2
              (by rw [D.edgeR_start a b hab]; exact (D.triOrient_eq_true_iff hbc hcd).mp hs_bcd)
              (by rw [D.edgeR_end c d hcd]; exact hrc)
              (D.subsingleton_shift_lift hab hcd hbc)
              ((D.proper_crossing a b hab c d hcd (ne_of_lt hac) (ne_of_lt had) (ne_of_lt hbc) (ne_of_lt hbd)).2 hbc)
          by_cases hlea : α ≤ D.θ a
          · have hlec : α ≤ D.θ c := le_trans hlea (le_of_lt (lt_trans hθab hθbc))
            simp only [PolarGTDrawing.radAt, hlea, hlec, ↓reduceIte] at heq
            exact hno1 (α + 2 * Real.pi) ⟨by linarith [hα.1, D.θ_lt_two_pi d], by linarith⟩ heq
          · have hba : D.θ b ≤ α := ha1.resolve_left hlea
            by_cases hlec : α ≤ D.θ c
            · simp only [PolarGTDrawing.radAt, hlea, hlec, ↓reduceIte] at heq
              exact hno2 α ⟨hba, hlec⟩ heq
            · have hda' : D.θ d ≤ α := ha2.resolve_left hlec
              simp only [PolarGTDrawing.radAt, hlea, hlec, ↓reduceIte] at heq
              exact hno1 α ⟨hda', by linarith [hα.2, D.θ_pos a]⟩ heq

/-- Complete 4-vertex classification for arbitrary `triOrient D a b c` (combining `true` and `D.invert`). -/
lemma PolarGTDrawing.four_vertex_class {n : ℕ} (D : PolarGTDrawing n)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    quadValid (D.triOrient a b c hab hbc) (D.triOrient a b d hab (lt_trans hbc hcd))
      (D.triOrient a c d (lt_trans hab hbc) hcd) (D.triOrient b c d hbc hcd) = true ∧
    (D.crossSystem.crosses s(a, d) s(b, c) ↔
      D.triOrient a b c hab hbc = D.triOrient b c d hbc hcd) ∧
    (D.crossSystem.crosses s(a, b) s(c, d) ↔
      D.triOrient a b c hab hbc ≠ D.triOrient b c d hbc hcd) ∧
    ¬ D.crossSystem.crosses s(a, c) s(b, d) := by
  cases hs : D.triOrient a b c hab hbc
  · have hinv : D.invert.triOrient a b c hab hbc = true := by rw [D.triOrient_invert, hs]; rfl
    obtain ⟨hq, h1, h2, h3⟩ := D.invert.four_vertex_class_true hab hbc hcd hinv
    rw [D.triOrient_invert, D.triOrient_invert, D.triOrient_invert] at hq
    rw [D.triOrient_invert] at h1 h2
    have hq_neg : ∀ b2 b3 b4 : Bool, quadValid true (!b2) (!b3) (!b4) = quadValid false b2 b3 b4 := by
      decide
    rw [hq_neg] at hq
    have hsame := D.invert_sameCrossings
    refine ⟨hq, ?_, ?_, fun hc => h3 ((hsame _ _).mpr hc)⟩
    · rw [← hsame, h1]; cases D.triOrient b c d hbc hcd <;> decide
    · rw [← hsame, h2]; cases D.triOrient b c d hbc hcd <;> decide
  · obtain ⟨hq, h1, h2, h3⟩ := D.four_vertex_class_true hab hbc hcd hs
    refine ⟨hq, ?_, ?_, h3⟩
    · rw [h1]; cases D.triOrient b c d hbc hcd <;> decide
    · rw [h2]; cases D.triOrient b c d hbc hcd <;> decide

/-- Forbidden 5-tuple lemma: `(-, +, _, _, _, _, _, _, +, -)` forces `v₀v₁` and `v₃v₄` to cross
    twice (on `(θ v₁, θ v₂)` and `(θ v₂, θ v₃)`). -/
lemma PolarGTDrawing.no_forbidden_five_false {n : ℕ} (D : PolarGTDrawing n)
    {v0 v1 v2 v3 v4 : Fin n} (h01 : v0 < v1) (h12 : v1 < v2) (h23 : v2 < v3) (h34 : v3 < v4)
    (hs012 : D.triOrient v0 v1 v2 h01 h12 = false)
    (hs013 : D.triOrient v0 v1 v3 h01 (lt_trans h12 h23) = true)
    (hs134 : D.triOrient v1 v3 v4 (lt_trans h12 h23) h34 = true)
    (hs234 : D.triOrient v2 v3 v4 h23 h34 = false) :
    False := by
  have hθ01 := D.θ_strictMono h01
  have hθ12 := D.θ_strictMono h12
  have hθ23 := D.θ_strictMono h23
  have hθ34 := D.θ_strictMono h34
  have h1 := (D.triangle_order_false h01 h12 hs012).2.2.2 -- r v2 < edgeR v0 v1 (θ v2)
  have h2 := (D.triangle_order_true h01 (lt_trans h12 h23) hs013).2.2.2 -- edgeR v0 v1 (θ v3) < r v3
  have h3 := (D.triOrient_eq_true_iff (lt_trans h12 h23) h34).mp hs134 -- r v1 < edgeR v3 v4 (θ v1 + 2π)
  have h4 := (D.triOrient_eq_false_iff h23 h34).mp hs234 -- edgeR v3 v4 (θ v2 + 2π) < r v2
  have hcont_01_12 : ContinuousOn (D.edgeR v0 v1 h01) (Set.Icc (D.θ v1) (D.θ v2)) :=
    (D.edgeR_cont v0 v1 h01).mono (Set.Icc_subset_Icc_right (by linarith [D.θ_pos v0, D.θ_lt_two_pi v2]))
  have hcont_34_12 : ContinuousOn (fun α => D.edgeR v3 v4 h34 (α + 2 * Real.pi)) (Set.Icc (D.θ v1) (D.θ v2)) :=
    (D.edgeR_cont v3 v4 h34).comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => ⟨by linarith [hx.1, D.θ_pos v1, D.θ_lt_two_pi v4], by linarith [hx.2]⟩)
  have hcont_01_23 : ContinuousOn (D.edgeR v0 v1 h01) (Set.Icc (D.θ v2) (D.θ v3)) :=
    (D.edgeR_cont v0 v1 h01).mono (Set.Icc_subset_Icc (le_of_lt hθ12) (by linarith [D.θ_pos v0, D.θ_lt_two_pi v3]))
  have hcont_34_23 : ContinuousOn (fun α => D.edgeR v3 v4 h34 (α + 2 * Real.pi)) (Set.Icc (D.θ v2) (D.θ v3)) :=
    (D.edgeR_cont v3 v4 h34).comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => ⟨by linarith [hx.1, D.θ_pos v2, D.θ_lt_two_pi v4], by linarith [hx.2]⟩)
  obtain ⟨α₁, hα₁, heq₁⟩ := exists_eq_of_sign_change (le_of_lt hθ12) hcont_01_12 hcont_34_12
    (by rwa [D.edgeR_start v0 v1 h01]) (lt_trans h4 h1)
  obtain ⟨α₂, hα₂, heq₂⟩ := exists_eq_of_sign_change (le_of_lt hθ23) hcont_34_23 hcont_01_23
    (lt_trans h4 h1) (by rwa [D.edgeR_end v3 v4 h34])
  have hsub := D.subsingleton_shift_lift h01 h34 (lt_trans h12 h23)
  have hmem₁ : α₁ ∈ {t ∈ Set.Icc (D.θ v1) (D.θ v3) |
      D.edgeR v0 v1 h01 t = D.edgeR v3 v4 h34 (t + 2 * Real.pi)} :=
    ⟨⟨le_of_lt hα₁.1, le_of_lt (lt_trans hα₁.2 hθ23)⟩, heq₁⟩
  have hmem₂ : α₂ ∈ {t ∈ Set.Icc (D.θ v1) (D.θ v3) |
      D.edgeR v0 v1 h01 t = D.edgeR v3 v4 h34 (t + 2 * Real.pi)} :=
    ⟨⟨le_of_lt (lt_trans hθ12 hα₂.1), le_of_lt hα₂.2⟩, heq₂.symm⟩
  have hαeq := hsub hmem₁ hmem₂
  linarith [hα₁.2, hα₂.1]

/-- Dual forbidden 5-tuple lemma via `D.invert`. -/
lemma PolarGTDrawing.no_forbidden_five_true {n : ℕ} (D : PolarGTDrawing n)
    {v0 v1 v2 v3 v4 : Fin n} (h01 : v0 < v1) (h12 : v1 < v2) (h23 : v2 < v3) (h34 : v3 < v4)
    (hs012 : D.triOrient v0 v1 v2 h01 h12 = true)
    (hs013 : D.triOrient v0 v1 v3 h01 (lt_trans h12 h23) = false)
    (hs134 : D.triOrient v1 v3 v4 (lt_trans h12 h23) h34 = false)
    (hs234 : D.triOrient v2 v3 v4 h23 h34 = true) :
    False :=
  D.invert.no_forbidden_five_false h01 h12 h23 h34
    (by rw [D.triOrient_invert, hs012]; rfl)
    (by rw [D.triOrient_invert, hs013]; rfl)
    (by rw [D.triOrient_invert, hs134]; rfl)
    (by rw [D.triOrient_invert, hs234]; rfl)

/-! ## 5. Five-Vertex Finite Decider for `LocallyTwisted5` -/

private def bitOf (m : Fin 1024) (k : ℕ) : Bool := (m.1 / (2 ^ k)) % 2 == 1

private def maskQuadValid5 (m : Fin 1024) : Bool :=
  let b := bitOf m
  quadValid (b 0) (b 1) (b 3) (b 6) &&
  quadValid (b 0) (b 2) (b 4) (b 7) &&
  quadValid (b 1) (b 2) (b 5) (b 8) &&
  quadValid (b 3) (b 4) (b 5) (b 9) &&
  quadValid (b 6) (b 7) (b 8) (b 9)

private def maskNotForbidden (m : Fin 1024) : Bool :=
  let b := bitOf m
  !(b 0 == false && b 1 == true && b 8 == true && b 9 == false) &&
  !(b 0 == true && b 1 == false && b 8 == false && b 9 == true)

private def maskCrossPair (m : Fin 1024) (a b c d : Fin 5) : Sym2 (Sym2 (Fin 5)) :=
  let b0 := bitOf m
  let (s1, s4) :=
    match (a.1, b.1, c.1, d.1) with
    | (0, 1, 2, 3) => (b0 0, b0 6)
    | (0, 1, 2, 4) => (b0 0, b0 7)
    | (0, 1, 3, 4) => (b0 1, b0 8)
    | (0, 2, 3, 4) => (b0 3, b0 9)
    | _ => (b0 6, b0 9)
  if s1 == s4 then s(s(a, d), s(b, c)) else s(s(a, b), s(c, d))

private def perms4 {α : Type*} : List α → List (List α)
  | [a, b, c, d] =>
    [ [a, b, c, d], [a, b, d, c], [a, c, b, d], [a, c, d, b], [a, d, b, c], [a, d, c, b],
      [b, a, c, d], [b, a, d, c], [b, c, a, d], [b, c, d, a], [b, d, a, c], [b, d, c, a],
      [c, a, b, d], [c, a, d, b], [c, b, a, d], [c, b, d, a], [c, d, a, b], [c, d, b, a],
      [d, a, b, c], [d, a, c, b], [d, b, a, c], [d, b, c, a], [d, c, a, b], [d, c, b, a] ]
  | _ => []

private def perms5 {α : Type*} : List α → List (List α)
  | [a, b, c, d, e] =>
    (perms4 [b, c, d, e]).map (a :: ·) ++
    (perms4 [a, c, d, e]).map (b :: ·) ++
    (perms4 [a, b, d, e]).map (c :: ·) ++
    (perms4 [a, b, c, e]).map (d :: ·) ++
    (perms4 [a, b, c, d]).map (e :: ·)
  | _ => []

private def twistedPairs5 : List (Fin 5) → List (Sym2 (Sym2 (Fin 5)))
  | [v0, v1, v2, v3, v4] =>
    [ s(s(v0, v3), s(v1, v2)), s(s(v0, v4), s(v1, v2)), s(s(v0, v4), s(v1, v3)),
      s(s(v0, v4), s(v2, v3)), s(s(v1, v4), s(v2, v3)) ]
  | _ => []

private def maskPairs5 (m : Fin 1024) : List (Sym2 (Sym2 (Fin 5))) :=
  [ maskCrossPair m 0 1 2 3, maskCrossPair m 0 1 2 4, maskCrossPair m 0 1 3 4,
    maskCrossPair m 0 2 3 4, maskCrossPair m 1 2 3 4 ]

private def maskHasT5Perm (m : Fin 1024) : Bool :=
  (perms5 [0, 1, 2, 3, 4]).any fun p =>
    let tp := twistedPairs5 p
    let mp := maskPairs5 m
    tp.all (fun pr => pr ∈ mp)

private lemma all_valid_masks_have_T5_grid :
    ∀ a b : Fin 32,
      let m : Fin 1024 := ⟨a.1 * 32 + b.1, by omega⟩
      maskQuadValid5 m = true → maskNotForbidden m = true → maskHasT5Perm m = true := by
  decide

private lemma all_valid_masks_have_T5 :
    ∀ m : Fin 1024, maskQuadValid5 m = true → maskNotForbidden m = true →
      maskHasT5Perm m = true := by
  intro m h1 h2
  have ha : m.1 / 32 < 32 := by omega
  have hb : m.1 % 32 < 32 := Nat.mod_lt _ (by decide)
  have hm : (⟨(m.1 / 32) * 32 + m.1 % 32, by omega⟩ : Fin 1024) = m :=
    Fin.ext (by dsimp only; omega)
  have h := all_valid_masks_have_T5_grid ⟨m.1 / 32, ha⟩ ⟨m.1 % 32, hb⟩
  simpa [hm] using h (by rwa [hm]) (by rwa [hm])

private lemma perms5_nodup_len :
    ∀ p ∈ perms5 ([0, 1, 2, 3, 4] : List (Fin 5)), p.length = 5 ∧ p.Nodup := by
  decide

private def bools10ToMask (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Fin 1024 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
   (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
   (if b9 then 512 else 0), by
     cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
     cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> cases b9 <;> decide⟩

private lemma bitOf_bools10 :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
      let m := bools10ToMask b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
      bitOf m 0 = b0 ∧ bitOf m 1 = b1 ∧ bitOf m 2 = b2 ∧ bitOf m 3 = b3 ∧ bitOf m 4 = b4 ∧
      bitOf m 5 = b5 ∧ bitOf m 6 = b6 ∧ bitOf m 7 = b7 ∧ bitOf m 8 = b8 ∧ bitOf m 9 = b9 := by
  decide

/-- Every `PolarGTDrawing n` satisfies `LocallyTwisted5 D.crossSystem`. -/
theorem PolarGTDrawing.locallyTwisted5 {n : ℕ} (D : PolarGTDrawing n) :
    LocallyTwisted5 D.crossSystem := by
  intro S hScard
  let emb : Fin 5 ↪o Fin n := S.orderEmbOfFin hScard
  let v : Fin 5 → Fin n := emb
  have hv_mono : StrictMono v := emb.strictMono
  have hv_mem : ∀ i : Fin 5, v i ∈ S := fun i => Finset.orderEmbOfFin_mem S hScard i
  let b0 := D.triOrient (v 0) (v 1) (v 2) (hv_mono (by decide)) (hv_mono (by decide))
  let b1 := D.triOrient (v 0) (v 1) (v 3) (hv_mono (by decide)) (hv_mono (by decide))
  let b2 := D.triOrient (v 0) (v 1) (v 4) (hv_mono (by decide)) (hv_mono (by decide))
  let b3 := D.triOrient (v 0) (v 2) (v 3) (hv_mono (by decide)) (hv_mono (by decide))
  let b4 := D.triOrient (v 0) (v 2) (v 4) (hv_mono (by decide)) (hv_mono (by decide))
  let b5 := D.triOrient (v 0) (v 3) (v 4) (hv_mono (by decide)) (hv_mono (by decide))
  let b6 := D.triOrient (v 1) (v 2) (v 3) (hv_mono (by decide)) (hv_mono (by decide))
  let b7 := D.triOrient (v 1) (v 2) (v 4) (hv_mono (by decide)) (hv_mono (by decide))
  let b8 := D.triOrient (v 1) (v 3) (v 4) (hv_mono (by decide)) (hv_mono (by decide))
  let b9 := D.triOrient (v 2) (v 3) (v 4) (hv_mono (by decide)) (hv_mono (by decide))
  let m := bools10ToMask b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  have hbits := bitOf_bools10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  rcases hbits with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hq0123 := D.four_vertex_class (hv_mono (by decide : (0 : Fin 5) < 1)) (hv_mono (by decide : (1 : Fin 5) < 2)) (hv_mono (by decide : (2 : Fin 5) < 3))
  have hq0124 := D.four_vertex_class (hv_mono (by decide : (0 : Fin 5) < 1)) (hv_mono (by decide : (1 : Fin 5) < 2)) (hv_mono (by decide : (2 : Fin 5) < 4))
  have hq0134 := D.four_vertex_class (hv_mono (by decide : (0 : Fin 5) < 1)) (hv_mono (by decide : (1 : Fin 5) < 3)) (hv_mono (by decide : (3 : Fin 5) < 4))
  have hq0234 := D.four_vertex_class (hv_mono (by decide : (0 : Fin 5) < 2)) (hv_mono (by decide : (2 : Fin 5) < 3)) (hv_mono (by decide : (3 : Fin 5) < 4))
  have hq1234 := D.four_vertex_class (hv_mono (by decide : (1 : Fin 5) < 2)) (hv_mono (by decide : (2 : Fin 5) < 3)) (hv_mono (by decide : (3 : Fin 5) < 4))
  have hvalid : maskQuadValid5 m = true := by
    simp only [maskQuadValid5, m, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9,
      Bool.and_eq_true]
    exact ⟨⟨⟨⟨hq0123.1, hq0124.1⟩, hq0134.1⟩, hq0234.1⟩, hq1234.1⟩
  have hnf : maskNotForbidden m = true := by
    simp only [maskNotForbidden, m, hb0, hb1, hb8, hb9, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq]
    refine ⟨?_, ?_⟩
    · intro h
      simp only [beq_iff_eq] at h
      exact D.no_forbidden_five_false (hv_mono (by decide : (0 : Fin 5) < 1))
        (hv_mono (by decide : (1 : Fin 5) < 2)) (hv_mono (by decide : (2 : Fin 5) < 3))
        (hv_mono (by decide : (3 : Fin 5) < 4)) h.1.1.1 h.1.1.2 h.1.2 h.2
    · intro h
      simp only [beq_iff_eq] at h
      exact D.no_forbidden_five_true (hv_mono (by decide : (0 : Fin 5) < 1))
        (hv_mono (by decide : (1 : Fin 5) < 2)) (hv_mono (by decide : (2 : Fin 5) < 3))
        (hv_mono (by decide : (3 : Fin 5) < 4)) h.1.1.1 h.1.1.2 h.1.2 h.2
  have ht5 := all_valid_masks_have_T5 m hvalid hnf
  simp only [maskHasT5Perm, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at ht5
  rcases ht5 with ⟨p, hp_mem, hp_sub⟩
  obtain ⟨hp_len, hp_nd⟩ := perms5_nodup_len p hp_mem
  rcases p with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;> simp at hp_len
  let pFn : Fin 5 → Fin 5 := fun i =>
    match i with
    | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => p3 | ⟨4, _⟩ => p4
  have hpFn_inj : Function.Injective pFn := by
    intro i j hij
    have hi : pFn i = [p0, p1, p2, p3, p4][i.1]'(by simp) := by fin_cases i <;> rfl
    have hj : pFn j = [p0, p1, p2, p3, p4][j.1]'(by simp) := by fin_cases j <;> rfl
    rw [hi, hj] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp_nd).mp hij)
  let f : Fin 5 ↪ Fin n := ⟨fun i => v (pFn i), hv_mono.injective.comp hpFn_inj⟩
  -- Every pair in maskPairs5 m corresponds to a true crossing in D on v!
  have hmp_cross : ∀ e₁ e₂ : Sym2 (Fin 5), s(e₁, e₂) ∈ maskPairs5 m →
      D.crossSystem.crosses (e₁.map v) (e₂.map v) := by
    have hfrom_quad : ∀ {i j k l : Fin 5} (hij : i < j) (hjk : j < k) (hkl : k < l),
        (D.crossSystem.crosses s(v i, v l) s(v j, v k) ↔
          D.triOrient (v i) (v j) (v k) (hv_mono hij) (hv_mono hjk) =
          D.triOrient (v j) (v k) (v l) (hv_mono hjk) (hv_mono hkl)) →
        (D.crossSystem.crosses s(v i, v j) s(v k, v l) ↔
          D.triOrient (v i) (v j) (v k) (hv_mono hij) (hv_mono hjk) ≠
          D.triOrient (v j) (v k) (v l) (hv_mono hjk) (hv_mono hkl)) →
        ∀ e₁ e₂ : Sym2 (Fin 5),
        s(e₁, e₂) = (if D.triOrient (v i) (v j) (v k) (hv_mono hij) (hv_mono hjk) ==
            D.triOrient (v j) (v k) (v l) (hv_mono hjk) (hv_mono hkl)
          then s(s(i, l), s(j, k)) else s(s(i, j), s(k, l))) →
        D.crossSystem.crosses (e₁.map v) (e₂.map v) := by
      intro i j k l _ _ _ h1 h2 e₁ e₂ heq
      split_ifs at heq with hbeq
      · have hcr := h1.mpr (beq_iff_eq.mp hbeq)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcr
        · exact D.crossSystem.symm hcr
      · have hcr := h2.mpr (by simpa [beq_iff_eq] using hbeq)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcr
        · exact D.crossSystem.symm hcr
    intro e₁ e₂ hmem
    simp only [maskPairs5, maskCrossPair, m, hb0, hb1, hb3, hb6, hb7, hb8, hb9,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h
    · exact hfrom_quad (by decide) (by decide) (by decide) hq0123.2.1 hq0123.2.2.1 e₁ e₂ h
    · exact hfrom_quad (by decide) (by decide) (by decide) hq0124.2.1 hq0124.2.2.1 e₁ e₂ h
    · exact hfrom_quad (by decide) (by decide) (by decide) hq0134.2.1 hq0134.2.2.1 e₁ e₂ h
    · exact hfrom_quad (by decide) (by decide) (by decide) hq0234.2.1 hq0234.2.2.1 e₁ e₂ h
    · exact hfrom_quad (by decide) (by decide) (by decide) hq1234.2.1 hq1234.2.2.1 e₁ e₂ h
  -- On any 4 distinct vertices of v, at most one of the 3 matchings crosses (from four_vertex_class)
  have huniq4 : ∀ (x y z w : Fin 5),
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      D.crossSystem.crosses s(v x, v w) s(v y, v z) →
      ¬ D.crossSystem.crosses s(v x, v y) s(v z, v w) ∧
      ¬ D.crossSystem.crosses s(v x, v z) s(v y, v w) := by
    intro x y z w hxy hxz hxw hyz hyw hzw hcr
    -- Find the unique omitted index o ∈ Fin 5 and the sorted 4-tuple a < b < c < d
    have hex4 : ∃ a b c d : Fin 5, a < b ∧ b < c ∧ c < d ∧
        ({x, y, z, w} : Finset (Fin 5)) = {a, b, c, d} := by
      have hcard4 : ({x, y, z, w} : Finset (Fin 5)).card = 4 := by
        simp [hxy, hxz, hxw, hyz, hyw, hzw]
      have hcomp : (Finset.univ \ ({x, y, z, w} : Finset (Fin 5))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard4]
      obtain ⟨o, ho⟩ := Finset.card_eq_one.mp hcomp
      have hmem_iff : ∀ u : Fin 5, u ∈ ({x, y, z, w} : Finset (Fin 5)) ↔ u ≠ o := by
        intro u
        have hu : u ∈ Finset.univ \ ({x, y, z, w} : Finset (Fin 5)) ↔ u = o := by
          rw [ho, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
        exact ⟨fun hm he => hu.mpr he hm, fun hne => by_contra fun hn => hne (hu.mp hn)⟩
      fin_cases o
      · exact ⟨1, 2, 3, 4, by decide, by decide, by decide, by ext u; rw [hmem_iff]; fin_cases u <;> decide⟩
      · exact ⟨0, 2, 3, 4, by decide, by decide, by decide, by ext u; rw [hmem_iff]; fin_cases u <;> decide⟩
      · exact ⟨0, 1, 3, 4, by decide, by decide, by decide, by ext u; rw [hmem_iff]; fin_cases u <;> decide⟩
      · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, by ext u; rw [hmem_iff]; fin_cases u <;> decide⟩
      · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by ext u; rw [hmem_iff]; fin_cases u <;> decide⟩
    rcases hex4 with ⟨a, b, c, d, hab, hbc, hcd, hset⟩
    have h4 := D.four_vertex_class (hv_mono hab) (hv_mono hbc) (hv_mono hcd)
    -- Every one of the 3 matchings on {x,y,z,w} equals one of the 3 matchings on {a,b,c,d},
    -- and they are pairwise distinct; since h4 says at most one crosses on {a,b,c,d}, done!
    have hperm_match : ∀ (u₁ u₂ u₃ u₄ : Fin 5),
        ({u₁, u₂, u₃, u₄} : Finset (Fin 5)) = {a, b, c, d} →
        u₁ ≠ u₂ → u₁ ≠ u₃ → u₁ ≠ u₄ → u₂ ≠ u₃ → u₂ ≠ u₄ → u₃ ≠ u₄ →
        s(s(u₁, u₄), s(u₂, u₃)) ≠ s(s(u₁, u₂), s(u₃, u₄)) ∧
        s(s(u₁, u₄), s(u₂, u₃)) ≠ s(s(u₁, u₃), s(u₂, u₄)) ∧
        (s(s(u₁, u₄), s(u₂, u₃)) = s(s(a, d), s(b, c)) ∨
         s(s(u₁, u₄), s(u₂, u₃)) = s(s(a, b), s(c, d)) ∨
         s(s(u₁, u₄), s(u₂, u₃)) = s(s(a, c), s(b, d))) := by
      intro u₁ u₂ u₃ u₄ hs h12 h13 h14 h23 h24 h34
      refine ⟨?_, ?_, ?_⟩
      · intro h; rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
          rcases Sym2.eq_iff.mp hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩ <;>
          first | exact h24 hA2.symm | exact h12 hA1 | exact h13 hA1 | exact h14 hA1
      · intro h; rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
          rcases Sym2.eq_iff.mp hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩ <;>
          first | exact h34 hA2.symm | exact h13 hA1 | exact h12 hA1 | exact h14 hA1
      · have hmem : ∀ u, u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin 5)) → u = a ∨ u = b ∨ u = c ∨ u = d := by
          intro u hu; rw [hs] at hu; simpa using hu
        have hcheck : ∀ (i₁ i₂ i₃ i₄ x₁ x₂ x₃ x₄ : Fin 5),
            (x₁ = i₁ ∨ x₁ = i₂ ∨ x₁ = i₃ ∨ x₁ = i₄) →
            (x₂ = i₁ ∨ x₂ = i₂ ∨ x₂ = i₃ ∨ x₂ = i₄) →
            (x₃ = i₁ ∨ x₃ = i₂ ∨ x₃ = i₃ ∨ x₃ = i₄) →
            (x₄ = i₁ ∨ x₄ = i₂ ∨ x₄ = i₃ ∨ x₄ = i₄) →
            x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
            s(s(x₁, x₄), s(x₂, x₃)) = s(s(i₁, i₄), s(i₂, i₃)) ∨
            s(s(x₁, x₄), s(x₂, x₃)) = s(s(i₁, i₂), s(i₃, i₄)) ∨
            s(s(x₁, x₄), s(x₂, x₃)) = s(s(i₁, i₃), s(i₂, i₄)) := by
          intro i₁ i₂ i₃ i₄ x₁ x₂ x₃ x₄ hx1 hx2 hx3 hx4 h1 h2 h3 h4 h5 h6
          have htwo : ∀ {p q r t : Fin 5}, p ≠ q → (p = r ∨ p = t) → (q = r ∨ q = t) → s(p, q) = s(r, t) := by
            intro p q r t hpq hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact absurd rfl hpq
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hpq
          have hi1 : x₁ = i₁ ∨ x₂ = i₁ ∨ x₃ = i₁ ∨ x₄ = i₁ := by
            by_contra hn; push Not at hn
            have hsub : ({x₁, x₂, x₃, x₄} : Finset (Fin 5)) ⊆ {i₂, i₃, i₄} := by
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
              rcases hq with rfl | rfl | rfl | rfl
              · exact hx1.resolve_left hn.1
              · exact hx2.resolve_left hn.2.1
              · exact hx3.resolve_left hn.2.2.1
              · exact hx4.resolve_left hn.2.2.2
            have hc4 : ({x₁, x₂, x₃, x₄} : Finset (Fin 5)).card = 4 := by simp [h1, h2, h3, h4, h5, h6]
            have hc3 : ({i₂, i₃, i₄} : Finset (Fin 5)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
            have := Finset.card_le_card hsub; omega
          have hcase_first : ∀ {y₁ y₂ y₃ : Fin 5},
              (y₁ = i₂ ∨ y₁ = i₃ ∨ y₁ = i₄) → (y₂ = i₂ ∨ y₂ = i₃ ∨ y₂ = i₄) → (y₃ = i₂ ∨ y₃ = i₃ ∨ y₃ = i₄) →
              y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
              s(s(i₁, y₁), s(y₂, y₃)) = s(s(i₁, i₄), s(i₂, i₃)) ∨
              s(s(i₁, y₁), s(y₂, y₃)) = s(s(i₁, i₂), s(i₃, i₄)) ∨
              s(s(i₁, y₁), s(y₂, y₃)) = s(s(i₁, i₃), s(i₂, i₄)) := by
            intro y₁ y₂ y₃ hy1 hy2 hy3 h12' h13' h23'
            rcases hy1 with rfl | rfl | rfl
            · right; left; rw [htwo h23' (hy2.resolve_left h12'.symm) (hy3.resolve_left h13'.symm)]
            · right; right
              have hy2' : y₂ = i₂ ∨ y₂ = i₄ := by rcases hy2 with h | h | h; exact Or.inl h; exact absurd h.symm h12'; exact Or.inr h
              have hy3' : y₃ = i₂ ∨ y₃ = i₄ := by rcases hy3 with h | h | h; exact Or.inl h; exact absurd h.symm h13'; exact Or.inr h
              rw [htwo h23' hy2' hy3']
            · left
              have hy2' : y₂ = i₂ ∨ y₂ = i₃ := by rcases hy2 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h.symm h12'
              have hy3' : y₃ = i₂ ∨ y₃ = i₃ := by rcases hy3 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h.symm h13'
              rw [htwo h23' hy2' hy3']
          rcases hi1 with rfl | rfl | rfl | rfl
          · exact hcase_first (hx4.resolve_left h3.symm) (hx2.resolve_left h1.symm) (hx3.resolve_left h2.symm) h5.symm h6.symm h4
          · rw [Sym2.eq_swap (a := s(x₁, x₄)), Sym2.eq_swap (a := x₁)]
            exact hcase_first (hx3.resolve_left h4.symm) (hx4.resolve_left h5.symm) (hx1.resolve_left h1) h6 h2.symm h3.symm
          · rw [Sym2.eq_swap (a := s(x₁, x₄)), Sym2.eq_swap (a := x₂)]
            exact hcase_first (hx2.resolve_left h4) (hx1.resolve_left h2) (hx4.resolve_left h6.symm) h1.symm h5 h3
          · rw [Sym2.eq_swap (a := x₁)]
            exact hcase_first (hx1.resolve_left h3) (hx2.resolve_left h5) (hx3.resolve_left h6) h1 h2 h4
        exact hcheck a b c d u₁ u₂ u₃ u₄ (hmem u₁ (by simp)) (hmem u₂ (by simp))
          (hmem u₃ (by simp)) (hmem u₄ (by simp)) h12 h13 h14 h23 h24 h34
    have hm1 := hperm_match x y z w hset hxy hxz hxw hyz hyw hzw
    have hset2 : ({x, z, w, y} : Finset (Fin 5)) = {a, b, c, d} := by
      rw [← hset]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    have hm2 := hperm_match x z w y hset2 hxz hxw hxy hzw hyz.symm hyw.symm
    have hset3 : ({x, y, w, z} : Finset (Fin 5)) = {a, b, c, d} := by
      rw [← hset]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    have hm3 := hperm_match x y w z hset3 hxy hxw hxz hyw hyz hzw.symm
    have hcross_eq_unique : ∀ p q : Sym2 (Sym2 (Fin 5)),
        (p = s(s(a, d), s(b, c)) ∨ p = s(s(a, b), s(c, d)) ∨ p = s(s(a, c), s(b, d))) →
        (q = s(s(a, d), s(b, c)) ∨ q = s(s(a, b), s(c, d)) ∨ q = s(s(a, c), s(b, d))) →
        (∃ e₁ e₂, p = s(e₁, e₂) ∧ D.crossSystem.crosses (e₁.map v) (e₂.map v)) →
        (∃ e₁ e₂, q = s(e₁, e₂) ∧ D.crossSystem.crosses (e₁.map v) (e₂.map v)) →
        p = q := by
      rintro p q hp hq ⟨e1, e2, rfl, hc1⟩ ⟨f1, f2, rfl, hc2⟩
      have lift_not : ∀ {u₁ u₂ u₃ u₄ : Fin 5}, ¬ D.crossSystem.crosses s(v u₁, v u₂) s(v u₃, v u₄) →
          ∀ {g1 g2 : Sym2 (Fin 5)}, s(g1, g2) = s(s(u₁, u₂), s(u₃, u₄)) →
          ¬ D.crossSystem.crosses (g1.map v) (g2.map v) := by
        intro u₁ u₂ u₃ u₄ hnc g1 g2 heq hgc
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnc hgc
        · exact hnc (D.crossSystem.symm hgc)
      have hp' : s(e1, e2) = s(s(a, d), s(b, c)) ∨ s(e1, e2) = s(s(a, b), s(c, d)) :=
        hp.imp id (fun h => h.resolve_right (fun h3 => lift_not h4.2.2.2 h3 hc1))
      have hq' : s(f1, f2) = s(s(a, d), s(b, c)) ∨ s(f1, f2) = s(s(a, b), s(c, d)) :=
        hq.imp id (fun h => h.resolve_right (fun h3 => lift_not h4.2.2.2 h3 hc2))
      by_cases hsame : D.triOrient (v a) (v b) (v c) (hv_mono hab) (hv_mono hbc) =
          D.triOrient (v b) (v c) (v d) (hv_mono hbc) (hv_mono hcd)
      · have hno := mt h4.2.2.1.mp (not_not.mpr hsame)
        rw [hp'.resolve_right (fun h => lift_not hno h hc1),
            hq'.resolve_right (fun h => lift_not hno h hc2)]
      · have hno := mt h4.2.1.mp hsame
        rw [hp'.resolve_left (fun h => lift_not hno h hc1),
            hq'.resolve_left (fun h => lift_not hno h hc2)]
    refine ⟨fun hc2 => hm1.1 (hcross_eq_unique _ _ hm1.2.2
        (by simpa [Sym2.eq_swap (a := w) (b := z)] using hm2.2.2)
        ⟨s(x, w), s(y, z), rfl, hcr⟩ ⟨s(x, y), s(z, w), rfl, hc2⟩),
      fun hc3 => hm1.2.1 (hcross_eq_unique _ _ hm1.2.2
        (by simpa [Sym2.eq_swap (a := w) (b := y)] using hm3.2.2)
        ⟨s(x, w), s(y, z), rfl, hcr⟩ ⟨s(x, z), s(y, w), rfl, hc3⟩)⟩
  refine ⟨f, fun i => hv_mem (pFn i), ?_⟩
  intro a b c d hab hbc hcd
  have h5 : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
      (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) := by
    have ha := a.2; have hb := b.2; have hc := c.2; have hd := d.2
    have h1 : a.1 < b.1 := hab; have h2 : b.1 < c.1 := hbc; have h3 : c.1 < d.1 := hcd
    have hc' : (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧ d.1 = 3) ∨
        (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧ d.1 = 4) ∨
        (a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 3 ∧ d.1 = 4) ∨
        (a.1 = 0 ∧ b.1 = 2 ∧ c.1 = 3 ∧ d.1 = 4) ∨
        (a.1 = 1 ∧ b.1 = 2 ∧ c.1 = 3 ∧ d.1 = 4) := by omega
    rcases hc' with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
        ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · exact Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩
    · exact Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)))
  have hmem_mp : s(s(pFn a, pFn d), s(pFn b, pFn c)) ∈ maskPairs5 m := by
    apply hp_sub
    rcases h5 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [twistedPairs5, pFn]
  have hcr : D.crossSystem.crosses s(f a, f d) s(f b, f c) := hmp_cross _ _ hmem_mp
  have hne := huniq4 (pFn a) (pFn b) (pFn c) (pFn d)
    (fun h => ne_of_lt hab (hpFn_inj h))
    (fun h => ne_of_lt (lt_trans hab hbc) (hpFn_inj h))
    (fun h => ne_of_lt (lt_trans (lt_trans hab hbc) hcd) (hpFn_inj h))
    (fun h => ne_of_lt hbc (hpFn_inj h))
    (fun h => ne_of_lt (lt_trans hbc hcd) (hpFn_inj h))
    (fun h => ne_of_lt hcd (hpFn_inj h)) hcr
  exact ⟨hcr, hne.1, hne.2⟩

/-! ## 6. Eulerian Above-Parity and `TriangleSeparatesPoles` -/

/-- Half-open angular activity of edge `{i, j}` (`i < j`) at canonical angle `α ∈ [0, 2π)`:
    active on `[θ j, 2π) ∪ [0, θ i)` (includes `θ j`, excludes `θ i`). -/
def PolarGTDrawing.edgeActiveHO {n : ℕ} (D : PolarGTDrawing n)
    (i j : Fin n) (α : ℝ) : Prop :=
  α < D.θ i ∨ D.θ j ≤ α

/-- Count of edges in `E` half-open active at `wrapAngle p.1` passing strictly above `p.2`. -/
noncomputable def PolarGTDrawing.edgeSetAboveCount {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (p : ℝ × ℝ) : ℕ :=
  let α := wrapAngle p.1
  @Finset.card (Fin n × Fin n)
    (@Finset.filter (Fin n × Fin n)
      (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ E ∧ D.edgeActiveHO ij.1 ij.2 α ∧
        p.2 < D.radAt ij.1 ij.2 h α)
      (Classical.decPred _) Finset.univ)

/-- Boolean parity (`count % 2 == 1`) of `edgeSetAboveCount`. -/
noncomputable def PolarGTDrawing.edgeSetAboveParity {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (p : ℝ × ℝ) : Bool :=
  D.edgeSetAboveCount E p % 2 == 1

/-- Any locally constant `Bool`-valued function on `[0, 1]` is constant on `[0, 1]`. -/
lemma locally_const_Icc {f : ℝ → Bool}
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → f s = f t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ s ∈ Set.Icc (0 : ℝ) t, f s = f 0}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun s hs => by
    have : s = 0 := le_antisymm hs.2 hs.1; rw [this]⟩
  have hbdd : BddAbove S := ⟨1, fun _ hx => hx.1.2⟩
  let T := sSup S
  have hT0 : 0 ≤ T := le_csSup hbdd h0S
  have hT1 : T ≤ 1 := csSup_le ⟨0, h0S⟩ (fun _ hx => hx.1.2)
  obtain ⟨δ, hδ, hnear⟩ := hloc T ⟨hT0, hT1⟩
  have hTS : T ∈ S := by
    refine ⟨⟨hT0, hT1⟩, fun s hs => ?_⟩
    obtain ⟨t₁, ht₁S, ht₁_gt⟩ : ∃ t₁ ∈ S, T - δ < t₁ := by
      by_contra hno
      push Not at hno
      have hle : T ≤ T - δ := csSup_le ⟨0, h0S⟩ hno
      linarith
    have ht₁_le : t₁ ≤ T := le_csSup hbdd ht₁S
    have hft₁ : f t₁ = f 0 := ht₁S.2 t₁ ⟨ht₁S.1.1, le_rfl⟩
    have hftT : f t₁ = f T := hnear t₁ ht₁S.1 (abs_lt.mpr ⟨by linarith, by linarith⟩)
    by_cases hst₁ : s ≤ t₁
    · exact ht₁S.2 s ⟨hs.1, hst₁⟩
    · push Not at hst₁
      have hfsT : f s = f T :=
        hnear s ⟨hs.1, le_trans hs.2 hT1⟩ (abs_lt.mpr ⟨by linarith [hs.1, hs.2, ht₁_le, ht₁_gt], by linarith [hs.2]⟩)
      rw [hfsT, ← hftT, hft₁]
  have hTeq1 : T = 1 := by
    by_contra hne
    have hTlt : T < 1 := lt_of_le_of_ne hT1 hne
    let T' := min 1 (T + δ / 2)
    have hT'gt : T < T' := lt_min hTlt (by linarith)
    have hT'S : T' ∈ S := by
      refine ⟨⟨le_trans hT0 (le_of_lt hT'gt), min_le_left _ _⟩, fun s hs => ?_⟩
      by_cases hsT : s ≤ T
      · exact hTS.2 s ⟨hs.1, hsT⟩
      · push Not at hsT
        have hT'le : T' ≤ T + δ / 2 := min_le_right _ _
        have hfsT : f s = f T := hnear s ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
          (abs_lt.mpr ⟨by linarith [hs.1, hs.2, hT'le], by linarith [hs.2, hT'le]⟩)
        rw [hfsT, hTS.2 T ⟨hT0, le_rfl⟩]
    have hle := le_csSup hbdd hT'S
    linarith
  intro t ht
  exact hTS.2 t ⟨ht.1, hTeq1 ▸ ht.2⟩

/-- Helper: finite minimum of a positive function over a nonempty Finset. -/
private lemma exists_pos_le_all {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, δ ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hle⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine ⟨min δ (f a), lt_min hδ (hf a (Finset.mem_insert_self a s)), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hle x hxs)

/-- Local constancy of `edgeSetAboveParity` at a single point `p₀ ∉ OnEdgeSet D Γ` when every
    vertex has even degree in `Γ`. -/
lemma PolarGTDrawing.eulerian_aboveParity_locally_const_at {n : ℕ} (D : PolarGTDrawing n)
    (Γ : Finset (Sym2 (Fin n))) (hEuler : ∀ v : Fin n, Even (edgeDegree Γ v))
    (p₀ : ℝ × ℝ) (hnot : ¬ D.OnEdgeSet Γ p₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ × ℝ, |p.1 - p₀.1| < δ → |p.2 - p₀.2| < δ →
      D.edgeSetAboveParity Γ p = D.edgeSetAboveParity Γ p₀ := by
  classical
  let β₀ := wrapAngle p₀.1
  have hβ₀ := wrapAngle_mem_Ico p₀.1
  let k₀ : ℤ := ⌊p₀.1 / (2 * Real.pi)⌋
  have hp₀1 : p₀.1 = β₀ + (k₀ : ℝ) * (2 * Real.pi) := by simp [β₀, k₀, wrapAngle]
  -- Helper: given an edge i < j with continuous lift around α₀, find δ > 0 keeping ρ < radAt constant
  have hEdgeConst : ∀ (i j : Fin n) (h : i < j) (s_lift : ℝ → ℝ) (t₀ : ℝ),
      ContinuousOn (fun α => D.edgeR i j h (s_lift α)) (Set.Icc (p₀.1 - t₀) (p₀.1 + t₀)) →
      0 < t₀ →
      p₀.2 ≠ D.edgeR i j h (s_lift p₀.1) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ t₀ ∧ ∀ p : ℝ × ℝ, |p.1 - p₀.1| < δ → |p.2 - p₀.2| < δ →
        (p.2 < D.edgeR i j h (s_lift p.1) ↔ p₀.2 < D.edgeR i j h (s_lift p₀.1)) := by
    intro i j h s_lift t₀ hcont ht₀ hne
    let η := |D.edgeR i j h (s_lift p₀.1) - p₀.2| / 2
    have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) two_pos
    have hca : ContinuousWithinAt (fun α => D.edgeR i j h (s_lift α))
        (Set.Icc (p₀.1 - t₀) (p₀.1 + t₀)) p₀.1 :=
      hcont p₀.1 ⟨by linarith, by linarith⟩
    rw [Metric.continuousWithinAt_iff] at hca
    obtain ⟨δ₁, hδ₁, hnear⟩ := hca η hη
    let δ := min (min δ₁ t₀) η
    refine ⟨δ, lt_min (lt_min hδ₁ ht₀) hη, le_trans (min_le_left _ _) (min_le_right _ _), ?_⟩
    intro p h1 h2
    have h1_t : |p.1 - p₀.1| < t₀ := lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))
    have h1_d : dist p.1 p₀.1 < δ₁ := by
      rw [Real.dist_eq]; exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2_η : |p.2 - p₀.2| < η := lt_of_lt_of_le h2 (min_le_right _ _)
    have hf := hnear ⟨by linarith [(abs_lt.mp h1_t).1], by linarith [(abs_lt.mp h1_t).2]⟩ h1_d
    rw [Real.dist_eq] at hf
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hη_eq : η = (D.edgeR i j h (s_lift p₀.1) - p₀.2) / 2 := by
        simp [η, abs_of_pos (sub_pos.mpr hlt)]
      simp only [hlt, iff_true]
      linarith [(abs_lt.mp hf).1, (abs_lt.mp h2_η).2]
    · have hη_eq : η = (p₀.2 - D.edgeR i j h (s_lift p₀.1)) / 2 := by
        simp [η, abs_of_neg (sub_neg.mpr hgt)]
      have hnot_lt : ¬ p₀.2 < D.edgeR i j h (s_lift p₀.1) := not_lt.mpr (le_of_lt hgt)
      simp only [hnot_lt, iff_false, not_lt]
      linarith [(abs_lt.mp hf).2, (abs_lt.mp h2_η).1]
  by_cases hβ0 : β₀ = 0
  · -- Case A: β₀ = 0 (p₀.1 = k₀ * 2π). Every edge is active and continuous across 0 ≡ 2π!
    have hθ_gap : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ i : Fin n, t₀ < D.θ i ∧ D.θ i < 2 * Real.pi - t₀ := by
      obtain ⟨δ₁, hδ₁, hle⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n))
        (fun i => min (D.θ i) (2 * Real.pi - D.θ i))
        (fun i _ => lt_min (D.θ_pos i) (sub_pos.mpr (D.θ_lt_two_pi i)))
      refine ⟨δ₁ / 2, half_pos hδ₁, fun i => ?_⟩
      have hi := hle i (Finset.mem_univ i)
      exact ⟨lt_of_lt_of_le (half_lt_self hδ₁) (le_trans hi (min_le_left _ _)),
        by linarith [le_trans hi (min_le_right _ _)]⟩
    obtain ⟨t₀, ht₀, hgap⟩ := hθ_gap
    have hper : ∀ ij : Fin n × Fin n, ∃ δ : ℝ, 0 < δ ∧ δ ≤ t₀ ∧
        ∀ p : ℝ × ℝ, |p.1 - p₀.1| < δ → |p.2 - p₀.2| < δ →
          ((∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
              p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) ↔
           (∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 β₀ ∧
              p₀.2 < D.radAt ij.1 ij.2 h β₀)) := by
      intro ⟨i, j⟩
      by_cases hmem : ∃ h : i < j, s(i, j) ∈ Γ
      · rcases hmem with ⟨hij, he⟩
        have hcont : ContinuousOn (fun α => D.edgeR i j hij (α - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi)))
            (Set.Icc (p₀.1 - t₀) (p₀.1 + t₀)) := by
          apply (D.edgeR_cont i j hij).comp (continuous_id.sub continuous_const).continuousOn
          intro α hα
          have h1 : α - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = (α - p₀.1) + 2 * Real.pi := by
            push_cast; linarith [hp₀1, hβ0]
          change α - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi)
          rw [h1]
          exact ⟨by linarith [hα.1, (hgap j).2], by linarith [hα.2, (hgap i).1]⟩
        have hne : p₀.2 ≠ D.edgeR i j hij (p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
          intro heq
          apply hnot
          refine ⟨i, j, hij, he, k₀ - 1, ?_, heq⟩
          have h1 : p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
            push_cast; linarith [hp₀1, hβ0]
          rw [h1]
          exact ⟨le_of_lt (D.θ_lt_two_pi j), by linarith [D.θ_pos i]⟩
        obtain ⟨δ, hδ, hδt, hiff⟩ := hEdgeConst i j hij (fun α => α - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi)) t₀ hcont ht₀ hne
        refine ⟨δ, hδ, hδt, fun p h1 h2 => ?_⟩
        have h1_t : |p.1 - p₀.1| < t₀ := lt_of_lt_of_le h1 hδt
        have hact0 : D.edgeActiveHO i j β₀ := Or.inl (by rw [hβ0]; exact D.θ_pos i)
        have hrad0 : D.radAt i j hij β₀ = D.edgeR i j hij (p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
          have h1' : p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
            push_cast; linarith [hp₀1, hβ0]
          simp only [PolarGTDrawing.radAt, hβ0, le_of_lt (D.θ_pos i), ↓reduceIte, zero_add, h1']
        have hactp_radp : D.edgeActiveHO i j (wrapAngle p.1) ∧
            D.radAt i j hij (wrapAngle p.1) = D.edgeR i j hij (p.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
          have hsub : p.1 - (k₀ : ℝ) * (2 * Real.pi) = p.1 - p₀.1 := by linarith [hp₀1, hβ0]
          have hsub1 : p.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = (p.1 - p₀.1) + 2 * Real.pi := by
            push_cast; linarith [hp₀1, hβ0]
          by_cases hge : 0 ≤ p.1 - p₀.1
          · have hw : wrapAngle p.1 = p.1 - p₀.1 := by
              rw [← wrapAngle_sub_int_mul p.1 k₀, hsub]
              exact wrapAngle_eq_self ⟨hge, by linarith [(abs_lt.mp h1_t).2, (hgap i).1, D.θ_lt_two_pi i]⟩
            have hlt_i : wrapAngle p.1 < D.θ i := by rw [hw]; linarith [(abs_lt.mp h1_t).2, (hgap i).1]
            refine ⟨Or.inl hlt_i, ?_⟩
            simp only [PolarGTDrawing.radAt, le_of_lt hlt_i, ↓reduceIte]
            rw [hw, hsub1]
          · push Not at hge
            have hw : wrapAngle p.1 = (p.1 - p₀.1) + 2 * Real.pi := by
              rw [← wrapAngle_sub_int_mul p.1 (k₀ - 1), hsub1]
              exact wrapAngle_eq_self ⟨by linarith [(abs_lt.mp h1_t).1, (hgap j).2, D.θ_pos j], by linarith⟩
            have hj_le : D.θ j ≤ wrapAngle p.1 := by rw [hw]; linarith [(abs_lt.mp h1_t).1, (hgap j).2]
            have hnot_i : ¬ wrapAngle p.1 ≤ D.θ i := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono hij) hj_le)
            refine ⟨Or.inr hj_le, ?_⟩
            simp only [PolarGTDrawing.radAt, hnot_i, ↓reduceIte]
            rw [hw, hsub1]
        have heq_lt := hiff p h1 h2
        rw [← hrad0, ← hactp_radp.2] at heq_lt
        exact ⟨fun ⟨_, _, _, hlt⟩ => ⟨hij, he, hact0, heq_lt.mp hlt⟩,
          fun ⟨_, _, _, hlt⟩ => ⟨hij, he, hactp_radp.1, heq_lt.mpr hlt⟩⟩
      · exact ⟨t₀, ht₀, le_rfl, fun p _ _ =>
          ⟨fun ⟨h, he, _⟩ => absurd ⟨h, he⟩ hmem, fun ⟨h, he, _⟩ => absurd ⟨h, he⟩ hmem⟩⟩
    choose δf hδf using hper
    obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n × Fin n)) δf
      (fun ij _ => (hδf ij).1)
    refine ⟨δ, hδ, fun p h1 h2 => ?_⟩
    simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount]
    have hfilt : @Finset.filter (Fin n × Fin n)
        (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
          p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) (Classical.decPred _) Finset.univ =
        @Finset.filter (Fin n × Fin n)
        (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p₀.1) ∧
          p₀.2 < D.radAt ij.1 ij.2 h (wrapAngle p₀.1)) (Classical.decPred _) Finset.univ := by
      ext ij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hδf ij).2.2 p (lt_of_lt_of_le h1 (hδle ij (Finset.mem_univ ij)))
        (lt_of_lt_of_le h2 (hδle ij (Finset.mem_univ ij)))
    rw [hfilt]
  · -- Case B & C: 0 < β₀ < 2π
    have hβ0_pos : 0 < β₀ := lt_of_le_of_ne hβ₀.1 (Ne.symm hβ0)
    have hwrap_near : ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ min β₀ (2 * Real.pi - β₀) →
        ∀ α : ℝ, |α - p₀.1| < t₀ → wrapAngle α = α - (k₀ : ℝ) * (2 * Real.pi) := by
      intro t₀ _ ht₀ α hα
      have h1 := (abs_lt.mp hα).1
      have h2 := (abs_lt.mp hα).2
      have hlo : 0 ≤ α - (k₀ : ℝ) * (2 * Real.pi) := by linarith [le_trans ht₀ (min_le_left _ _)]
      have hhi : α - (k₀ : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [le_trans ht₀ (min_le_right _ _)]
      rw [← wrapAngle_sub_int_mul α k₀, wrapAngle_eq_self ⟨hlo, hhi⟩]
    by_cases hhit : ∃ v : Fin n, β₀ = D.θ v
    · -- Case C: β₀ = D.θ v
      rcases hhit with ⟨v, hv⟩
      have hgap_v : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ min β₀ (2 * Real.pi - β₀) ∧
          ∀ u : Fin n, u ≠ v → t₀ < |D.θ u - D.θ v| := by
        obtain ⟨δ₁, hδ₁, hle⟩ := exists_pos_le_all (Finset.univ.erase v)
          (fun u => |D.θ u - D.θ v|)
          (fun u hu => abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hu).1 (D.θ_strictMono.injective h))))
        refine ⟨min (min β₀ (2 * Real.pi - β₀)) (δ₁ / 2),
          lt_min (lt_min hβ0_pos (sub_pos.mpr hβ₀.2)) (half_pos hδ₁), min_le_left _ _, fun u huv => ?_⟩
        have hu := hle u (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hδ₁) hu)
      obtain ⟨t₀, ht₀, ht₀_wrap, hgap⟩ := hgap_v
      -- Step 1: Non-incident edges (i ≠ v ∧ j ≠ v) keep identical filter membership!
      have hNonInc : ∀ ij : Fin n × Fin n, ij.1 ≠ v → ij.2 ≠ v →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ t₀ ∧ ∀ p : ℝ × ℝ, |p.1 - p₀.1| < δ → |p.2 - p₀.2| < δ →
            ((∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
                p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) ↔
             (∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 β₀ ∧
                p₀.2 < D.radAt ij.1 ij.2 h β₀)) := by
        intro ⟨i, j⟩ hiv hjv
        by_cases hmem : ∃ h : i < j, s(i, j) ∈ Γ
        · rcases hmem with ⟨hij, he⟩
          have hgi := hgap i hiv; have hgj := hgap j hjv
          by_cases hlt_i : β₀ < D.θ i
          · -- v < i < j: active with shift + 2π on [p₀.1 - t₀, p₀.1 + t₀]
            have hcont : ContinuousOn (fun α => D.edgeR i j hij (α - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi))
                (Set.Icc (p₀.1 - t₀) (p₀.1 + t₀)) := by
              apply (D.edgeR_cont i j hij).comp ((continuous_id.sub continuous_const).add continuous_const).continuousOn
              intro α hα
              have hti : t₀ < D.θ i - β₀ := by rw [hv]; rwa [abs_of_pos (by linarith)] at hgi
              change α - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi)
              exact ⟨by linarith [hα.1, hp₀1, le_trans ht₀_wrap (min_le_left _ _), D.θ_lt_two_pi j],
                by linarith [hα.2, hp₀1, hti]⟩
            have hne : p₀.2 ≠ D.edgeR i j hij (p₀.1 - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi) := by
              intro heq; apply hnot
              refine ⟨i, j, hij, he, k₀ - 1, ?_, ?_⟩
              · have h1 : p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = β₀ + 2 * Real.pi := by push_cast; linarith [hp₀1]
                rw [h1]; exact ⟨by linarith [hβ₀.1, D.θ_lt_two_pi j], by linarith⟩
              · have h1 : p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = p₀.1 - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
                rw [h1]; exact heq
            obtain ⟨δ, hδ, hδt, hiff⟩ := hEdgeConst i j hij (fun α => α - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi) t₀ hcont ht₀ hne
            refine ⟨δ, hδ, hδt, fun p h1 h2 => ?_⟩
            have h1_t : |p.1 - p₀.1| < t₀ := lt_of_lt_of_le h1 hδt
            have hwp := hwrap_near t₀ ht₀ ht₀_wrap p.1 h1_t
            have hti : t₀ < D.θ i - β₀ := by rw [hv]; rwa [abs_of_pos (by linarith)] at hgi
            have hwp_lt : wrapAngle p.1 < D.θ i := by rw [hwp]; linarith [(abs_lt.mp h1_t).2, hp₀1]
            have hradp : D.radAt i j hij (wrapAngle p.1) = D.edgeR i j hij (p.1 - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi) := by
              simp only [PolarGTDrawing.radAt, le_of_lt hwp_lt, ↓reduceIte]
              rw [hwp]
            have hrad0 : D.radAt i j hij β₀ = D.edgeR i j hij (p₀.1 - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi) := by
              have hb : p₀.1 - (k₀ : ℝ) * (2 * Real.pi) = β₀ := by linarith [hp₀1]
              simp only [PolarGTDrawing.radAt, le_of_lt hlt_i, ↓reduceIte, hb]
            have heq_lt := hiff p h1 h2
            rw [← hradp, ← hrad0] at heq_lt
            exact ⟨fun ⟨_, _, _, h⟩ => ⟨hij, he, Or.inl hlt_i, heq_lt.mp h⟩,
              fun ⟨_, _, _, h⟩ => ⟨hij, he, Or.inl hwp_lt, heq_lt.mpr h⟩⟩
          · push Not at hlt_i
            have hi_lt : D.θ i < β₀ := lt_of_le_of_ne hlt_i (fun h => hiv (D.θ_strictMono.injective (h.trans hv)))
            by_cases hj_le : D.θ j ≤ β₀
            · have hj_lt : D.θ j < β₀ := lt_of_le_of_ne hj_le (fun h => hjv (D.θ_strictMono.injective (h.trans hv)))
              have hcont : ContinuousOn (fun α => D.edgeR i j hij (α - (k₀ : ℝ) * (2 * Real.pi)))
                  (Set.Icc (p₀.1 - t₀) (p₀.1 + t₀)) := by
                apply (D.edgeR_cont i j hij).comp (continuous_id.sub continuous_const).continuousOn
                intro α hα
                have htj : t₀ < β₀ - D.θ j := by rw [hv]; rwa [abs_of_neg (by linarith), neg_sub] at hgj
                change α - (k₀ : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi)
                exact ⟨by linarith [hα.1, hp₀1, htj], by linarith [hα.2, hp₀1, le_trans ht₀_wrap (min_le_right _ _), D.θ_pos i]⟩
              have hne : p₀.2 ≠ D.edgeR i j hij (p₀.1 - (k₀ : ℝ) * (2 * Real.pi)) := by
                intro heq; apply hnot
                refine ⟨i, j, hij, he, k₀, ?_, heq⟩
                have hb : p₀.1 - (k₀ : ℝ) * (2 * Real.pi) = β₀ := by linarith [hp₀1]
                rw [hb]; exact ⟨hj_le, by linarith [hβ₀.2, D.θ_pos i]⟩
              obtain ⟨δ, hδ, hδt, hiff⟩ := hEdgeConst i j hij (fun α => α - (k₀ : ℝ) * (2 * Real.pi)) t₀ hcont ht₀ hne
              refine ⟨δ, hδ, hδt, fun p h1 h2 => ?_⟩
              have h1_t : |p.1 - p₀.1| < t₀ := lt_of_lt_of_le h1 hδt
              have hwp := hwrap_near t₀ ht₀ ht₀_wrap p.1 h1_t
              have htj : t₀ < β₀ - D.θ j := by rw [hv]; rwa [abs_of_neg (by linarith), neg_sub] at hgj
              have hwp_gt : D.θ j < wrapAngle p.1 := by rw [hwp]; linarith [(abs_lt.mp h1_t).1, hp₀1]
              have hnot_ip : ¬ wrapAngle p.1 ≤ D.θ i := not_le.mpr (lt_trans (D.θ_strictMono hij) hwp_gt)
              have hnot_i0 : ¬ β₀ ≤ D.θ i := not_le.mpr hi_lt
              have hradp : D.radAt i j hij (wrapAngle p.1) = D.edgeR i j hij (p.1 - (k₀ : ℝ) * (2 * Real.pi)) := by
                simp only [PolarGTDrawing.radAt, hnot_ip, ↓reduceIte]
                rw [hwp]
              have hrad0 : D.radAt i j hij β₀ = D.edgeR i j hij (p₀.1 - (k₀ : ℝ) * (2 * Real.pi)) := by
                have hb : p₀.1 - (k₀ : ℝ) * (2 * Real.pi) = β₀ := by linarith [hp₀1]
                simp only [PolarGTDrawing.radAt, hnot_i0, ↓reduceIte, hb]
              have heq_lt := hiff p h1 h2
              rw [← hradp, ← hrad0] at heq_lt
              exact ⟨fun ⟨_, _, _, h⟩ => ⟨hij, he, Or.inr hj_le, heq_lt.mp h⟩,
                fun ⟨_, _, _, h⟩ => ⟨hij, he, Or.inr (le_of_lt hwp_gt), heq_lt.mpr h⟩⟩
            · -- i < v < j: INACTIVE both at β₀ and near p₀.1!
              push Not at hj_le
              refine ⟨t₀, ht₀, le_rfl, fun p h1 _ => ?_⟩
              have hwp := hwrap_near t₀ ht₀ ht₀_wrap p.1 h1
              have hti : t₀ < β₀ - D.θ i := by rw [hv]; rwa [abs_of_neg (by linarith), neg_sub] at hgi
              have htj : t₀ < D.θ j - β₀ := by rw [hv]; rwa [abs_of_pos (by linarith)] at hgj
              have hnotp : ¬ D.edgeActiveHO i j (wrapAngle p.1) := by
                rintro (h | h) <;> rw [hwp] at h <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, hp₀1]
              have hnot0 : ¬ D.edgeActiveHO i j β₀ := by rintro (h | h) <;> linarith
              exact ⟨fun ⟨_, _, ha, _⟩ => absurd ha hnotp, fun ⟨_, _, ha, _⟩ => absurd ha hnot0⟩
        · exact ⟨t₀, ht₀, le_rfl, fun _ _ _ =>
            ⟨fun ⟨h, he, _⟩ => absurd ⟨h, he⟩ hmem, fun ⟨h, he, _⟩ => absurd ⟨h, he⟩ hmem⟩⟩
      -- Pick common δ_non for all non-incident pairs
      have hNonIncAll : ∃ δ_non : ℝ, 0 < δ_non ∧ δ_non ≤ t₀ ∧
          ∀ ij : Fin n × Fin n, ij.1 ≠ v → ij.2 ≠ v →
            ∀ p : ℝ × ℝ, |p.1 - p₀.1| < δ_non → |p.2 - p₀.2| < δ_non →
              ((∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
                  p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) ↔
               (∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 β₀ ∧
                  p₀.2 < D.radAt ij.1 ij.2 h β₀)) := by
        let nonIncS : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => ij.1 ≠ v ∧ ij.2 ≠ v)
        have hch : ∀ ij ∈ nonIncS, ∃ δ : ℝ, 0 < δ ∧ δ ≤ t₀ ∧ _ :=
          fun ij hij => hNonInc ij (Finset.mem_filter.mp hij).2.1 (Finset.mem_filter.mp hij).2.2
        choose δfn hδfn using hch
        obtain ⟨δ₁, hδ₁, hle⟩ := exists_pos_le_all nonIncS (fun ij => if h : ij ∈ nonIncS then δfn ij h else 1)
          (fun ij hij => by simp [hij, (hδfn ij hij).1])
        refine ⟨min δ₁ t₀, lt_min hδ₁ ht₀, min_le_right _ _, fun ij h1 h2 p hp1 hp2 => ?_⟩
        have hm : ij ∈ nonIncS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        have hle' : min δ₁ t₀ ≤ δfn ij hm := le_trans (min_le_left _ _) (by simpa [hm] using hle ij hm)
        exact (hδfn ij hm).2.2 p (lt_of_lt_of_le hp1 hle') (lt_of_lt_of_le hp2 hle')
      obtain ⟨δ_non, hδ_non, hδ_non_le, hNonInc_eq⟩ := hNonIncAll
      -- Step 2: Handle incident edges of v in Γ!
      by_cases hdeg0 : edgeDegree Γ v = 0
      · -- No edges of Γ are incident to v!
        have hno_inc : ∀ u : Fin n, u ≠ v → s(v, u) ∉ Γ := by
          intro u huv hmem
          have hpos : 0 < edgeDegree Γ v :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hmem⟩⟩
          omega
        refine ⟨δ_non, hδ_non, fun p h1 h2 => ?_⟩
        simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount]
        have hfilt : @Finset.filter (Fin n × Fin n)
            (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
              p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) (Classical.decPred _) Finset.univ =
            @Finset.filter (Fin n × Fin n)
            (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p₀.1) ∧
              p₀.2 < D.radAt ij.1 ij.2 h (wrapAngle p₀.1)) (Classical.decPred _) Finset.univ := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hiv : i = v
          · subst hiv
            exact ⟨fun ⟨hij, he, _⟩ => absurd he (hno_inc j (ne_of_gt hij)),
              fun ⟨hij, he, _⟩ => absurd he (hno_inc j (ne_of_gt hij))⟩
          · by_cases hjv : j = v
            · subst hjv
              exact ⟨fun ⟨hij, he, _⟩ => absurd (Sym2.eq_swap ▸ he) (hno_inc i (ne_of_lt hij)),
                fun ⟨hij, he, _⟩ => absurd (Sym2.eq_swap ▸ he) (hno_inc i (ne_of_lt hij))⟩
            · exact hNonInc_eq (i, j) hiv hjv p h1 h2
        rw [hfilt]
      · -- deg_Γ(v) > 0, so (p₀.1, r v) ∈ OnEdgeSet D Γ, hence p₀.2 ≠ D.r v!
        have hpos_deg : 0 < edgeDegree Γ v := Nat.pos_of_ne_zero hdeg0
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos_deg
        obtain ⟨hu₀_ne, hu₀_mem⟩ := (Finset.mem_filter.mp hu₀).2
        have hne_rv : p₀.2 ≠ D.r v := by
          intro hr
          apply hnot
          rcases lt_or_gt_of_ne hu₀_ne with hlt | hgt
          · refine ⟨u₀, v, hlt, Sym2.eq_swap ▸ hu₀_mem, k₀, ?_, ?_⟩
            · have hb : p₀.1 - (k₀ : ℝ) * (2 * Real.pi) = D.θ v := by linarith [hp₀1, hv]
              rw [hb]; exact ⟨le_rfl, by linarith [D.θ_lt_two_pi v, D.θ_pos u₀]⟩
            · have hb : p₀.1 - (k₀ : ℝ) * (2 * Real.pi) = D.θ v := by linarith [hp₀1, hv]
              rw [hb, D.edgeR_start u₀ v hlt, hr]
          · refine ⟨v, u₀, hgt, hu₀_mem, k₀ - 1, ?_, ?_⟩
            · have hb : p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = D.θ v + 2 * Real.pi := by
                push_cast; linarith [hp₀1, hv]
              rw [hb]; exact ⟨by linarith [D.θ_pos v, D.θ_lt_two_pi u₀], le_rfl⟩
            · have hb : p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = D.θ v + 2 * Real.pi := by
                push_cast; linarith [hp₀1, hv]
              rw [hb, D.edgeR_end v u₀ hgt, hr]
        let η := |D.r v - p₀.2| / 2
        have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_rv.symm)) two_pos
        -- Every edge incident to v stays within η of D.r v on its side of D.θ v within δ_inc!
        have hIncNear : ∃ δ_inc : ℝ, 0 < δ_inc ∧ δ_inc ≤ min δ_non η ∧
            (∀ (i : Fin n) (h : i < v) (α : ℝ), α ∈ Set.Icc (D.θ v) (D.θ v + δ_inc) →
              |D.edgeR i v h α - D.r v| < η) ∧
            (∀ (j : Fin n) (h : v < j) (α : ℝ), α ∈ Set.Icc (D.θ v - δ_inc) (D.θ v) →
              |D.edgeR v j h (α + 2 * Real.pi) - D.r v| < η) := by
          have hR : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧
              ∀ (h : i < v) (α : ℝ), α ∈ Set.Icc (D.θ v) (D.θ v + δ) → |D.edgeR i v h α - D.r v| < η := by
            intro i
            by_cases h : i < v
            · have hca := D.edgeR_cont i v h (D.θ v) ⟨le_rfl, by linarith [D.θ_pos i, D.θ_lt_two_pi v]⟩
              rw [Metric.continuousWithinAt_iff, D.edgeR_start i v h] at hca
              obtain ⟨δ, hδ, hnear⟩ := hca η hη
              let δ' := min (δ / 2) (2 * Real.pi - D.θ v)
              refine ⟨δ', lt_min (half_pos hδ) (sub_pos.mpr (D.θ_lt_two_pi v)), fun _ α hα => ?_⟩
              have hα_in : α ∈ Set.Icc (D.θ v) (D.θ i + 2 * Real.pi) :=
                ⟨hα.1, by linarith [hα.2, min_le_right (δ / 2) (2 * Real.pi - D.θ v), D.θ_pos i]⟩
              have hdist : dist α (D.θ v) < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hα.1)]
                linarith [hα.2, min_le_left (δ / 2) (2 * Real.pi - D.θ v)]
              simpa [Real.dist_eq] using hnear hα_in hdist
            · exact ⟨1, zero_lt_one, fun h' => absurd h' h⟩
          have hL : ∀ j : Fin n, ∃ δ : ℝ, 0 < δ ∧
              ∀ (h : v < j) (α : ℝ), α ∈ Set.Icc (D.θ v - δ) (D.θ v) → |D.edgeR v j h (α + 2 * Real.pi) - D.r v| < η := by
            intro j
            by_cases h : v < j
            · have hca := D.edgeR_cont v j h (D.θ v + 2 * Real.pi) ⟨by linarith [D.θ_pos v, D.θ_lt_two_pi j], le_rfl⟩
              rw [Metric.continuousWithinAt_iff, D.edgeR_end v j h] at hca
              obtain ⟨δ, hδ, hnear⟩ := hca η hη
              let δ' := min (δ / 2) (D.θ v)
              refine ⟨δ', lt_min (half_pos hδ) (D.θ_pos v), fun _ α hα => ?_⟩
              have hα_in : α + 2 * Real.pi ∈ Set.Icc (D.θ j) (D.θ v + 2 * Real.pi) :=
                ⟨by linarith [hα.1, min_le_right (δ / 2) (D.θ v), D.θ_lt_two_pi j], by linarith [hα.2]⟩
              have hdist : dist (α + 2 * Real.pi) (D.θ v + 2 * Real.pi) < δ := by
                rw [Real.dist_eq, show α + 2 * Real.pi - (D.θ v + 2 * Real.pi) = α - D.θ v by ring,
                  abs_of_nonpos (sub_nonpos.mpr hα.2)]
                linarith [hα.1, min_le_left (δ / 2) (D.θ v)]
              simpa [Real.dist_eq] using hnear hα_in hdist
            · exact ⟨1, zero_lt_one, fun h' => absurd h' h⟩
          choose δR hδR using hR
          choose δL hδL using hL
          obtain ⟨dR, hdR, hdR_le⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n)) δR (fun i _ => (hδR i).1)
          obtain ⟨dL, hdL, hdL_le⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n)) δL (fun j _ => (hδL j).1)
          let δ_inc := min (min δ_non η) (min dR dL)
          refine ⟨δ_inc, lt_min (lt_min hδ_non hη) (lt_min hdR hdL), min_le_left _ _, ?_, ?_⟩
          · intro i h α hα
            have hle' : δ_inc ≤ δR i := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (hdR_le i (Finset.mem_univ _)))
            exact (hδR i).2 h α ⟨hα.1, by linarith [hα.2]⟩
          · intro j h α hα
            have hle' : δ_inc ≤ δL j := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hdL_le j (Finset.mem_univ _)))
            exact (hδL j).2 h α ⟨by linarith [hα.1], hα.2⟩
        obtain ⟨δ_inc, hδ_inc, hδ_inc_le, hRnear, hLnear⟩ := hIncNear
        refine ⟨δ_inc, hδ_inc, fun p h1 h2 => ?_⟩
        have h1_non : |p.1 - p₀.1| < δ_non := lt_of_lt_of_le h1 (le_trans hδ_inc_le (min_le_left _ _))
        have h2_non : |p.2 - p₀.2| < δ_non := lt_of_lt_of_le h2 (le_trans hδ_inc_le (min_le_left _ _))
        have h1_t : |p.1 - p₀.1| < t₀ := lt_of_lt_of_le h1_non hδ_non_le
        have h2_η : |p.2 - p₀.2| < η := lt_of_lt_of_le h2 (le_trans hδ_inc_le (min_le_right _ _))
        have hwp := hwrap_near t₀ ht₀ ht₀_wrap p.1 h1_t
        have hwp_diff : |wrapAngle p.1 - D.θ v| < δ_inc := by
          rw [hwp]; have : p.1 - (k₀ : ℝ) * (2 * Real.pi) - D.θ v = p.1 - p₀.1 := by linarith [hp₀1, hv]
          rwa [this]
        -- Partition edgeSetAboveCount into non-incident (identical!) + incident!
        let filtP : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij =>
          ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
            p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1))
        let filt0 : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij =>
          ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 β₀ ∧
            p₀.2 < D.radAt ij.1 ij.2 h β₀)
        have hsplit : ∀ S : Finset (Fin n × Fin n),
            S.card = (S.filter (fun ij => ij.1 ≠ v ∧ ij.2 ≠ v)).card +
              (S.filter (fun ij => ij.1 = v ∨ ij.2 = v)).card := by
          intro S
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext ij; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_left]; intro ij hA hB
            have hA' := (Finset.mem_filter.mp hA).2
            have hB' := (Finset.mem_filter.mp hB).2
            rcases hB' with h | h <;> [exact hA'.1 h; exact hA'.2 h]
        have hnon_eq : filtP.filter (fun ij => ij.1 ≠ v ∧ ij.2 ≠ v) =
            filt0.filter (fun ij => ij.1 ≠ v ∧ ij.2 ≠ v) := by
          ext ij; simp only [filtP, filt0, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h, hne⟩ => ⟨(hNonInc_eq ij hne.1 hne.2 p h1_non h2_non).mp h, hne⟩,
            fun ⟨h, hne⟩ => ⟨(hNonInc_eq ij hne.1 hne.2 p h1_non h2_non).mpr h, hne⟩⟩
        simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount]
        have hPeq : @Finset.filter (Fin n × Fin n)
            (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
              p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) (Classical.decPred _) Finset.univ = filtP := by
          ext ij; simp only [filtP, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0eq : @Finset.filter (Fin n × Fin n)
            (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p₀.1) ∧
              p₀.2 < D.radAt ij.1 ij.2 h (wrapAngle p₀.1)) (Classical.decPred _) Finset.univ = filt0 := by
          ext ij; simp only [filt0, β₀, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hPeq, h0eq, hsplit filtP, hsplit filt0, hnon_eq]
        -- Compare the incident counts mod 2!
        have hinc_mod : (filtP.filter (fun ij => ij.1 = v ∨ ij.2 = v)).card % 2 =
            (filt0.filter (fun ij => ij.1 = v ∨ ij.2 = v)).card % 2 := by
          rcases lt_or_gt_of_ne hne_rv with hlt | hgt
          · -- p₀.2 < D.r v: EVERY active incident edge has radAt > p.2 (and > p₀.2)!
            have hη_eq : η = (D.r v - p₀.2) / 2 := by simp [η, abs_of_pos (sub_pos.mpr hlt)]
            have hinc0 : (filt0.filter (fun ij => ij.1 = v ∨ ij.2 = v)) =
                Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < v ∧ ij.2 = v ∧ s(ij.1, v) ∈ Γ) := by
              ext ⟨i, j⟩
              simp only [filt0, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨hij, he, hact, _⟩, hiv | hjv⟩
                · rw [hiv] at hij hact
                  exfalso
                  rcases hact with h | h
                  · linarith [hv]
                  · linarith [hv, D.θ_strictMono hij]
                · rw [hjv] at hij he; exact ⟨hij, hjv, he⟩
              · rintro ⟨hiv, hjv, he⟩
                rw [hjv]
                refine ⟨⟨hiv, he, Or.inr (le_of_eq hv.symm), ?_⟩, Or.inr rfl⟩
                have hnot_i : ¬ β₀ ≤ D.θ i := not_le.mpr (by rw [hv]; exact D.θ_strictMono hiv)
                simp only [PolarGTDrawing.radAt, hnot_i, ↓reduceIte]
                rw [hv, D.edgeR_start i v hiv]; exact hlt
            by_cases hge : D.θ v ≤ wrapAngle p.1
            · -- wrapAngle p.1 ≥ D.θ v: exact same right-departing set!
              have hincP : (filtP.filter (fun ij => ij.1 = v ∨ ij.2 = v)) =
                  Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < v ∧ ij.2 = v ∧ s(ij.1, v) ∈ Γ) := by
                ext ⟨i, j⟩
                simp only [filtP, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨hij, he, hact, _⟩, hiv | hjv⟩
                  · rw [hiv] at hij hact
                    exfalso
                    have hgj := hgap j (ne_of_gt hij)
                    have htj : t₀ < D.θ j - D.θ v := by rwa [abs_of_pos (sub_pos.mpr (D.θ_strictMono hij))] at hgj
                    rcases hact with h | h
                    · linarith
                    · linarith [(abs_lt.mp hwp_diff).2, le_trans hδ_inc_le (min_le_left _ _), hδ_non_le]
                  · rw [hjv] at hij he; exact ⟨hij, hjv, he⟩
                · rintro ⟨hiv, hjv, he⟩
                  rw [hjv]
                  refine ⟨⟨hiv, he, Or.inr hge, ?_⟩, Or.inr rfl⟩
                  have hnot_i : ¬ wrapAngle p.1 ≤ D.θ i := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono hiv) hge)
                  simp only [PolarGTDrawing.radAt, hnot_i, ↓reduceIte]
                  have hrn := hRnear i hiv (wrapAngle p.1) ⟨hge, le_of_lt (by linarith [(abs_lt.mp hwp_diff).2])⟩
                  linarith [(abs_lt.mp hrn).1, (abs_lt.mp h2_η).2]
              rw [hincP, hinc0]
            · -- wrapAngle p.1 < D.θ v: left-arriving set! L_left + L_right = edgeDegree Γ v (even!)
              push Not at hge
              have hincP : (filtP.filter (fun ij => ij.1 = v ∨ ij.2 = v)) =
                  Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 = v ∧ v < ij.2 ∧ s(v, ij.2) ∈ Γ) := by
                ext ⟨i, j⟩
                simp only [filtP, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨hij, he, hact, _⟩, hiv | hjv⟩
                  · rw [hiv] at hij he; exact ⟨hiv, hij, he⟩
                  · rw [hjv] at hij hact
                    exfalso
                    have hgi := hgap i (ne_of_lt hij)
                    have hti : t₀ < D.θ v - D.θ i := by rwa [abs_of_neg (sub_neg.mpr (D.θ_strictMono hij)), neg_sub] at hgi
                    rcases hact with h | h
                    · linarith [(abs_lt.mp hwp_diff).1, le_trans hδ_inc_le (min_le_left _ _), hδ_non_le]
                    · linarith
                · rintro ⟨hiv, hvj, he⟩
                  rw [hiv]
                  refine ⟨⟨hvj, he, Or.inl hge, ?_⟩, Or.inl rfl⟩
                  simp only [PolarGTDrawing.radAt, le_of_lt hge, ↓reduceIte]
                  have hln := hLnear j hvj (wrapAngle p.1) ⟨le_of_lt (by linarith [(abs_lt.mp hwp_diff).1]), le_of_lt hge⟩
                  linarith [(abs_lt.mp hln).1, (abs_lt.mp h2_η).2]
              rw [hincP, hinc0]
              -- Show card L_left + card L_right = edgeDegree Γ v
              have hcardL : (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 = v ∧ v < ij.2 ∧ s(v, ij.2) ∈ Γ)).card =
                  (Finset.univ.filter (fun u : Fin n => v < u ∧ s(v, u) ∈ Γ)).card := by
                refine Finset.card_bij (fun ij _ => ij.2) ?_ ?_ ?_
                · intro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.2
                · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  exact Prod.ext (h1.1.trans h2.1.symm) heq
                · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  exact ⟨(v, u), by simp [hu], rfl⟩
              have hcardR : (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < v ∧ ij.2 = v ∧ s(ij.1, v) ∈ Γ)).card =
                  (Finset.univ.filter (fun u : Fin n => u < v ∧ s(v, u) ∈ Γ)).card := by
                refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
                · intro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
                  exact ⟨h.1, Sym2.eq_swap ▸ h.2.2⟩
                · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  exact Prod.ext heq (h1.2.1.trans h2.2.1.symm)
                · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  exact ⟨(u, v), by simp [hu.1, Sym2.eq_swap, hu.2], rfl⟩
              have hsum : (Finset.univ.filter (fun u : Fin n => v < u ∧ s(v, u) ∈ Γ)).card +
                  (Finset.univ.filter (fun u : Fin n => u < v ∧ s(v, u) ∈ Γ)).card = edgeDegree Γ v := by
                rw [← Finset.card_union_of_disjoint]
                · unfold edgeDegree; congr 1; ext u
                  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨by rintro (⟨h, hm⟩ | ⟨h, hm⟩); exact ⟨ne_of_gt h, hm⟩; exact ⟨ne_of_lt h, hm⟩,
                    fun ⟨hne, hm⟩ => (lt_or_gt_of_ne hne).elim (fun h => Or.inr ⟨h, hm⟩) (fun h => Or.inl ⟨h, hm⟩)⟩
                · rw [Finset.disjoint_left]; intro u hA hB
                  exact lt_asymm (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hB).2.1
              rw [hcardL, hcardR]
              rcases hEuler v with ⟨k, hk⟩
              omega
          · -- D.r v < p₀.2: ZERO incident edges have radAt > p.2 or > p₀.2!
            have hη_eq : η = (p₀.2 - D.r v) / 2 := by simp [η, abs_of_neg (sub_neg.mpr hgt)]
            have hinc0 : filt0.filter (fun ij => ij.1 = v ∨ ij.2 = v) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              rintro ⟨i, j⟩ h
              simp only [filt0, Finset.mem_filter, Finset.mem_univ, true_and] at h
              rcases h with ⟨⟨hij, _, hact, hlt⟩, hiv | hjv⟩
              · rw [hiv] at hij hact
                rcases hact with h1' | h1' <;> linarith [hv, D.θ_strictMono hij]
              · subst j
                have hnot_i : ¬ β₀ ≤ D.θ i := not_le.mpr (by rw [hv]; exact D.θ_strictMono hij)
                simp only [PolarGTDrawing.radAt, hnot_i, ↓reduceIte] at hlt
                rw [hv, D.edgeR_start i v hij] at hlt
                linarith
            have hincP : filtP.filter (fun ij => ij.1 = v ∨ ij.2 = v) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              rintro ⟨i, j⟩ h
              simp only [filtP, Finset.mem_filter, Finset.mem_univ, true_and] at h
              rcases h with ⟨⟨hij, _, hact, hlt⟩, hiv | hjv⟩
              · subst i
                have hgj := hgap j (ne_of_gt hij)
                have htj : t₀ < D.θ j - D.θ v := by rwa [abs_of_pos (sub_pos.mpr (D.θ_strictMono hij))] at hgj
                have hlt_v : wrapAngle p.1 < D.θ v := by
                  rcases hact with h1' | h1'
                  · exact h1'
                  · exfalso; linarith [(abs_lt.mp hwp_diff).2, le_trans hδ_inc_le (min_le_left _ _), hδ_non_le]
                simp only [PolarGTDrawing.radAt, le_of_lt hlt_v, ↓reduceIte] at hlt
                have hln := hLnear j hij (wrapAngle p.1) ⟨le_of_lt (by linarith [(abs_lt.mp hwp_diff).1]), le_of_lt hlt_v⟩
                linarith [(abs_lt.mp hln).2, (abs_lt.mp h2_η).1]
              · subst j
                have hgi := hgap i (ne_of_lt hij)
                have hti : t₀ < D.θ v - D.θ i := by rwa [abs_of_neg (sub_neg.mpr (D.θ_strictMono hij)), neg_sub] at hgi
                have hge_v : D.θ v ≤ wrapAngle p.1 := by
                  rcases hact with h1' | h1'
                  · exfalso; linarith [(abs_lt.mp hwp_diff).1, le_trans hδ_inc_le (min_le_left _ _), hδ_non_le]
                  · exact h1'
                have hnot_i : ¬ wrapAngle p.1 ≤ D.θ i := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono hij) hge_v)
                simp only [PolarGTDrawing.radAt, hnot_i, ↓reduceIte] at hlt
                have hrn := hRnear i hij (wrapAngle p.1) ⟨hge_v, le_of_lt (by linarith [(abs_lt.mp hwp_diff).2])⟩
                linarith [(abs_lt.mp hrn).2, (abs_lt.mp h2_η).1]
            rw [hincP, hinc0]
        rw [Nat.add_mod, Nat.add_mod _ (filt0.filter _).card, hinc_mod]
    · -- Case B: β₀ ∈ (0, 2π) and ∀ v, β₀ ≠ D.θ v
      push Not at hhit
      have hgap_b : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ min β₀ (2 * Real.pi - β₀) ∧
          ∀ u : Fin n, t₀ < |D.θ u - β₀| := by
        obtain ⟨δ₁, hδ₁, hle⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n))
          (fun u => |D.θ u - β₀|)
          (fun u _ => abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hhit u))))
        refine ⟨min (min β₀ (2 * Real.pi - β₀)) (δ₁ / 2),
          lt_min (lt_min hβ0_pos (sub_pos.mpr hβ₀.2)) (half_pos hδ₁), min_le_left _ _, fun u => ?_⟩
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hδ₁) (hle u (Finset.mem_univ _)))
      obtain ⟨t₀, ht₀, ht₀_wrap, hgap⟩ := hgap_b
      have hper : ∀ ij : Fin n × Fin n, ∃ δ : ℝ, 0 < δ ∧ δ ≤ t₀ ∧
          ∀ p : ℝ × ℝ, |p.1 - p₀.1| < δ → |p.2 - p₀.2| < δ →
            ((∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
                p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) ↔
             (∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 β₀ ∧
                p₀.2 < D.radAt ij.1 ij.2 h β₀)) := by
        intro ⟨i, j⟩
        by_cases hmem : ∃ h : i < j, s(i, j) ∈ Γ
        · rcases hmem with ⟨hij, he⟩
          have hgi := hgap i; have hgj := hgap j
          by_cases hlt_i : β₀ < D.θ i
          · have hti : t₀ < D.θ i - β₀ := by rwa [abs_of_pos (by linarith)] at hgi
            have hcont : ContinuousOn (fun α => D.edgeR i j hij (α - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi))
                (Set.Icc (p₀.1 - t₀) (p₀.1 + t₀)) := by
              apply (D.edgeR_cont i j hij).comp ((continuous_id.sub continuous_const).add continuous_const).continuousOn
              intro α hα
              change α - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi)
              exact ⟨by linarith [hα.1, hp₀1, le_trans ht₀_wrap (min_le_left _ _), D.θ_lt_two_pi j],
                by linarith [hα.2, hp₀1, hti]⟩
            have hne : p₀.2 ≠ D.edgeR i j hij (p₀.1 - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi) := by
              intro heq; apply hnot
              refine ⟨i, j, hij, he, k₀ - 1, ?_, ?_⟩
              · have h1 : p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = β₀ + 2 * Real.pi := by push_cast; linarith [hp₀1]
                rw [h1]; exact ⟨by linarith [hβ₀.1, D.θ_lt_two_pi j], by linarith⟩
              · have h1 : p₀.1 - ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = p₀.1 - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
                rw [h1]; exact heq
            obtain ⟨δ, hδ, hδt, hiff⟩ := hEdgeConst i j hij (fun α => α - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi) t₀ hcont ht₀ hne
            refine ⟨δ, hδ, hδt, fun p h1 h2 => ?_⟩
            have h1_t : |p.1 - p₀.1| < t₀ := lt_of_lt_of_le h1 hδt
            have hwp := hwrap_near t₀ ht₀ ht₀_wrap p.1 h1_t
            have hwp_lt : wrapAngle p.1 < D.θ i := by rw [hwp]; linarith [(abs_lt.mp h1_t).2, hp₀1]
            have hradp : D.radAt i j hij (wrapAngle p.1) = D.edgeR i j hij (p.1 - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi) := by
              simp only [PolarGTDrawing.radAt, le_of_lt hwp_lt, ↓reduceIte]
              rw [hwp]
            have hrad0 : D.radAt i j hij β₀ = D.edgeR i j hij (p₀.1 - (k₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi) := by
              have hb : p₀.1 - (k₀ : ℝ) * (2 * Real.pi) = β₀ := by linarith [hp₀1]
              simp only [PolarGTDrawing.radAt, le_of_lt hlt_i, ↓reduceIte, hb]
            have heq_lt := hiff p h1 h2
            rw [← hradp, ← hrad0] at heq_lt
            exact ⟨fun ⟨_, _, _, h⟩ => ⟨hij, he, Or.inl hlt_i, heq_lt.mp h⟩,
              fun ⟨_, _, _, h⟩ => ⟨hij, he, Or.inl hwp_lt, heq_lt.mpr h⟩⟩
          · push Not at hlt_i
            have hi_lt : D.θ i < β₀ := lt_of_le_of_ne hlt_i (Ne.symm (hhit i))
            by_cases hj_le : D.θ j ≤ β₀
            · have hj_lt : D.θ j < β₀ := lt_of_le_of_ne hj_le (Ne.symm (hhit j))
              have htj : t₀ < β₀ - D.θ j := by rwa [abs_of_neg (by linarith), neg_sub] at hgj
              have hcont : ContinuousOn (fun α => D.edgeR i j hij (α - (k₀ : ℝ) * (2 * Real.pi)))
                  (Set.Icc (p₀.1 - t₀) (p₀.1 + t₀)) := by
                apply (D.edgeR_cont i j hij).comp (continuous_id.sub continuous_const).continuousOn
                intro α hα
                change α - (k₀ : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi)
                exact ⟨by linarith [hα.1, hp₀1, htj], by linarith [hα.2, hp₀1, le_trans ht₀_wrap (min_le_right _ _), D.θ_pos i]⟩
              have hne : p₀.2 ≠ D.edgeR i j hij (p₀.1 - (k₀ : ℝ) * (2 * Real.pi)) := by
                intro heq; apply hnot
                refine ⟨i, j, hij, he, k₀, ?_, heq⟩
                have hb : p₀.1 - (k₀ : ℝ) * (2 * Real.pi) = β₀ := by linarith [hp₀1]
                rw [hb]; exact ⟨hj_le, by linarith [hβ₀.2, D.θ_pos i]⟩
              obtain ⟨δ, hδ, hδt, hiff⟩ := hEdgeConst i j hij (fun α => α - (k₀ : ℝ) * (2 * Real.pi)) t₀ hcont ht₀ hne
              refine ⟨δ, hδ, hδt, fun p h1 h2 => ?_⟩
              have h1_t : |p.1 - p₀.1| < t₀ := lt_of_lt_of_le h1 hδt
              have hwp := hwrap_near t₀ ht₀ ht₀_wrap p.1 h1_t
              have hwp_gt : D.θ j < wrapAngle p.1 := by rw [hwp]; linarith [(abs_lt.mp h1_t).1, hp₀1]
              have hnot_ip : ¬ wrapAngle p.1 ≤ D.θ i := not_le.mpr (lt_trans (D.θ_strictMono hij) hwp_gt)
              have hnot_i0 : ¬ β₀ ≤ D.θ i := not_le.mpr hi_lt
              have hradp : D.radAt i j hij (wrapAngle p.1) = D.edgeR i j hij (p.1 - (k₀ : ℝ) * (2 * Real.pi)) := by
                simp only [PolarGTDrawing.radAt, hnot_ip, ↓reduceIte]
                rw [hwp]
              have hrad0 : D.radAt i j hij β₀ = D.edgeR i j hij (p₀.1 - (k₀ : ℝ) * (2 * Real.pi)) := by
                have hb : p₀.1 - (k₀ : ℝ) * (2 * Real.pi) = β₀ := by linarith [hp₀1]
                simp only [PolarGTDrawing.radAt, hnot_i0, ↓reduceIte, hb]
              have heq_lt := hiff p h1 h2
              rw [← hradp, ← hrad0] at heq_lt
              exact ⟨fun ⟨_, _, _, h⟩ => ⟨hij, he, Or.inr hj_le, heq_lt.mp h⟩,
                fun ⟨_, _, _, h⟩ => ⟨hij, he, Or.inr (le_of_lt hwp_gt), heq_lt.mpr h⟩⟩
            · push Not at hj_le
              have hti : t₀ < β₀ - D.θ i := by rwa [abs_of_neg (by linarith), neg_sub] at hgi
              have htj : t₀ < D.θ j - β₀ := by rwa [abs_of_pos (by linarith)] at hgj
              refine ⟨t₀, ht₀, le_rfl, fun p h1 _ => ?_⟩
              have hwp := hwrap_near t₀ ht₀ ht₀_wrap p.1 h1
              have hnotp : ¬ D.edgeActiveHO i j (wrapAngle p.1) := by
                rintro (h | h) <;> rw [hwp] at h <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, hp₀1]
              have hnot0 : ¬ D.edgeActiveHO i j β₀ := by rintro (h | h) <;> linarith
              exact ⟨fun ⟨_, _, ha, _⟩ => absurd ha hnotp, fun ⟨_, _, ha, _⟩ => absurd ha hnot0⟩
        · exact ⟨t₀, ht₀, le_rfl, fun _ _ _ =>
            ⟨fun ⟨h, he, _⟩ => absurd ⟨h, he⟩ hmem, fun ⟨h, he, _⟩ => absurd ⟨h, he⟩ hmem⟩⟩
      choose δf hδf using hper
      obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n × Fin n)) δf
        (fun ij _ => (hδf ij).1)
      refine ⟨δ, hδ, fun p h1 h2 => ?_⟩
      simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount]
      have hfilt : @Finset.filter (Fin n × Fin n)
          (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
            p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) (Classical.decPred _) Finset.univ =
          @Finset.filter (Fin n × Fin n)
          (fun ij => ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p₀.1) ∧
            p₀.2 < D.radAt ij.1 ij.2 h (wrapAngle p₀.1)) (Classical.decPred _) Finset.univ := by
        ext ij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hδf ij).2.2 p (lt_of_lt_of_le h1 (hδle ij (Finset.mem_univ ij)))
          (lt_of_lt_of_le h2 (hδle ij (Finset.mem_univ ij)))
      rw [hfilt]

/-- Along any continuous path `γ : [0, 1] → ℝ × ℝ` avoiding an Eulerian subgraph `Γ`,
    `edgeSetAboveParity D Γ (γ t)` is constant. -/
lemma PolarGTDrawing.eulerian_aboveParity_path_const {n : ℕ} (D : PolarGTDrawing n)
    (Γ : Finset (Sym2 (Fin n))) (hEuler : ∀ v : Fin n, Even (edgeDegree Γ v))
    {γ : ℝ → ℝ × ℝ} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet Γ (γ t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, D.edgeSetAboveParity Γ (γ t) = D.edgeSetAboveParity Γ (γ 0) := by
  apply locally_const_Icc
  intro t ht
  obtain ⟨ε, hε, hnear_p⟩ := D.eulerian_aboveParity_locally_const_at Γ hEuler (γ t) (havoid t ht)
  have hca := hcont t ht
  rw [Metric.continuousWithinAt_iff] at hca
  obtain ⟨δ, hδ, hnear_t⟩ := hca ε hε
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have hdist : dist (γ s) (γ t) < ε := hnear_t hs (by rwa [Real.dist_eq])
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  exact hnear_p (γ s) hdist.1 hdist.2

/-- A triangle `{s(a, b), s(a, c), s(b, c)}` (`a < b < c`) is Eulerian (degrees 2 or 0). -/
lemma triangle_eulerian {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    ∀ v : Fin n, Even (edgeDegree ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) v) := by
  intro v
  have hne_ab : a ≠ b := ne_of_lt hab
  have hne_ac : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have hne_bc : b ≠ c := ne_of_lt hbc
  unfold edgeDegree
  by_cases hva : v = a
  · rw [hva]
    have hset : Finset.univ.filter (fun u : Fin n => u ≠ a ∧ s(a, u) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n)))) = {b, c} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, true_and]
      constructor
      · rintro ⟨_, (hu | ⟨h1, _⟩) | (hu | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)⟩
        · exact Or.inl hu
        · exact absurd h1 hne_ab
        · exact Or.inr hu
        · exact absurd h1 hne_ac
        · exact absurd h1 hne_ab
        · exact absurd h1 hne_ac
      · rintro (rfl | rfl)
        · exact ⟨hne_ab.symm, Or.inl (Or.inl rfl)⟩
        · exact ⟨hne_ac.symm, Or.inr (Or.inl (Or.inl rfl))⟩
    rw [hset, Finset.card_pair hne_bc]; exact ⟨1, rfl⟩
  · by_cases hvb : v = b
    · rw [hvb]
      have hset : Finset.univ.filter (fun u : Fin n => u ≠ b ∧ s(b, u) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n)))) = {a, c} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, true_and]
        constructor
        · rintro ⟨_, (⟨h1, _⟩ | hu) | (⟨h1, _⟩ | ⟨h1, _⟩) | (hu | ⟨h1, _⟩)⟩
          · exact absurd h1 hne_ab.symm
          · exact Or.inl hu
          · exact absurd h1 hne_ab.symm
          · exact absurd h1 hne_bc
          · exact Or.inr hu
          · exact absurd h1 hne_bc
        · rintro (rfl | rfl)
          · exact ⟨hne_ab, Or.inl (Or.inr rfl)⟩
          · exact ⟨hne_bc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      rw [hset, Finset.card_pair hne_ac]; exact ⟨1, rfl⟩
    · by_cases hvc : v = c
      · rw [hvc]
        have hset : Finset.univ.filter (fun u : Fin n => u ≠ c ∧ s(c, u) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n)))) = {a, b} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, true_and]
          constructor
          · rintro ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | hu) | (⟨h1, _⟩ | hu)⟩
            · exact absurd h1 hne_ac.symm
            · exact absurd h1 hne_bc.symm
            · exact absurd h1 hne_ac.symm
            · exact Or.inl hu
            · exact absurd h1 hne_bc.symm
            · exact Or.inr hu
          · rintro (rfl | rfl)
            · exact ⟨hne_ac, Or.inr (Or.inl (Or.inr rfl))⟩
            · exact ⟨hne_bc, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [hset, Finset.card_pair hne_ab]; exact ⟨1, rfl⟩
      · have hset : Finset.univ.filter (fun u : Fin n => u ≠ v ∧ s(v, u) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n)))) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hu
          rcases hu.2 with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) <;>
            first | exact hva h1 | exact hvb h1 | exact hvc h1
        rw [hset, Finset.card_empty]; exact ⟨0, rfl⟩

/-- Triangle above-parity on `InPoleRegion .origin` is `true` and on `InPoleRegion .infinity` is `false`. -/
lemma PolarGTDrawing.triangle_aboveParity_pole {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) (p : ℝ × ℝ) :
    (D.InPoleRegion .origin p →
      D.edgeSetAboveParity ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) p = true) ∧
    (D.InPoleRegion .infinity p →
      D.edgeSetAboveParity ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) p = false) := by
  classical
  have hac := lt_trans hab hbc
  have hθab := D.θ_strictMono hab
  have hθbc := D.θ_strictMono hbc
  let T : Finset (Sym2 (Fin n)) := {s(a, b), s(a, c), s(b, c)}
  have hmemT : ∀ (i j : Fin n), i < j → (s(i, j) ∈ T ↔ (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)) := by
    intro i j hij
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
      · exact Or.inl ⟨h1, h2⟩
      · rw [h1, h2] at hij; exact absurd (lt_trans hij hab) (lt_irrefl _)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rw [h1, h2] at hij; exact absurd (lt_trans hij hac) (lt_irrefl _)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · rw [h1, h2] at hij; exact absurd (lt_trans hij hbc) (lt_irrefl _)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]
  have hrad_in : ∀ (i j : Fin n) (h : i < j) (α : ℝ), α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      D.edgeActiveHO i j α →
      ∃ t ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi), D.radAt i j h α = D.edgeR i j h t := by
    intro i j h α hα hact
    by_cases hle : α ≤ D.θ i
    · exact ⟨α + 2 * Real.pi, ⟨by linarith [hα.1, D.θ_lt_two_pi j], by linarith⟩, by simp [PolarGTDrawing.radAt, hle]⟩
    · have hj : D.θ j ≤ α := hact.resolve_left (fun hlt => hle (le_of_lt hlt))
      exact ⟨α, ⟨hj, by linarith [hα.2, D.θ_pos i]⟩, by simp [PolarGTDrawing.radAt, hle]⟩
  constructor
  · intro horig
    simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount, beq_iff_eq]
    let α := wrapAngle p.1
    have hα := wrapAngle_mem_Ico p.1
    have hlt_all : ∀ (i j : Fin n) (h : i < j), D.edgeActiveHO i j α → p.2 < D.radAt i j h α := by
      intro i j h hact
      obtain ⟨t, ht, hrt⟩ := hrad_in i j h α hα hact
      rw [hrt]; exact horig.2.2 i j h t ht
    by_cases h1 : α < D.θ a ∨ D.θ c ≤ α
    · -- All 3 edges active! Card = 3
      have hset : @Finset.filter (Fin n × Fin n) (fun ij =>
          ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧
            p.2 < D.radAt ij.1 ij.2 h α) (Classical.decPred _) Finset.univ = {(a, b), (a, c), (b, c)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hij, he, _, _⟩; exact (hmemT i j hij).mp he
        · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩)
          · rw [hi, hj]
            have ha : D.edgeActiveHO a b α := h1.elim Or.inl (fun hc => Or.inr (le_trans (le_of_lt hθbc) hc))
            exact ⟨hab, (hmemT a b hab).mpr (Or.inl ⟨rfl, rfl⟩), ha, hlt_all a b hab ha⟩
          · rw [hi, hj]
            exact ⟨hac, (hmemT a c hac).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h1, hlt_all a c hac h1⟩
          · rw [hi, hj]
            have ha : D.edgeActiveHO b c α := h1.elim (fun h => Or.inl (lt_trans h hθab)) Or.inr
            exact ⟨hbc, (hmemT b c hbc).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ha, hlt_all b c hbc ha⟩
      have hcard3 : ({(a, b), (a, c), (b, c)} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt hbc]),
          Finset.card_pair (by simp [ne_of_lt hab])]
      change (@Finset.filter (Fin n × Fin n) (fun ij =>
          ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧
            p.2 < D.radAt ij.1 ij.2 h α) (Classical.decPred _) Finset.univ).card % 2 = 1
      rw [hset, hcard3]
    · push Not at h1
      by_cases h2 : α < D.θ b
      · -- Only bc active! Card = 1
        have hset : @Finset.filter (Fin n × Fin n) (fun ij =>
            ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧
              p.2 < D.radAt ij.1 ij.2 h α) (Classical.decPred _) Finset.univ = {(b, c)} := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hij, he, hact, _⟩
            rcases (hmemT i j hij).mp he with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
            · rw [hi, hj] at hact; exfalso; rcases hact with h | h <;> linarith
            · rw [hi, hj] at hact; exfalso; rcases hact with h | h <;> linarith
            · exact ⟨hi, hj⟩
          · rintro ⟨hi, hj⟩
            rw [hi, hj]
            exact ⟨hbc, (hmemT b c hbc).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl h2, hlt_all b c hbc (Or.inl h2)⟩
        change (@Finset.filter (Fin n × Fin n) (fun ij =>
            ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧
              p.2 < D.radAt ij.1 ij.2 h α) (Classical.decPred _) Finset.univ).card % 2 = 1
        rw [hset, Finset.card_singleton]
      · -- Only ab active! Card = 1
        push Not at h2
        have hset : @Finset.filter (Fin n × Fin n) (fun ij =>
            ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧
              p.2 < D.radAt ij.1 ij.2 h α) (Classical.decPred _) Finset.univ = {(a, b)} := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hij, he, hact, _⟩
            rcases (hmemT i j hij).mp he with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
            · exact ⟨hi, hj⟩
            · rw [hi, hj] at hact; exfalso; rcases hact with h | h <;> linarith
            · rw [hi, hj] at hact; exfalso; rcases hact with h | h <;> linarith
          · rintro ⟨hi, hj⟩
            rw [hi, hj]
            exact ⟨hab, (hmemT a b hab).mpr (Or.inl ⟨rfl, rfl⟩), Or.inr h2, hlt_all a b hab (Or.inr h2)⟩
        change (@Finset.filter (Fin n × Fin n) (fun ij =>
            ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧
              p.2 < D.radAt ij.1 ij.2 h α) (Classical.decPred _) Finset.univ).card % 2 = 1
        rw [hset, Finset.card_singleton]
  · intro hinf
    simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount, beq_eq_false_iff_ne]
    have hempty : @Finset.filter (Fin n × Fin n) (fun ij =>
        ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
          p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) (Classical.decPred _) Finset.univ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases h with ⟨hij, _, hact, hlt⟩
      obtain ⟨t, ht, hrt⟩ := hrad_in i j hij (wrapAngle p.1) (wrapAngle_mem_Ico p.1) hact
      rw [hrt] at hlt
      exact lt_asymm hlt (hinf.2 i j hij t ht)
    change (@Finset.filter (Fin n × Fin n) (fun ij =>
        ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 (wrapAngle p.1) ∧
          p.2 < D.radAt ij.1 ij.2 h (wrapAngle p.1)) (Classical.decPred _) Finset.univ).card % 2 ≠ 1
    rw [hempty, Finset.card_empty]
    decide

/-- Every triangle `{a, b, c}` (`a < b < c`) separates `.origin` from `.infinity`. -/
theorem PolarGTDrawing.triangle_separates_poles {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    D.TriangleSeparatesPoles a b c := by
  intro γ hcont _ h0 h1
  by_contra hno
  push Not at hno
  have hconst := D.eulerian_aboveParity_path_const {s(a, b), s(a, c), s(b, c)}
    (triangle_eulerian hab hbc) hcont hno 1 ⟨zero_le_one, le_rfl⟩
  rw [(D.triangle_aboveParity_pole hab hbc (γ 0)).1 h0,
      (D.triangle_aboveParity_pole hab hbc (γ 1)).2 h1] at hconst
  exact Bool.false_ne_true hconst

/-! ## 7. Lower-Envelope Vertex Induction and Pole-Cell Incidence -/

/-- A vertex `k : Fin n` lies on the lower envelope of `D` iff every non-incident edge passing
    across ray `θ k` lies strictly above `r k`. -/
def PolarGTDrawing.IsLowerEnvVertex {n : ℕ} (D : PolarGTDrawing n) (k : Fin n) : Prop :=
  (∀ (i j : Fin n) (hki : k < i) (hij : i < j), D.triOrient k i j hki hij = true) ∧
  (∀ (i j : Fin n) (hij : i < j) (hjk : j < k), D.triOrient i j k hij hjk = false)

/-- Five-tuple combinatorics needed for the 3-candidate lower-envelope induction:
    if `s(0,1,2) = false` and `s(2,3,4) = false`, then `s(0,1,4) = s(0,2,4) = s(0,3,4) = false`. -/
private lemma five_mask_lower_env_step_grid :
    ∀ a b : Fin 32,
      let m : Fin 1024 := ⟨a.1 * 32 + b.1, by omega⟩
      maskQuadValid5 m = true → maskNotForbidden m = true →
      bitOf m 0 = false → bitOf m 9 = false →
      bitOf m 2 = false ∧ bitOf m 4 = false ∧ bitOf m 5 = false := by
  decide

private lemma five_mask_lower_env_step :
    ∀ m : Fin 1024, maskQuadValid5 m = true → maskNotForbidden m = true →
      bitOf m 0 = false → bitOf m 9 = false →
      bitOf m 2 = false ∧ bitOf m 4 = false ∧ bitOf m 5 = false := by
  intro m hq hn h0 h9
  have h := five_mask_lower_env_step_grid ⟨m.1 / 32, by omega⟩ ⟨m.1 % 32, by omega⟩
  have hm : (⟨(m.1 / 32) * 32 + m.1 % 32, by omega⟩ : Fin 1024) = m :=
    Fin.ext (by dsimp only; omega)
  rw [hm] at h
  exact h hq hn h0 h9

/-- Purely combinatorial 3-candidate induction `{k, m, k - 1}` proving every `PolarGTDrawing n`
    (`n ≥ 3`) admits a lower-envelope vertex. -/
lemma PolarGTDrawing.exists_lowerEnvVertex {n : ℕ} (hn : 3 ≤ n) (D : PolarGTDrawing n) :
    ∃ k : Fin n, D.IsLowerEnvVertex k := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m < 3
    · have hm2 : m = 2 := by omega
      subst hm2
      cases hs : D.triOrient 0 1 2 (by decide) (by decide)
      · refine ⟨2, fun i j h2i hij => by
            have h1 : 2 < i.1 := h2i; have h2 : i.1 < j.1 := hij; have h3 := j.2; omega,
          fun i j hij hj2 => ?_⟩
        have h01 : i = 0 ∧ j = 1 := by
          have hi : i.1 < j.1 := hij; have hj : j.1 < 2 := hj2
          exact ⟨Fin.ext (show i.1 = 0 by omega), Fin.ext (show j.1 = 1 by omega)⟩
        rcases h01 with ⟨rfl, rfl⟩; exact hs
      · refine ⟨0, fun i j h0i hij => ?_, fun i j _ hj0 => by
            have h1 : j.1 < 0 := hj0; omega⟩
        have h12 : i = 1 ∧ j = 2 := by
          have hi : 0 < i.1 := h0i; have hj : i.1 < j.1 := hij; have hj' := j.2
          exact ⟨Fin.ext (show i.1 = 1 by omega), Fin.ext (show j.1 = 2 by omega)⟩
        rcases h12 with ⟨rfl, rfl⟩; exact hs
    · push Not at hm3
      -- Apply IH to D.deleteVertex (Fin.last m)!
      let D' := D.deleteVertex (Fin.last m)
      have hcast : ∀ i : Fin m, (Fin.last m).succAbove i = Fin.castSucc i :=
        fun i => congr_fun Fin.succAbove_last i
      have htri_del : ∀ (a b c : Fin m) (hab : a < b) (hbc : b < c),
          D'.triOrient a b c hab hbc = D.triOrient (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc c) hab hbc := by
        intro a b c hab hbc
        simp only [PolarGTDrawing.triOrient, D', PolarGTDrawing.deleteVertex, hcast]
      obtain ⟨k0, hk0⟩ := ih hm3 D'
      let k : Fin (m + 1) := Fin.castSucc k0
      let top : Fin (m + 1) := Fin.last m
      have hkl : k < top := Fin.castSucc_lt_last k0
      have hk_hi : ∀ (i j : Fin (m + 1)) (hki : k < i) (hij : i < j), j < top →
          D.triOrient k i j hki hij = true := by
        intro i j hki hij hjtop
        have hi_lt : i.1 < m := lt_trans hij hjtop
        have hj_lt : j.1 < m := hjtop
        have h := hk0.1 ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hki hij
        rw [htri_del] at h
        convert h using 2 <;> exact Fin.ext rfl
      have hk_lo : ∀ (i j : Fin (m + 1)) (hij : i < j) (hjk : j < k),
          D.triOrient i j k hij hjk = false := by
        intro i j hij hjk
        have hi_lt : i.1 < m := lt_trans (lt_trans hij hjk) hkl
        have hj_lt : j.1 < m := lt_trans hjk hkl
        have h := hk0.2 ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hij hjk
        rw [htri_del] at h
        convert h using 2 <;> exact Fin.ext rfl
      -- Helper: apply five_mask_lower_env_step to any 5 vertices a < b < c < d < e
      have hfive_step : ∀ (v0 v1 v2 v3 v4 : Fin (m + 1))
          (h01 : v0 < v1) (h12 : v1 < v2) (h23 : v2 < v3) (h34 : v3 < v4),
          D.triOrient v0 v1 v2 h01 h12 = false →
          D.triOrient v2 v3 v4 h23 h34 = false →
          D.triOrient v0 v1 v4 h01 (lt_trans h12 (lt_trans h23 h34)) = false ∧
          D.triOrient v0 v2 v4 (lt_trans h01 h12) (lt_trans h23 h34) = false ∧
          D.triOrient v0 v3 v4 (lt_trans h01 (lt_trans h12 h23)) h34 = false := by
        intro v0 v1 v2 v3 v4 h01 h12 h23 h34 hs0 hs9
        let b0 := D.triOrient v0 v1 v2 h01 h12
        let b1 := D.triOrient v0 v1 v3 h01 (lt_trans h12 h23)
        let b2 := D.triOrient v0 v1 v4 h01 (lt_trans h12 (lt_trans h23 h34))
        let b3 := D.triOrient v0 v2 v3 (lt_trans h01 h12) h23
        let b4 := D.triOrient v0 v2 v4 (lt_trans h01 h12) (lt_trans h23 h34)
        let b5 := D.triOrient v0 v3 v4 (lt_trans h01 (lt_trans h12 h23)) h34
        let b6 := D.triOrient v1 v2 v3 h12 h23
        let b7 := D.triOrient v1 v2 v4 h12 (lt_trans h23 h34)
        let b8 := D.triOrient v1 v3 v4 (lt_trans h12 h23) h34
        let b9 := D.triOrient v2 v3 v4 h23 h34
        let mask := bools10ToMask b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
        obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ :=
          bitOf_bools10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
        have hqv : maskQuadValid5 mask = true := by
          simp only [maskQuadValid5, mask, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, Bool.and_eq_true]
          exact ⟨⟨⟨⟨(D.four_vertex_class h01 h12 h23).1, (D.four_vertex_class h01 h12 (lt_trans h23 h34)).1⟩,
            (D.four_vertex_class h01 (lt_trans h12 h23) h34).1⟩,
            (D.four_vertex_class (lt_trans h01 h12) h23 h34).1⟩,
            (D.four_vertex_class h12 h23 h34).1⟩
        have hnf : maskNotForbidden mask = true := by
          simp only [maskNotForbidden, mask, hb0, hb1, hb8, hb9, Bool.and_eq_true, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq]
          refine ⟨?_, ?_⟩
          · intro h
            simp only [beq_iff_eq] at h
            exact D.no_forbidden_five_false h01 h12 h23 h34 h.1.1.1 h.1.1.2 h.1.2 h.2
          · intro h
            simp only [beq_iff_eq] at h
            exact D.no_forbidden_five_true h01 h12 h23 h34 h.1.1.1 h.1.1.2 h.1.2 h.2
        have hres := five_mask_lower_env_step mask hqv hnf (hb0.trans hs0) (hb9.trans hs9)
        rw [hb2, hb4, hb5] at hres
        exact hres
      -- Case 1: k still works on {0..m}
      by_cases hcase1 : ∀ (b : Fin (m + 1)) (hkb : k < b) (hbt : b < top),
          D.triOrient k b top hkb hbt = true
      · refine ⟨k, fun i j hki hij => ?_, hk_lo⟩
        by_cases hjtop : j = top
        · subst hjtop; exact hcase1 i hki hij
        · exact hk_hi i j hki hij (lt_of_le_of_ne (Fin.le_last j) hjtop)
      · -- Case 2: ∃ b0 with k < b0 < top and s(k, b0, top) = false
        push Not at hcase1
        obtain ⟨b0, hkb0, hb0t, hkb0_f⟩ := hcase1
        have hkb0_f' : D.triOrient k b0 top hkb0 hb0t = false := Bool.eq_false_iff.mpr hkb0_f
        -- Star 1: ∀ k ≤ i < j < top, s(i, j, top) = false
        have hstar1_k : ∀ (b : Fin (m + 1)) (hkb : k < b) (hbt : b < top),
            D.triOrient k b top hkb hbt = false := by
          intro b hkb hbt
          rcases lt_trichotomy b b0 with hlt | rfl | hgt
          · have hq := (D.four_vertex_class hkb hlt hb0t).1
            rw [hk_hi b b0 hkb hlt hb0t, hkb0_f'] at hq
            revert hq; cases D.triOrient k b top hkb hbt <;> cases D.triOrient b b0 top hlt hb0t <;> decide
          · exact hkb0_f'
          · have hq := (D.four_vertex_class hkb0 hgt hbt).1
            rw [hk_hi b0 b hkb0 hgt hbt, hkb0_f'] at hq
            revert hq; cases D.triOrient k b top hkb hbt <;> cases D.triOrient b0 b top hgt hbt <;> decide
        have hstar1 : ∀ (i j : Fin (m + 1)) (hki : k ≤ i) (hij : i < j) (hjt : j < top),
            D.triOrient i j top hij hjt = false := by
          intro i j hki hij hjt
          rcases eq_or_lt_of_le hki with rfl | hlt
          · exact hstar1_k j hij hjt
          · have hq := (D.four_vertex_class hlt hij hjt).1
            rw [hk_hi i j hlt hij hjt, hstar1_k i hlt (lt_trans hij hjt), hstar1_k j (lt_trans hlt hij) hjt] at hq
            revert hq; cases D.triOrient i j top hij hjt <;> decide
        -- Subcase 2a: top itself is lower-env
        by_cases hcase2a : ∀ (i j : Fin (m + 1)) (hij : i < j) (hjt : j < top),
            D.triOrient i j top hij hjt = false
        · exact ⟨top, fun i _ hti _ => absurd hti (not_lt.mpr (Fin.le_last i)), hcase2a⟩
        · -- Subcase 2b: ∃ i0 < j0 < top with s(i0, j0, top) = true -> k' = k - 1 works!
          push Not at hcase2a
          obtain ⟨i0, j0, hi0j0, hj0t, hi0j0_t⟩ := hcase2a
          have hi0j0_t' : D.triOrient i0 j0 top hi0j0 hj0t = true := by
            cases h : D.triOrient i0 j0 top hi0j0 hj0t
            · exact absurd h hi0j0_t
            · rfl
          have hi0_lt_k : i0 < k := by
            by_contra hge; push Not at hge
            exact Bool.false_ne_true ((hstar1 i0 j0 hge hi0j0 hj0t).symm.trans hi0j0_t')
          have hk_pos : 0 < k.1 := Nat.lt_of_le_of_lt (Nat.zero_le i0.1) hi0_lt_k
          let k' : Fin (m + 1) := ⟨k.1 - 1, by omega⟩
          have hk'k : k' < k := Fin.lt_def.mpr (by dsimp [k']; omega)
          -- No vertex a < k' can have s(a, x, top) = true for any a < x < top!
          have hlt_k'_false : ∀ (a x : Fin (m + 1)) (hax : a < x) (hxt : x < top),
              a < k' → D.triOrient a x top hax hxt = false := by
            intro a x hax hxt hak'
            rcases lt_trichotomy x k with hxk | rfl | hkx
            · exact (hfive_step a x k b0 top hax hxk hkb0 hb0t (hk_lo a x hax hxk) hkb0_f').1
            · exact (hfive_step a k' k b0 top hak' hk'k hkb0 hb0t (hk_lo a k' hak' hk'k) hkb0_f').2.1
            · exact (hfive_step a k' k x top hak' hk'k hkx hxt (hk_lo a k' hak' hk'k)
                (hstar1_k x hkx hxt)).2.2
          -- Therefore i0 = k'!
          have hi0_eq : i0 = k' := by
            by_contra hne
            have hlt : i0 < k' := by
              have h1 : i0.1 < k.1 := hi0_lt_k
              have h2 : i0.1 ≠ k.1 - 1 := fun h => hne (Fin.ext h)
              exact Fin.lt_def.mpr (by dsimp [k']; omega)
            exact Bool.false_ne_true ((hlt_k'_false i0 j0 hi0j0 hj0t hlt).symm.trans hi0j0_t')
          have hk'j0 : k' < j0 := hi0_eq ▸ hi0j0
          have hk'j0_t' : D.triOrient k' j0 top hk'j0 hj0t = true := by
            have htr : ∀ (x : Fin (m + 1)) (hxj : x < j0), x = k' →
                D.triOrient x j0 top hxj hj0t = true → D.triOrient k' j0 top hk'j0 hj0t = true := by
              rintro x hxj rfl h; exact h
            exact htr i0 hi0j0 hi0_eq hi0j0_t'
          -- Since k' < j0 < top and k' = k - 1, we have k ≤ j0 < top!
          have hkj0 : k ≤ j0 := by
            have h1 : k'.1 < j0.1 := hk'j0
            simp only [k'] at h1; exact Fin.le_def.mpr (by omega)
          -- Claim B1: s(k', k, top) = true
          have hk'kt : D.triOrient k' k top hk'k hkl = true := by
            rcases eq_or_lt_of_le hkj0 with rfl | hkj0_lt
            · exact hk'j0_t'
            · have hq := (D.four_vertex_class hk'k hkj0_lt hj0t).1
              rw [hk'j0_t', hstar1_k j0 hkj0_lt hj0t] at hq
              revert hq; cases D.triOrient k' k j0 hk'k hkj0_lt <;> cases D.triOrient k' k top hk'k hkl <;> decide
          -- Claim B2: ∀ k < c < top, s(k', k, c) = true ∧ s(k', c, top) = true
          have hk'kc : ∀ (c : Fin (m + 1)) (hkc : k < c) (hct : c < top),
              D.triOrient k' k c hk'k hkc = true ∧ D.triOrient k' c top (lt_trans hk'k hkc) hct = true := by
            intro c hkc hct
            have hq := (D.four_vertex_class hk'k hkc hct).1
            rw [hk'kt, hstar1_k c hkc hct] at hq
            revert hq; cases D.triOrient k' k c hk'k hkc <;> cases D.triOrient k' c top (lt_trans hk'k hkc) hct <;> decide
          -- Claim B: ∀ k' < c < d ≤ top, s(k', c, d) = true
          have hclaimB : ∀ (c d : Fin (m + 1)) (hk'c : k' < c) (hcd : c < d),
              D.triOrient k' c d hk'c hcd = true := by
            intro c d hk'c hcd
            have hkc_le : k ≤ c := by
              have h1 : k'.1 < c.1 := hk'c; simp only [k'] at h1; exact Fin.le_def.mpr (by omega)
            rcases eq_or_lt_of_le hkc_le with rfl | hkc_lt
            · by_cases hdt : d = top
              · subst hdt; exact hk'kt
              · exact (hk'kc d hcd (lt_of_le_of_ne (Fin.le_last d) hdt)).1
            · by_cases hdt : d = top
              · subst hdt; exact (hk'kc c hkc_lt hcd).2
              · have hdt_lt : d < top := lt_of_le_of_ne (Fin.le_last d) hdt
                have hq := (D.four_vertex_class hk'c hcd hdt_lt).1
                rw [(hk'kc c hkc_lt (lt_trans hcd hdt_lt)).2, (hk'kc d (lt_trans hkc_lt hcd) hdt_lt).2,
                    hstar1 c d (le_of_lt hkc_lt) hcd hdt_lt] at hq
                revert hq; cases D.triOrient k' c d hk'c hcd <;> decide
          -- Claim A: ∀ a < b < k', s(a, b, k') = false (via second forbidden 5-tuple on (a, b, k', k, top)!)
          have hclaimA : ∀ (a b : Fin (m + 1)) (hab : a < b) (hbk' : b < k'),
              D.triOrient a b k' hab hbk' = false := by
            intro a b hab hbk'
            cases h : D.triOrient a b k' hab hbk'
            · rfl
            · exfalso
              have ha_k' : a < k' := lt_trans hab hbk'
              exact D.no_forbidden_five_true hab hbk' hk'k hkl h
                (hk_lo a b hab (lt_trans hbk' hk'k))
                (hlt_k'_false b k (lt_trans hbk' hk'k) hkl hbk')
                hk'kt
          exact ⟨k', hclaimB, hclaimA⟩

/-- Every `PolarGTDrawing n` (`n ≥ 1`) admits a strictly positive point in `InPoleRegion .origin`. -/
lemma PolarGTDrawing.exists_inPoleRegion_origin {n : ℕ} (D : PolarGTDrawing n) (α : ℝ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ D.InPoleRegion .origin (α, ρ₀) := by
  classical
  have hEdgeMin : ∀ ij : Fin n × Fin n, ∃ m : ℝ, 0 < m ∧
      ∀ (h : ij.1 < ij.2) (t : ℝ), t ∈ Set.Icc (D.θ ij.2) (D.θ ij.1 + 2 * Real.pi) →
        m ≤ D.edgeR ij.1 ij.2 h t := by
    intro ⟨i, j⟩
    by_cases h : i < j
    · have hne : (Set.Icc (D.θ j) (D.θ i + 2 * Real.pi)).Nonempty :=
        ⟨D.θ j, le_rfl, by linarith [D.θ_pos i, D.θ_lt_two_pi j]⟩
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (D.edgeR_cont i j h)
      exact ⟨D.edgeR i j h t₀, D.edgeR_pos i j h t₀ ht₀, fun _ t ht => hmin ht⟩
    · exact ⟨1, zero_lt_one, fun h' => absurd h' h⟩
  choose eMin heMin using hEdgeMin
  obtain ⟨mV, hmV, hmV_le⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n)) D.r (fun i _ => D.r_pos i)
  obtain ⟨mE, hmE, hmE_le⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n × Fin n)) eMin
    (fun ij _ => (heMin ij).1)
  let ρ₀ := min mV mE / 2
  have hρ₀ : 0 < ρ₀ := half_pos (lt_min hmV hmE)
  refine ⟨ρ₀, hρ₀, hρ₀, fun v => ?_, fun i j h t ht => ?_⟩
  · exact lt_of_lt_of_le (half_lt_self (lt_min hmV hmE)) (le_trans (min_le_left _ _) (hmV_le v (Finset.mem_univ _)))
  · exact lt_of_lt_of_le (half_lt_self (lt_min hmV hmE))
      (le_trans (min_le_right _ _) (le_trans (hmE_le (i, j) (Finset.mem_univ _)) ((heMin (i, j)).2 h t ht)))

/-- A lower-envelope vertex `k` is directly reachable from `InPoleRegion .origin` along the
    vertical ray `α = D.θ k`. -/
lemma PolarGTDrawing.incidentWithPoleCell_origin_of_lowerEnv {n : ℕ} (D : PolarGTDrawing n)
    {k : Fin n} (hk : D.IsLowerEnvVertex k) :
    D.IncidentWithPoleCell .origin k := by
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_in⟩ := D.exists_inPoleRegion_origin (D.θ k)
  let γ : ℝ → ℝ × ℝ := fun t => (D.θ k, (1 - t) * ρ₀ + t * D.r k)
  have hρ₀_lt : ρ₀ < D.r k := hρ₀_in.2.1 k
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.prodMk continuousOn_const
      (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const))
  · intro t ht
    dsimp only [γ]
    nlinarith [ht.1, ht.2, hρ₀_pos, D.r_pos k]
  · simpa [γ] using hρ₀_in
  · refine ⟨0, ?_, ?_⟩ <;> simp [γ]
  · intro t ht hon
    have hlt_rk : (γ t).2 < D.r k := by dsimp only [γ]; nlinarith [ht.1, ht.2, hρ₀_lt]
    have hwrap_k : wrapAngle (γ t).1 = D.θ k :=
      wrapAngle_eq_self ⟨le_of_lt (D.θ_pos k), D.θ_lt_two_pi k⟩
    rcases hon with ⟨u, hu⟩ | ⟨i, j, hij, he⟩
    · rw [D.onVertex_iff_wrap, hwrap_k] at hu
      have hku : k = u := D.θ_strictMono.injective hu.1
      subst hku; linarith [hu.2]
    · rw [D.onEdge_iff_wrap hij, hwrap_k] at he
      rcases he with ⟨hact, hrad⟩
      by_cases hik : i = k
      · subst hik
        simp [PolarGTDrawing.radAt, D.edgeR_end i j hij] at hrad; linarith
      · by_cases hjk : j = k
        · subst hjk
          have hn : ¬ D.θ j ≤ D.θ i := not_le.mpr (D.θ_strictMono hij)
          simp [PolarGTDrawing.radAt, hn, D.edgeR_start i j hij] at hrad; linarith
        · rcases lt_or_gt_of_ne hik with hlt_i | hgt_i
          · rcases lt_or_gt_of_ne hjk with hlt_j | hgt_j
            · -- i < j < k: triOrient i j k = false => r k < edgeR i j (θ k)
              have hn : ¬ D.θ k ≤ D.θ i := not_le.mpr (D.θ_strictMono hlt_i)
              simp only [PolarGTDrawing.radAt, hn, ↓reduceIte] at hrad
              have hlt' := (D.triangle_order_false hij hlt_j (hk.2 i j hij hlt_j)).2.2.2
              linarith
            · -- i < k < j: NOT active at θ k!
              rcases hact with h | h
              · exact not_lt.mpr h (D.θ_strictMono hlt_i)
              · exact not_lt.mpr h (D.θ_strictMono hgt_j)
          · -- k < i < j: triOrient k i j = true => r k < edgeR i j (θ k + 2π)
            have hle : D.θ k ≤ D.θ i := le_of_lt (D.θ_strictMono hgt_i)
            simp only [PolarGTDrawing.radAt, hle, ↓reduceIte] at hrad
            have hlt' := (D.triOrient_eq_true_iff hgt_i hij).mp (hk.1 i j hgt_i hij)
            linarith

/-- For every `n ≥ 3`, every `PolarGTDrawing n`, and either pole `P`, some vertex is incident
    with the cell of `P`. -/
theorem PolarGTDrawing.exists_incidentWithPoleCell {n : ℕ} (hn : 3 ≤ n)
    (D : PolarGTDrawing n) (P : Pole) :
    ∃ v : Fin n, D.IncidentWithPoleCell P v := by
  cases P with
  | origin =>
    obtain ⟨k, hk⟩ := D.exists_lowerEnvVertex hn
    exact ⟨k, D.incidentWithPoleCell_origin_of_lowerEnv hk⟩
  | infinity =>
    obtain ⟨k, hk⟩ := D.invert.exists_lowerEnvVertex hn
    exact ⟨k, (D.invert_incidentWithPoleCell_origin k).mp
      (D.invert.incidentWithPoleCell_origin_of_lowerEnv hk)⟩

/-- Auxiliary 2: Geometric structure of polar generalized twisted drawings (Inputs 1–2):
    pole-cell vertex incidence, triangle separation of the two poles, unique crossing on every
    4-subset, and `LocallyTwisted5` on every 5-subset (`n ≥ 3`). -/
theorem polar_gt_structure (n : ℕ) (hn : 3 ≤ n) (D : PolarGTDrawing n) :
    (∀ P : Pole, ∃ v : Fin n, D.IncidentWithPoleCell P v) ∧
    (∀ a b c : Fin n, a < b → b < c → D.TriangleSeparatesPoles a b c) ∧
    (∀ a b c d : Fin n, a < b → b < c → c < d →
      (D.crossSystem.crosses s(a, d) s(b, c) ∧ ¬ D.crossSystem.crosses s(a, b) s(c, d) ∧
        ¬ D.crossSystem.crosses s(a, c) s(b, d)) ∨
      (D.crossSystem.crosses s(a, b) s(c, d) ∧ ¬ D.crossSystem.crosses s(a, d) s(b, c) ∧
        ¬ D.crossSystem.crosses s(a, c) s(b, d))) ∧
    LocallyTwisted5 D.crossSystem := by
  refine ⟨fun P => D.exists_incidentWithPoleCell hn P,
    fun a b c hab hbc => D.triangle_separates_poles hab hbc,
    fun a b c d hab hbc hcd => ?_,
    D.locallyTwisted5⟩
  obtain ⟨_, h1, h2, h3⟩ := D.four_vertex_class hab hbc hcd
  by_cases heq : D.triOrient a b c hab hbc = D.triOrient b c d hbc hcd
  · left
    exact ⟨h1.mpr heq, fun hc => h2.mp hc heq, h3⟩
  · right
    exact ⟨h2.mpr heq, fun hc => heq (h1.mp hc), h3⟩

end GeneralizedTwistedDrawings
