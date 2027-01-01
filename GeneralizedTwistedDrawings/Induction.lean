/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.PolarCut
public import GeneralizedTwistedDrawings.UncrossedEdge
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace GeneralizedTwistedDrawings

/-!
# Section 3: Triangle Side Path-Connectedness and Inductive Pole-Triangulation Theorem

Proves `generalized_twisted_pole_triangulation` (Core 1). The triangle side path-connectedness
theorems (`triangle_side_origin_path`, `triangle_side_infinity_path`) are used within this file for
that proof. `EulerBound.lean` uses Core 1 only for attainment of `2n - 3`, and proves that at most
two faces are triangular by its own slab-gap parity argument.
-/

/-! ## 1. Path Combinators and Inversion for `IsPoleTriangularFace` -/

/-- Concatenate two paths `γ₁, γ₂ : [0, 1] → ℝ × ℝ` with `γ₁ 1 = γ₂ 0`. -/
noncomputable def concatPath (γ₁ γ₂ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ (1 : ℝ) / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

lemma concatPath_continuousOn {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h₁ : ContinuousOn γ₁ (Set.Icc 0 1)) (h₂ : ContinuousOn γ₂ (Set.Icc 0 1))
    (hmatch : γ₁ 1 = γ₂ 0) :
    ContinuousOn (concatPath γ₁ γ₂) (Set.Icc 0 1) := by
  have hA : ContinuousOn (concatPath γ₁ γ₂) (Set.Icc 0 ((1 : ℝ) / 2)) := by
    refine ContinuousOn.congr (f := fun t => γ₁ (2 * t)) ?_
      (fun t ht => by simp only [concatPath, ht.2, ↓reduceIte])
    exact h₁.comp (continuousOn_const.mul continuousOn_id) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hB : ContinuousOn (concatPath γ₁ γ₂) (Set.Icc ((1 : ℝ) / 2) 1) := by
    refine ContinuousOn.congr (f := fun t => γ₂ (2 * t - 1)) ?_ ?_
    · exact h₂.comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · intro t ht
      by_cases hle : t ≤ (1 : ℝ) / 2
      · have he : t = (1 : ℝ) / 2 := le_antisymm hle ht.1
        subst he
        have h1 : (2 : ℝ) * ((1 : ℝ) / 2) = 1 := by ring
        have h2 : (2 : ℝ) * ((1 : ℝ) / 2) - 1 = 0 := by ring
        simp only [concatPath, le_rfl, ↓reduceIte]
        rw [h2, h1, hmatch]
      · simp only [concatPath, hle, ↓reduceIte]
  have hu : Set.Icc (0 : ℝ) 1 = Set.Icc 0 ((1 : ℝ) / 2) ∪ Set.Icc ((1 : ℝ) / 2) 1 :=
    (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hu]; exact hA.union_of_isClosed hB isClosed_Icc isClosed_Icc

lemma concatPath_zero (γ₁ γ₂ : ℝ → ℝ × ℝ) : concatPath γ₁ γ₂ 0 = γ₁ 0 := by
  simp [concatPath]

lemma concatPath_one (γ₁ γ₂ : ℝ → ℝ × ℝ) : concatPath γ₁ γ₂ 1 = γ₂ 1 := by
  have hnot : ¬ (1 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
  simp only [concatPath, hnot, ↓reduceIte]
  norm_num

lemma concatPath_forall {γ₁ γ₂ : ℝ → ℝ × ℝ} {P : ℝ × ℝ → Prop}
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, P (γ₁ t)) (h₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, P (γ₂ t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, P (concatPath γ₁ γ₂ t) := by
  intro t ht
  dsimp only [concatPath]
  split_ifs with hle
  · exact h₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
  · exact h₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

/-- Straight segment path between two points `p, q : ℝ × ℝ`. -/
def segPath (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

lemma segPath_continuousOn (p q : ℝ × ℝ) : ContinuousOn (segPath p q) (Set.Icc 0 1) :=
  ContinuousOn.prodMk
    (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const))
    (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const))

lemma segPath_zero (p q : ℝ × ℝ) : segPath p q 0 = p := by simp [segPath]
lemma segPath_one (p q : ℝ × ℝ) : segPath p q 1 = q := by simp [segPath]

/-- Radial inversion swaps `.origin` and `.infinity` in `IsPoleTriangularFace`. -/
lemma PolarGTDrawing.invert_isPoleTriangularFace_origin {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (v w x : Fin n) :
    D.invert.IsPoleTriangularFace .origin E v w x ↔
      D.IsPoleTriangularFace .infinity E v w x := by
  have hinv_onE : ∀ (S : Finset (Sym2 (Fin n))) (p : ℝ × ℝ), 0 < p.2 →
      (D.invert.OnEdgeSet S (p.1, p.2⁻¹) ↔ D.OnEdgeSet S p) := by
    intro S p _
    constructor
    · rintro ⟨i, j, hij, hm, k, hk1, hk2⟩
      exact ⟨i, j, hij, hm, k, hk1, inv_injective hk2⟩
    · rintro ⟨i, j, hij, hm, k, hk1, hk2⟩
      exact ⟨i, j, hij, hm, k, hk1, congr_arg Inv.inv hk2⟩
  have hinv_onV : ∀ (u : Fin n) (p : ℝ × ℝ),
      (D.invert.OnVertex u (p.1, p.2⁻¹) ↔ D.OnVertex u p) := by
    intro u p
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨k, h1, inv_injective h2⟩
    · rintro ⟨k, h1, h2⟩; exact ⟨k, h1, congr_arg Inv.inv h2⟩
  have hinv_pole : ∀ p : ℝ × ℝ, 0 < p.2 →
      (D.invert.InPoleRegion .origin (p.1, p.2⁻¹) ↔ D.InPoleRegion .infinity p) := by
    intro p hp
    constructor
    · rintro ⟨_, hv, he⟩
      refine ⟨fun u => (inv_lt_inv₀ hp (D.r_pos u)).mp (hv u),
        fun i j hij t ht => (inv_lt_inv₀ hp (D.edgeR_pos i j hij t ht)).mp (he i j hij t ht)⟩
    · rintro ⟨hv, he⟩
      refine ⟨inv_pos.mpr hp, fun u => (inv_lt_inv₀ hp (D.r_pos u)).mpr (hv u),
        fun i j hij t ht => (inv_lt_inv₀ hp (D.edgeR_pos i j hij t ht)).mpr (he i j hij t ht)⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, hsep⟩
    refine ⟨h1, h2, h3, h4, h5, h6, fun p hp γ hcont hpos h0 h1' => ?_⟩
    have hp_pos : 0 < p.2 := h1' ▸ hpos 1 ⟨zero_le_one, le_rfl⟩
    let γ' : ℝ → ℝ × ℝ := fun t => ((γ t).1, ((γ t).2)⁻¹)
    have hcont' : ContinuousOn γ' (Set.Icc 0 1) :=
      ContinuousOn.prodMk (continuous_fst.comp_continuousOn hcont)
        ((continuous_snd.comp_continuousOn hcont).inv₀ (fun t ht => ne_of_gt (hpos t ht)))
    have hp' : D.invert.OnEdgeSet (E \ {s(v, w), s(v, x), s(w, x)}) (p.1, p.2⁻¹) ∨
        ∃ u : Fin n, u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ D.invert.OnVertex u (p.1, p.2⁻¹) := by
      rcases hp with h | ⟨u, u1, u2, u3, hu⟩
      · exact Or.inl ((hinv_onE _ p hp_pos).mpr h)
      · exact Or.inr ⟨u, u1, u2, u3, (hinv_onV u p).mpr hu⟩
    obtain ⟨t, ht, hon⟩ := hsep (p.1, p.2⁻¹) hp' γ' hcont'
      (fun t ht => inv_pos.mpr (hpos t ht))
      ((hinv_pole (γ 0) (hpos 0 ⟨le_rfl, zero_le_one⟩)).mpr h0)
      (by simp [γ', h1'])
    exact ⟨t, ht, (hinv_onE _ (γ t) (hpos t ht)).mp hon⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, hsep⟩
    refine ⟨h1, h2, h3, h4, h5, h6, fun p hp γ hcont hpos h0 h1' => ?_⟩
    have hp_pos : 0 < p.2 := h1' ▸ hpos 1 ⟨zero_le_one, le_rfl⟩
    let γ' : ℝ → ℝ × ℝ := fun t => ((γ t).1, ((γ t).2)⁻¹)
    have hcont' : ContinuousOn γ' (Set.Icc 0 1) :=
      ContinuousOn.prodMk (continuous_fst.comp_continuousOn hcont)
        ((continuous_snd.comp_continuousOn hcont).inv₀ (fun t ht => ne_of_gt (hpos t ht)))
    have hp' : D.OnEdgeSet (E \ {s(v, w), s(v, x), s(w, x)}) (p.1, p.2⁻¹) ∨
        ∃ u : Fin n, u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ D.OnVertex u (p.1, p.2⁻¹) := by
      rcases hp with h | ⟨u, u1, u2, u3, hu⟩
      · left
        exact (hinv_onE (E \ {s(v, w), s(v, x), s(w, x)}) (p.1, p.2⁻¹) (inv_pos.mpr hp_pos)).mp
          (by simpa [inv_inv] using h)
      · right
        exact ⟨u, u1, u2, u3, (hinv_onV u (p.1, p.2⁻¹)).mp (by simpa [inv_inv] using hu)⟩
    have h0' : D.InPoleRegion .infinity (γ' 0) :=
      (hinv_pole (γ' 0) (inv_pos.mpr (hpos 0 ⟨le_rfl, zero_le_one⟩))).mp
        (by simpa [γ', inv_inv] using h0)
    obtain ⟨t, ht, hon⟩ := hsep (p.1, p.2⁻¹) hp' γ' hcont'
      (fun t ht => inv_pos.mpr (hpos t ht)) h0' (by simp [γ', h1'])
    refine ⟨t, ht, ?_⟩
    have hinv := (hinv_onE {s(v, w), s(v, x), s(w, x)} (γ' t) (inv_pos.mpr (hpos t ht))).mpr hon
    simpa [γ', inv_inv] using hinv

/-! ## 2. Explicit 3-Segment Path-Connectedness of `Side_O(T)` and `Side_Z(T)` -/

/-- Helper: any finite edge set `S` is closed in `ℝ × ℝ`, so a point `p ∉ OnEdgeSet S` has a small
    positive box around it avoiding `OnEdgeSet S`. -/
lemma PolarGTDrawing.exists_box_avoiding_edgeSet {n : ℕ} (D : PolarGTDrawing n)
    (S : Finset (Sym2 (Fin n))) (p : ℝ × ℝ) (hnot : ¬ D.OnEdgeSet S p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ × ℝ, |q.1 - p.1| ≤ ε → |q.2 - p.2| ≤ ε → ¬ D.OnEdgeSet S q := by
  classical
  have hper_e : ∀ ij : Fin n × Fin n, ∃ r : ℝ, 0 < r ∧
      ∀ (h : ij.1 < ij.2), s(ij.1, ij.2) ∈ S →
        ∀ q : ℝ × ℝ, |q.1 - p.1| ≤ r → |q.2 - p.2| ≤ r → ¬ D.OnEdge ij.1 ij.2 h q := by
    intro ⟨i, j⟩
    by_cases hm : ∃ h : i < j, s(i, j) ∈ S
    · rcases hm with ⟨hij, hmem⟩
      have hnot_ij : ¬ D.OnEdge i j hij p := fun hon => hnot ⟨i, j, hij, hmem, hon⟩
      let k₀ : ℤ := ⌊p.1 / (2 * Real.pi)⌋
      have hk_range : ∀ (q : ℝ × ℝ) (k : ℤ), |q.1 - p.1| ≤ 1 →
          q.1 - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi) →
          k ∈ ({k₀ - 3, k₀ - 2, k₀ - 1, k₀, k₀ + 1, k₀ + 2, k₀ + 3} : Finset ℤ) := by
        intro q k hq hI
        have hwp := wrapAngle_mem_Ico p.1
        have hp_eq : p.1 = wrapAngle p.1 + (k₀ : ℝ) * (2 * Real.pi) := by simp [wrapAngle, k₀]
        have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have hlo : (k₀ - 3 : ℝ) < (k : ℝ) := by
          have : q.1 - (k : ℝ) * (2 * Real.pi) < 4 * Real.pi := by linarith [hI.2, D.θ_lt_two_pi i]
          nlinarith [(abs_le.mp hq).1, hwp.1, hp_eq]
        have hhi : (k : ℝ) < (k₀ + 3 : ℝ) := by
          have : 0 < q.1 - (k : ℝ) * (2 * Real.pi) := lt_of_lt_of_le (D.θ_pos j) hI.1
          nlinarith [(abs_le.mp hq).2, hwp.2, hp_eq]
        have h1 : k₀ - 3 < k := by exact_mod_cast hlo
        have h2 : k < k₀ + 3 := by exact_mod_cast hhi
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hper_k : ∀ k : ℤ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
          ∀ q : ℝ × ℝ, |q.1 - p.1| ≤ r → |q.2 - p.2| ≤ r →
            ¬ (q.1 - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi) ∧
               q.2 = D.edgeR i j hij (q.1 - (k : ℝ) * (2 * Real.pi))) := by
        intro k
        let S_k : Set (ℝ × ℝ) := (fun s => (s + (k : ℝ) * (2 * Real.pi), D.edgeR i j hij s)) ''
          Set.Icc (D.θ j) (D.θ i + 2 * Real.pi)
        have hcomp : IsCompact S_k :=
          isCompact_Icc.image_of_continuousOn
            (ContinuousOn.prodMk (continuousOn_id.add continuousOn_const) (D.edgeR_cont i j hij))
        have hne : S_k.Nonempty := ⟨(D.θ j + (k : ℝ) * (2 * Real.pi), D.edgeR i j hij (D.θ j)),
          D.θ j, ⟨le_rfl, by linarith [D.θ_pos i, D.θ_lt_two_pi j]⟩, rfl⟩
        have hnot_in : p ∉ S_k := by
          rintro ⟨s, hs, heq⟩
          have h1 : s = p.1 - (k : ℝ) * (2 * Real.pi) := by linarith [(Prod.mk.inj heq).1]
          exact hnot_ij ⟨k, h1 ▸ hs, (Prod.mk.inj heq).2.symm.trans (by rw [h1])⟩
        obtain ⟨q₀, hq₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
        have hd_pos : 0 < dist q₀ p := dist_pos.mpr (fun h => hnot_in (h ▸ hq₀))
        let r := min 1 (dist q₀ p / 2)
        refine ⟨r, lt_min zero_lt_one (half_pos hd_pos), min_le_left _ _, fun q hq1 hq2 ⟨hI, heq⟩ => ?_⟩
        have hq_in : q ∈ S_k := ⟨q.1 - (k : ℝ) * (2 * Real.pi), hI, Prod.ext (by ring) heq.symm⟩
        have hle : dist q₀ p ≤ dist q p := hmin hq_in
        have hdq : dist q p ≤ r := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hq1 hq2
        linarith [min_le_right (1 : ℝ) (dist q₀ p / 2)]
      choose rf hrf using hper_k
      obtain ⟨r, hr, hrle⟩ := exists_pos_le_all
        ({k₀ - 3, k₀ - 2, k₀ - 1, k₀, k₀ + 1, k₀ + 2, k₀ + 3} : Finset ℤ) rf (fun k _ => (hrf k).1)
      refine ⟨min 1 r, lt_min zero_lt_one hr, fun _ _ q hq1 hq2 ⟨k, hI, heq⟩ => ?_⟩
      have hkm := hk_range q k (le_trans hq1 (min_le_left _ _)) hI
      have hle' : min 1 r ≤ rf k := le_trans (min_le_right _ _) (hrle k hkm)
      exact (hrf k).2.2 q (le_trans hq1 hle') (le_trans hq2 hle') ⟨hI, heq⟩
    · exact ⟨1, zero_lt_one, fun h hmem => absurd ⟨h, hmem⟩ hm⟩
  choose rf hrf using hper_e
  obtain ⟨r, hr, hrle⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n × Fin n)) rf (fun ij _ => (hrf ij).1)
  exact ⟨r, hr, fun q hq1 hq2 ⟨i, j, hij, hmem, hon⟩ =>
    (hrf (i, j)).2 hij hmem q (le_trans hq1 (hrle (i, j) (Finset.mem_univ _)))
      (le_trans hq2 (hrle (i, j) (Finset.mem_univ _))) hon⟩

/-- Upper-corridor path in `Side_O(T)` when `triOrient a b c = false` (`bc < ac < ab`), connecting
    `InPoleRegion .origin` to `(t_q, ρ)` with `edgeR a c t_q < ρ < edgeR a b t_q`. -/
private lemma PolarGTDrawing.triangle_side_origin_corridor_false {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (htri : D.triOrient a b c hab hbc = false)
    {α ρ t_q : ℝ} {k_q : ℤ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) (hρ_pos : 0 < ρ)
    (htq_eq : t_q = α + (k_q : ℝ) * (2 * Real.pi))
    (htq_oo : t_q ∈ Set.Ioo (D.θ c) (D.θ a + 2 * Real.pi))
    (hrad_lift : D.radAt a b hab α = D.edgeR a b hab t_q ∧
      D.radAt a c (lt_trans hab hbc) α = D.edgeR a c (lt_trans hab hbc) t_q ∧
      D.radAt b c hbc α = D.edgeR b c hbc t_q)
    (hcorr : D.edgeR a c (lt_trans hab hbc) t_q < ρ ∧ ρ < D.edgeR a b hab t_q) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
      D.InPoleRegion .origin (γ 0) ∧
      γ 1 = (t_q, ρ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ D.OnEdgeSet ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) (γ t) := by
  have hac := lt_trans hab hbc
  have hθab : D.θ a < D.θ b := D.θ_strictMono hab
  have hθbc : D.θ b < D.θ c := D.θ_strictMono hbc
  have hwa : wrapAngle α = α := wrapAngle_eq_self ⟨le_of_lt hα.1, hα.2⟩
  let T : Finset (Sym2 (Fin n)) := {s(a, b), s(a, c), s(b, c)}
  have hmemT : ∀ (i j : Fin n), i < j →
      (s(i, j) ∈ T ↔ (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)) := by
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
  obtain ⟨_, hbc_ac, hac_ab, _⟩ := D.triangle_order_false hab hbc htri
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_0⟩ := D.exists_inPoleRegion_origin 0
  let mid : ℝ → ℝ := fun s => (D.edgeR a c hac s + D.edgeR a b hab s) / 2
  have hmid_lt_ab : ∀ s ∈ Set.Icc (D.θ c) t_q, D.edgeR a c hac s < mid s ∧ mid s < D.edgeR a b hab s := by
    intro s hs
    have h := hac_ab s ⟨hs.1, lt_of_le_of_lt hs.2 htq_oo.2⟩
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_c_pos : 0 < mid (D.θ c) := by
    have := (hmid_lt_ab (D.θ c) ⟨le_rfl, le_of_lt htq_oo.1⟩).1
    have hrc := D.r_pos c; rw [D.edgeR_start a c hac] at this; linarith
  have hca_ab := D.edgeR_cont a b hab (D.θ c) ⟨le_of_lt hθbc, by linarith [D.θ_pos a, D.θ_lt_two_pi c]⟩
  rw [Metric.continuousWithinAt_iff] at hca_ab
  have hgap_c : 0 < D.edgeR a b hab (D.θ c) - mid (D.θ c) :=
    sub_pos.mpr (hmid_lt_ab (D.θ c) ⟨le_rfl, le_of_lt htq_oo.1⟩).2
  obtain ⟨δ_c, hδ_c, hnear_c⟩ := hca_ab ((D.edgeR a b hab (D.θ c) - mid (D.θ c)) / 2) (half_pos hgap_c)
  let η := min (δ_c / 2) ((D.θ c - D.θ b) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_c) (half_pos (sub_pos.mpr hθbc))
  have hη_lt_bc : D.θ b < D.θ c - η := by
    have : η ≤ (D.θ c - D.θ b) / 2 := min_le_right _ _; linarith
  have hab_above_mid : ∀ s ∈ Set.Icc (D.θ c - η) (D.θ c), mid (D.θ c) < D.edgeR a b hab s := by
    intro s hs
    have hs_in : s ∈ Set.Icc (D.θ b) (D.θ a + 2 * Real.pi) :=
      ⟨by linarith [hs.1], by linarith [hs.2, D.θ_pos a, D.θ_lt_two_pi c]⟩
    have hd : dist s (D.θ c) < δ_c := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      have : η ≤ δ_c / 2 := min_le_left _ _; linarith [hs.1]
    have hn := hnear_c hs_in hd
    rw [Real.dist_eq] at hn
    linarith [(abs_lt.mp hn).1]
  let ρ₀' := min ρ₀ (mid (D.θ c) / 2)
  have hρ₀'_pos : 0 < ρ₀' := lt_min hρ₀_pos (half_pos hmid_c_pos)
  have hρ₀'_lt : ρ₀' < mid (D.θ c) := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hmid_c_pos)
  have hρ₀'_orig : D.InPoleRegion .origin (D.θ c - η, ρ₀') :=
    ⟨hρ₀'_pos, fun u => lt_of_le_of_lt (min_le_left _ _) (hρ₀_0.2.1 u),
      fun i j hij t ht => lt_of_le_of_lt (min_le_left _ _) (hρ₀_0.2.2 i j hij t ht)⟩
  let γ1 : ℝ → ℝ × ℝ := segPath (D.θ c - η, ρ₀') (D.θ c - η, mid (D.θ c))
  have hγ1_av : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ1 s) := by
    intro s hs ⟨i, j, hij, hm, hon⟩
    rw [D.onEdge_iff_wrap hij] at hon
    have hx : (γ1 s).1 = D.θ c - η := by dsimp [γ1, segPath]; ring
    have hwx : wrapAngle (D.θ c - η) = D.θ c - η :=
      wrapAngle_eq_self ⟨by linarith [D.θ_pos b], by linarith [D.θ_lt_two_pi c]⟩
    rw [hx, hwx] at hon
    have hy : (γ1 s).2 ≤ mid (D.θ c) := by dsimp [γ1, segPath]; nlinarith [hs.1, hs.2]
    rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i; subst j
      have hna' : ¬ D.θ c - η ≤ D.θ a := not_le.mpr (lt_trans hθab hη_lt_bc)
      simp only [PolarGTDrawing.radAt, hna', ↓reduceIte] at hon
      linarith [hab_above_mid (D.θ c - η) ⟨le_rfl, by linarith⟩, hon.2]
    · subst i; subst j; rcases hon.1 with h' | h' <;> linarith [hθab, hη_lt_bc]
    · subst i; subst j; rcases hon.1 with h' | h' <;> linarith [hη_lt_bc]
  let γ2 : ℝ → ℝ × ℝ := segPath (D.θ c - η, mid (D.θ c)) (D.θ c, mid (D.θ c))
  have hγ2_av : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ2 s) := by
    intro s hs ⟨i, j, hij, hm, hon⟩
    rw [D.onEdge_iff_wrap hij] at hon
    have hx_in : (γ2 s).1 ∈ Set.Icc (D.θ c - η) (D.θ c) := by
      dsimp [γ2, segPath]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hwx : wrapAngle (γ2 s).1 = (γ2 s).1 :=
      wrapAngle_eq_self ⟨by linarith [hx_in.1, D.θ_pos b], by linarith [hx_in.2, D.θ_lt_two_pi c]⟩
    have hy : (γ2 s).2 = mid (D.θ c) := by dsimp [γ2, segPath]; ring
    rw [hwx, hy] at hon
    rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i; subst j
      have hna' : ¬ (γ2 s).1 ≤ D.θ a := not_le.mpr (by linarith [hx_in.1, hθab, hη_lt_bc])
      simp only [PolarGTDrawing.radAt, hna', ↓reduceIte] at hon
      linarith [hab_above_mid (γ2 s).1 hx_in, hon.2]
    · subst i; subst j
      have hxc : (γ2 s).1 = D.θ c := by
        rcases hon.1 with h' | h'
        · linarith [hx_in.1, hθab, hη_lt_bc]
        · exact le_antisymm hx_in.2 h'
      rw [hxc] at hon
      have hna' : ¬ D.θ c ≤ D.θ a := not_le.mpr (lt_trans hθab hθbc)
      simp only [PolarGTDrawing.radAt, hna', ↓reduceIte, D.edgeR_start a c hac] at hon
      linarith [(hmid_lt_ab (D.θ c) ⟨le_rfl, le_of_lt htq_oo.1⟩).1, D.edgeR_start a c hac, hon.2]
    · subst i; subst j
      have hxc : (γ2 s).1 = D.θ c := by
        rcases hon.1 with h' | h'
        · linarith [hx_in.1, hη_lt_bc]
        · exact le_antisymm hx_in.2 h'
      rw [hxc] at hon
      have hnb' : ¬ D.θ c ≤ D.θ b := not_le.mpr hθbc
      simp only [PolarGTDrawing.radAt, hnb', ↓reduceIte, D.edgeR_start b c hbc] at hon
      have hrc_eq : D.edgeR a c hac (D.θ c) = D.r c := D.edgeR_start a c hac
      linarith [(hmid_lt_ab (D.θ c) ⟨le_rfl, le_of_lt htq_oo.1⟩).1, hrc_eq, hon.2]
  let γ3 : ℝ → ℝ × ℝ := fun u =>
    let s := (1 - u) * D.θ c + u * t_q
    (s, mid s)
  have hγ3_cont : ContinuousOn γ3 (Set.Icc 0 1) := by
    have hlin : ContinuousOn (fun u : ℝ => (1 - u) * D.θ c + u * t_q) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hmap : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) * D.θ c + u * t_q ∈ Set.Icc (D.θ c) t_q := fun u hu =>
      ⟨by nlinarith [hu.1, hu.2, htq_oo.1], by nlinarith [hu.1, hu.2, htq_oo.1]⟩
    have hc_ac : ContinuousOn (D.edgeR a c hac) (Set.Icc (D.θ c) t_q) :=
      (D.edgeR_cont a c hac).mono (fun s hs => ⟨hs.1, le_of_lt (lt_of_le_of_lt hs.2 htq_oo.2)⟩)
    have hc_ab : ContinuousOn (D.edgeR a b hab) (Set.Icc (D.θ c) t_q) :=
      (D.edgeR_cont a b hab).mono (fun s hs => ⟨le_trans (le_of_lt hθbc) hs.1, le_of_lt (lt_of_le_of_lt hs.2 htq_oo.2)⟩)
    exact ContinuousOn.prodMk hlin (((hc_ac.comp hlin hmap).add (hc_ab.comp hlin hmap)).div_const 2)
  have hγ3_av : ∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ3 u) := by
    intro u hu ⟨i, j, hij, hm, hon⟩
    let s := (1 - u) * D.θ c + u * t_q
    have hs_in : s ∈ Set.Icc (D.θ c) t_q :=
      ⟨by nlinarith [hu.1, hu.2, htq_oo.1], by nlinarith [hu.1, hu.2, htq_oo.1]⟩
    have hs_lt : s < D.θ a + 2 * Real.pi := lt_of_le_of_lt hs_in.2 htq_oo.2
    have hrad_s : ∀ (p q : Fin n) (hpq : p < q), s(p, q) ∈ T →
        D.radAt p q hpq (wrapAngle s) = D.edgeR p q hpq s := by
      intro p q hpq hmp
      have hws : wrapAngle s = if s < 2 * Real.pi then s else s - 2 * Real.pi := by
        split_ifs with hlt
        · exact wrapAngle_eq_self ⟨by linarith [hs_in.1, D.θ_pos c], hlt⟩
        · push Not at hlt
          have h1' : s = (s - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
          calc wrapAngle s
              = wrapAngle ((s - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi)) := congrArg wrapAngle h1'
            _ = wrapAngle (s - 2 * Real.pi) := wrapAngle_add_int_mul _ _
            _ = s - 2 * Real.pi := wrapAngle_eq_self ⟨by linarith, by linarith [D.θ_lt_two_pi a]⟩
      rw [hws]; dsimp only [PolarGTDrawing.radAt]
      rcases (hmemT p q hpq).mp hmp with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
        (subst p; subst q; split_ifs with hlt hle1 hle2)
      · linarith only [hs_in.1, hθab, hθbc, hle1]
      · rfl
      · rw [sub_add_cancel]
      · linarith only [hs_lt, hle2]
      · linarith only [hs_in.1, hθab, hθbc, hle1]
      · rfl
      · rw [sub_add_cancel]
      · linarith only [hs_lt, hle2]
      · linarith only [hs_in.1, hθbc, hle1]
      · rfl
      · rw [sub_add_cancel]
      · linarith only [hs_lt, hθab, hle2]
    rw [D.onEdge_iff_wrap hij, hrad_s i j hij hm] at hon
    have hm_b := hmid_lt_ab s hs_in
    rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i; subst j; linarith [hon.2]
    · subst i; subst j; linarith [hon.2]
    · subst i; subst j
      have hle_bc : D.edgeR b c hbc s ≤ D.edgeR a c hac s := by
        rcases eq_or_lt_of_le hs_in.1 with hsc | hsc
        · rw [← hsc, D.edgeR_start b c hbc, D.edgeR_start a c hac]
        · exact le_of_lt (hbc_ac s ⟨hsc, le_of_lt hs_lt⟩)
      linarith [hon.2]
  let γ4 : ℝ → ℝ × ℝ := segPath (t_q, mid t_q) (t_q, ρ)
  have hγ4_av : ∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ4 u) := by
    intro u hu ⟨i, j, hij, hm, hon⟩
    rw [D.onEdge_iff_wrap hij] at hon
    have hx : (γ4 u).1 = t_q := by dsimp [γ4, segPath]; ring
    have hwt : wrapAngle t_q = α := by rw [htq_eq, wrapAngle_add_int_mul, hwa]
    rw [hx, hwt] at hon
    have hy1 : D.edgeR a c hac t_q < (γ4 u).2 := by
      dsimp only [γ4, segPath]
      exact lt_of_lt_of_le (lt_min (hmid_lt_ab t_q ⟨le_of_lt htq_oo.1, le_rfl⟩).1 hcorr.1)
        (by nlinarith [hu.1, hu.2, min_le_left (mid t_q) ρ, min_le_right (mid t_q) ρ])
    have hy2 : (γ4 u).2 < D.edgeR a b hab t_q := by
      dsimp only [γ4, segPath]
      exact lt_of_le_of_lt
        (by nlinarith [hu.1, hu.2, le_max_left (mid t_q) ρ, le_max_right (mid t_q) ρ])
        (max_lt (hmid_lt_ab t_q ⟨le_of_lt htq_oo.1, le_rfl⟩).2 hcorr.2)
    rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i; subst j; rw [hrad_lift.1] at hon; linarith only [hy2, hon.2]
    · subst i; subst j; rw [hrad_lift.2.1] at hon; linarith only [hy1, hon.2]
    · subst i; subst j; rw [hrad_lift.2.2] at hon
      linarith only [hy1, hon.2, hbc_ac t_q ⟨htq_oo.1, le_of_lt htq_oo.2⟩]
  let γ12 := concatPath γ1 γ2
  let γ34 := concatPath γ3 γ4
  let γall := concatPath γ12 γ34
  have hm12 : γ1 1 = γ2 0 := by simp [γ1, γ2, segPath]
  have hm23 : γ2 1 = γ3 0 := by simp [γ2, γ3, segPath]
  have hm34 : γ3 1 = γ4 0 := by simp [γ3, γ4, segPath]
  refine ⟨γall,
    concatPath_continuousOn (concatPath_continuousOn (segPath_continuousOn _ _) (segPath_continuousOn _ _) hm12)
      (concatPath_continuousOn hγ3_cont (segPath_continuousOn _ _) hm34)
      (by dsimp only [γ12, γ34]; rw [concatPath_one, concatPath_zero, hm23]),
    concatPath_forall (P := fun q => 0 < q.2)
      (concatPath_forall (P := fun q => 0 < q.2)
        (fun s hs => by
          dsimp only [γ1, segPath]
          exact lt_of_lt_of_le (lt_min hρ₀'_pos hmid_c_pos)
            (by nlinarith [hs.1, hs.2, min_le_left ρ₀' (mid (D.θ c)), min_le_right ρ₀' (mid (D.θ c))]))
        (fun s _ => by dsimp only [γ2, segPath]; linarith only [hmid_c_pos]))
      (concatPath_forall (P := fun q => 0 < q.2)
        (fun u hu => by
          let s := (1 - u) * D.θ c + u * t_q
          have hs_in : s ∈ Set.Icc (D.θ c) t_q := ⟨by nlinarith [hu.1, hu.2, htq_oo.1], by nlinarith [hu.1, hu.2, htq_oo.1]⟩
          have h1' := D.edgeR_pos a c hac s ⟨hs_in.1, le_of_lt (lt_of_le_of_lt hs_in.2 htq_oo.2)⟩
          have h2' := D.edgeR_pos a b hab s ⟨le_trans (le_of_lt hθbc) hs_in.1, le_of_lt (lt_of_le_of_lt hs_in.2 htq_oo.2)⟩
          dsimp only [γ3, mid]; linarith only [h1', h2'])
        (fun u hu => by
          have hmid_pos : 0 < mid t_q := by
            have h1' := D.edgeR_pos a c hac t_q ⟨le_of_lt htq_oo.1, le_of_lt htq_oo.2⟩
            have h2' := D.edgeR_pos a b hab t_q ⟨le_of_lt (lt_trans hθbc htq_oo.1), le_of_lt htq_oo.2⟩
            dsimp only [mid]; linarith only [h1', h2']
          dsimp only [γ4, segPath]
          exact lt_of_lt_of_le (lt_min hmid_pos hρ_pos)
            (by nlinarith [hu.1, hu.2, min_le_left (mid t_q) ρ, min_le_right (mid t_q) ρ]))),
    by simpa [γall, γ12, γ1, concatPath_zero, segPath_zero] using hρ₀'_orig,
    by simp [γall, γ34, γ4, concatPath_one, segPath_one],
    concatPath_forall (P := fun q => ¬ D.OnEdgeSet T q)
      (concatPath_forall (P := fun q => ¬ D.OnEdgeSet T q) hγ1_av hγ2_av)
      (concatPath_forall (P := fun q => ¬ D.OnEdgeSet T q) hγ3_av hγ4_av)⟩

/-- Upper-corridor path in `Side_O(T)` when `triOrient a b c = true` (`ab < ac < bc`), connecting
    `InPoleRegion .origin` to `(t_q, ρ)` with `edgeR a c t_q < ρ < edgeR b c t_q`. -/
private lemma PolarGTDrawing.triangle_side_origin_corridor_true {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (htri : D.triOrient a b c hab hbc = true)
    {α ρ t_q : ℝ} {k_q : ℤ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) (hρ_pos : 0 < ρ)
    (htq_eq : t_q = α + (k_q : ℝ) * (2 * Real.pi))
    (htq_oo : t_q ∈ Set.Ioo (D.θ c) (D.θ a + 2 * Real.pi))
    (hrad_lift : D.radAt a b hab α = D.edgeR a b hab t_q ∧
      D.radAt a c (lt_trans hab hbc) α = D.edgeR a c (lt_trans hab hbc) t_q ∧
      D.radAt b c hbc α = D.edgeR b c hbc t_q)
    (hcorr : D.edgeR a c (lt_trans hab hbc) t_q < ρ ∧ ρ < D.edgeR b c hbc t_q) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
      D.InPoleRegion .origin (γ 0) ∧
      γ 1 = (t_q, ρ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ D.OnEdgeSet ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) (γ t) := by
  have hac := lt_trans hab hbc
  have hθab : D.θ a < D.θ b := D.θ_strictMono hab
  have hθbc : D.θ b < D.θ c := D.θ_strictMono hbc
  have hwa : wrapAngle α = α := wrapAngle_eq_self ⟨le_of_lt hα.1, hα.2⟩
  let T : Finset (Sym2 (Fin n)) := {s(a, b), s(a, c), s(b, c)}
  have hmemT : ∀ (i j : Fin n), i < j →
      (s(i, j) ∈ T ↔ (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)) := by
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
  obtain ⟨_, hac_bc, hab_ac, _⟩ := D.triangle_order_true hab hbc htri
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_0⟩ := D.exists_inPoleRegion_origin 0
  let mid : ℝ → ℝ := fun s => (D.edgeR a c hac s + D.edgeR b c hbc s) / 2
  have hmid_lt_bc : ∀ s ∈ Set.Icc t_q (D.θ a + 2 * Real.pi),
      D.edgeR a c hac s < mid s ∧ mid s < D.edgeR b c hbc s := by
    intro s hs
    have h := hac_bc s ⟨lt_of_lt_of_le htq_oo.1 hs.1, hs.2⟩
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_a_pos : 0 < mid (D.θ a + 2 * Real.pi) := by
    have := (hmid_lt_bc (D.θ a + 2 * Real.pi) ⟨le_of_lt htq_oo.2, le_rfl⟩).1
    have hra := D.r_pos a; rw [D.edgeR_end a c hac] at this; linarith
  have hca_bc := D.edgeR_cont b c hbc (D.θ a + 2 * Real.pi)
    ⟨by linarith [D.θ_pos a, D.θ_lt_two_pi c], by linarith⟩
  rw [Metric.continuousWithinAt_iff] at hca_bc
  have hgap_a : 0 < D.edgeR b c hbc (D.θ a + 2 * Real.pi) - mid (D.θ a + 2 * Real.pi) :=
    sub_pos.mpr (hmid_lt_bc (D.θ a + 2 * Real.pi) ⟨le_of_lt htq_oo.2, le_rfl⟩).2
  obtain ⟨δ_a, hδ_a, hnear_a⟩ := hca_bc ((D.edgeR b c hbc (D.θ a + 2 * Real.pi) - mid (D.θ a + 2 * Real.pi)) / 2) (half_pos hgap_a)
  let η := min (δ_a / 2) ((D.θ b - D.θ a) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_a) (half_pos (sub_pos.mpr hθab))
  have hη_lt_ab : D.θ a + η < D.θ b := by
    have : η ≤ (D.θ b - D.θ a) / 2 := min_le_right _ _; linarith
  have hbc_above_mid : ∀ s ∈ Set.Icc (D.θ a + 2 * Real.pi) (D.θ a + 2 * Real.pi + η),
      mid (D.θ a + 2 * Real.pi) < D.edgeR b c hbc s := by
    intro s hs
    have hs_in : s ∈ Set.Icc (D.θ c) (D.θ b + 2 * Real.pi) :=
      ⟨by linarith [hs.1, D.θ_pos a, D.θ_lt_two_pi c], by linarith [hs.2]⟩
    have hd : dist s (D.θ a + 2 * Real.pi) < δ_a := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : η ≤ δ_a / 2 := min_le_left _ _; linarith [hs.2]
    have hn := hnear_a hs_in hd
    rw [Real.dist_eq] at hn
    linarith [(abs_lt.mp hn).1]
  let ρ₀' := min ρ₀ (mid (D.θ a + 2 * Real.pi) / 2)
  have hρ₀'_pos : 0 < ρ₀' := lt_min hρ₀_pos (half_pos hmid_a_pos)
  have hρ₀'_lt : ρ₀' < mid (D.θ a + 2 * Real.pi) := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hmid_a_pos)
  have hρ₀'_orig : D.InPoleRegion .origin (D.θ a + 2 * Real.pi + η, ρ₀') :=
    ⟨hρ₀'_pos, fun u => lt_of_le_of_lt (min_le_left _ _) (hρ₀_0.2.1 u),
      fun i j hij t ht => lt_of_le_of_lt (min_le_left _ _) (hρ₀_0.2.2 i j hij t ht)⟩
  let γ1 : ℝ → ℝ × ℝ := segPath (D.θ a + 2 * Real.pi + η, ρ₀') (D.θ a + 2 * Real.pi + η, mid (D.θ a + 2 * Real.pi))
  have hγ1_av : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ1 s) := by
    intro s hs ⟨i, j, hij, hm, hon⟩
    rw [D.onEdge_iff_wrap hij] at hon
    have hx : (γ1 s).1 = D.θ a + 2 * Real.pi + η := by dsimp [γ1, segPath]; ring
    have hwx : wrapAngle (D.θ a + 2 * Real.pi + η) = D.θ a + η := by
      have h1' : D.θ a + 2 * Real.pi + η = (D.θ a + η) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
      calc wrapAngle (D.θ a + 2 * Real.pi + η)
          = wrapAngle ((D.θ a + η) + (1 : ℤ) * (2 * Real.pi)) := congrArg wrapAngle h1'
        _ = wrapAngle (D.θ a + η) := wrapAngle_add_int_mul _ _
        _ = D.θ a + η := wrapAngle_eq_self ⟨by linarith [D.θ_pos a], by linarith [D.θ_lt_two_pi b]⟩
    rw [hx, hwx] at hon
    have hy : (γ1 s).2 ≤ mid (D.θ a + 2 * Real.pi) := by dsimp [γ1, segPath]; nlinarith [hs.1, hs.2]
    rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i; subst j; rcases hon.1 with h' | h' <;> linarith
    · subst i; subst j; rcases hon.1 with h' | h' <;> linarith [hθbc]
    · subst i; subst j
      simp only [PolarGTDrawing.radAt, le_of_lt hη_lt_ab, ↓reduceIte] at hon
      have heq' : D.θ a + η + 2 * Real.pi = D.θ a + 2 * Real.pi + η := by ring
      rw [heq'] at hon
      linarith [hbc_above_mid (D.θ a + 2 * Real.pi + η) ⟨by linarith, le_rfl⟩, hon.2]
  let γ2 : ℝ → ℝ × ℝ := segPath (D.θ a + 2 * Real.pi + η, mid (D.θ a + 2 * Real.pi))
    (D.θ a + 2 * Real.pi, mid (D.θ a + 2 * Real.pi))
  have hγ2_av : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ2 s) := by
    intro s hs ⟨i, j, hij, hm, hon⟩
    rw [D.onEdge_iff_wrap hij] at hon
    have hx_in : (γ2 s).1 ∈ Set.Icc (D.θ a + 2 * Real.pi) (D.θ a + 2 * Real.pi + η) := by
      dsimp [γ2, segPath]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hwx : wrapAngle (γ2 s).1 = (γ2 s).1 - 2 * Real.pi := by
      have h1' : (γ2 s).1 = ((γ2 s).1 - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
      calc wrapAngle (γ2 s).1
          = wrapAngle (((γ2 s).1 - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi)) := congrArg wrapAngle h1'
        _ = wrapAngle ((γ2 s).1 - 2 * Real.pi) := wrapAngle_add_int_mul _ _
        _ = (γ2 s).1 - 2 * Real.pi :=
            wrapAngle_eq_self ⟨by linarith [hx_in.1, D.θ_pos a], by linarith [hx_in.2, D.θ_lt_two_pi b]⟩
    have hy : (γ2 s).2 = mid (D.θ a + 2 * Real.pi) := by dsimp [γ2, segPath]; ring
    rw [hwx, hy] at hon
    rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i; subst j
      have hxa : (γ2 s).1 - 2 * Real.pi = D.θ a := by
        rcases hon.1 with h' | h'
        · exact le_antisymm h' (by linarith [hx_in.1])
        · linarith [hx_in.2]
      simp only [PolarGTDrawing.radAt, hxa, le_rfl, ↓reduceIte, D.edgeR_end a b hab] at hon
      have hra_eq : D.edgeR a c hac (D.θ a + 2 * Real.pi) = D.r a := D.edgeR_end a c hac
      linarith [(hmid_lt_bc (D.θ a + 2 * Real.pi) ⟨le_of_lt htq_oo.2, le_rfl⟩).1, hra_eq]
    · subst i; subst j
      have hxa : (γ2 s).1 - 2 * Real.pi = D.θ a := by
        rcases hon.1 with h' | h'
        · exact le_antisymm h' (by linarith [hx_in.1])
        · linarith [hx_in.2, hθbc]
      simp only [PolarGTDrawing.radAt, hxa, le_rfl, ↓reduceIte, D.edgeR_end a c hac] at hon
      have hra_eq : D.edgeR a c hac (D.θ a + 2 * Real.pi) = D.r a := D.edgeR_end a c hac
      linarith [(hmid_lt_bc (D.θ a + 2 * Real.pi) ⟨le_of_lt htq_oo.2, le_rfl⟩).1, hra_eq]
    · subst i; subst j
      have hle_b : (γ2 s).1 - 2 * Real.pi ≤ D.θ b := by linarith [hx_in.2]
      simp only [PolarGTDrawing.radAt, hle_b, ↓reduceIte, sub_add_cancel] at hon
      linarith [hbc_above_mid (γ2 s).1 hx_in, hon.2]
  let γ3 : ℝ → ℝ × ℝ := fun u =>
    let s := (1 - u) * (D.θ a + 2 * Real.pi) + u * t_q
    (s, mid s)
  have hγ3_cont : ContinuousOn γ3 (Set.Icc 0 1) := by
    have hlin : ContinuousOn (fun u : ℝ => (1 - u) * (D.θ a + 2 * Real.pi) + u * t_q) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hmap : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) * (D.θ a + 2 * Real.pi) + u * t_q ∈ Set.Icc t_q (D.θ a + 2 * Real.pi) :=
      fun u hu => ⟨by nlinarith [hu.1, hu.2, htq_oo.2], by nlinarith [hu.1, hu.2, htq_oo.2]⟩
    have hc_ac : ContinuousOn (D.edgeR a c hac) (Set.Icc t_q (D.θ a + 2 * Real.pi)) :=
      (D.edgeR_cont a c hac).mono (fun s hs => ⟨le_of_lt (lt_of_lt_of_le htq_oo.1 hs.1), hs.2⟩)
    have hc_bc : ContinuousOn (D.edgeR b c hbc) (Set.Icc t_q (D.θ a + 2 * Real.pi)) :=
      (D.edgeR_cont b c hbc).mono (fun s hs => ⟨le_of_lt (lt_of_lt_of_le htq_oo.1 hs.1), by linarith [hs.2]⟩)
    exact ContinuousOn.prodMk hlin (((hc_ac.comp hlin hmap).add (hc_bc.comp hlin hmap)).div_const 2)
  have hγ3_av : ∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ3 u) := by
    intro u hu ⟨i, j, hij, hm, hon⟩
    let s := (1 - u) * (D.θ a + 2 * Real.pi) + u * t_q
    have hs_in : s ∈ Set.Icc t_q (D.θ a + 2 * Real.pi) :=
      ⟨by nlinarith [hu.1, hu.2, htq_oo.2], by nlinarith [hu.1, hu.2, htq_oo.2]⟩
    have hs_gt : D.θ c < s := lt_of_lt_of_le htq_oo.1 hs_in.1
    have hrad_s : ∀ (p q : Fin n) (hpq : p < q), s(p, q) ∈ T →
        D.radAt p q hpq (wrapAngle s) = D.edgeR p q hpq s := by
      intro p q hpq hmp
      have hws : wrapAngle s = if s < 2 * Real.pi then s else s - 2 * Real.pi := by
        split_ifs with hlt
        · exact wrapAngle_eq_self ⟨by linarith [D.θ_pos c], hlt⟩
        · push Not at hlt
          have h1' : s = (s - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
          calc wrapAngle s
              = wrapAngle ((s - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi)) := congrArg wrapAngle h1'
            _ = wrapAngle (s - 2 * Real.pi) := wrapAngle_add_int_mul _ _
            _ = s - 2 * Real.pi := wrapAngle_eq_self ⟨by linarith, by linarith [hs_in.2, D.θ_lt_two_pi a]⟩
      rw [hws]; dsimp only [PolarGTDrawing.radAt]
      rcases (hmemT p q hpq).mp hmp with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
        (subst p; subst q; split_ifs with hlt hle1 hle2)
      · linarith only [hs_gt, hθab, hθbc, hle1]
      · rfl
      · rw [sub_add_cancel]
      · linarith only [hs_in.2, hle2]
      · linarith only [hs_gt, hθab, hθbc, hle1]
      · rfl
      · rw [sub_add_cancel]
      · linarith only [hs_in.2, hle2]
      · linarith only [hs_gt, hθbc, hle1]
      · rfl
      · rw [sub_add_cancel]
      · linarith only [hs_in.2, hθab, hle2]
    rw [D.onEdge_iff_wrap hij, hrad_s i j hij hm] at hon
    have hm_b := hmid_lt_bc s hs_in
    rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i; subst j
      have hle_ab : D.edgeR a b hab s ≤ D.edgeR a c hac s := by
        rcases eq_or_lt_of_le hs_in.2 with hsa | hsa
        · rw [hsa, D.edgeR_end a b hab, D.edgeR_end a c hac]
        · exact le_of_lt (hab_ac s ⟨le_of_lt hs_gt, hsa⟩)
      linarith [hon.2]
    · subst i; subst j; linarith [hon.2]
    · subst i; subst j; linarith [hon.2]
  let γ4 : ℝ → ℝ × ℝ := segPath (t_q, mid t_q) (t_q, ρ)
  have hγ4_av : ∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ4 u) := by
    intro u hu ⟨i, j, hij, hm, hon⟩
    rw [D.onEdge_iff_wrap hij] at hon
    have hx : (γ4 u).1 = t_q := by dsimp [γ4, segPath]; ring
    have hwt : wrapAngle t_q = α := by rw [htq_eq, wrapAngle_add_int_mul, hwa]
    rw [hx, hwt] at hon
    have hy1 : D.edgeR a c hac t_q < (γ4 u).2 := by
      dsimp only [γ4, segPath]
      exact lt_of_lt_of_le (lt_min (hmid_lt_bc t_q ⟨le_rfl, le_of_lt htq_oo.2⟩).1 hcorr.1)
        (by nlinarith [hu.1, hu.2, min_le_left (mid t_q) ρ, min_le_right (mid t_q) ρ])
    have hy2 : (γ4 u).2 < D.edgeR b c hbc t_q := by
      dsimp only [γ4, segPath]
      exact lt_of_le_of_lt
        (by nlinarith [hu.1, hu.2, le_max_left (mid t_q) ρ, le_max_right (mid t_q) ρ])
        (max_lt (hmid_lt_bc t_q ⟨le_rfl, le_of_lt htq_oo.2⟩).2 hcorr.2)
    rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i; subst j; rw [hrad_lift.1] at hon
      linarith only [hy1, hon.2, hab_ac t_q ⟨le_of_lt htq_oo.1, htq_oo.2⟩]
    · subst i; subst j; rw [hrad_lift.2.1] at hon; linarith only [hy1, hon.2]
    · subst i; subst j; rw [hrad_lift.2.2] at hon; linarith only [hy2, hon.2]
  let γ12 := concatPath γ1 γ2
  let γ34 := concatPath γ3 γ4
  let γall := concatPath γ12 γ34
  have hm12 : γ1 1 = γ2 0 := by simp [γ1, γ2, segPath]
  have hm23 : γ2 1 = γ3 0 := by simp [γ2, γ3, segPath]
  have hm34 : γ3 1 = γ4 0 := by simp [γ3, γ4, segPath]
  refine ⟨γall,
    concatPath_continuousOn (concatPath_continuousOn (segPath_continuousOn _ _) (segPath_continuousOn _ _) hm12)
      (concatPath_continuousOn hγ3_cont (segPath_continuousOn _ _) hm34)
      (by dsimp only [γ12, γ34]; rw [concatPath_one, concatPath_zero, hm23]),
    concatPath_forall (P := fun q => 0 < q.2)
      (concatPath_forall (P := fun q => 0 < q.2)
        (fun s hs => by
          dsimp only [γ1, segPath]
          exact lt_of_lt_of_le (lt_min hρ₀'_pos hmid_a_pos)
            (by nlinarith only [hs.1, hs.2, min_le_left ρ₀' (mid (D.θ a + 2 * Real.pi)),
              min_le_right ρ₀' (mid (D.θ a + 2 * Real.pi))]))
        (fun s _ => by dsimp only [γ2, segPath]; linarith only [hmid_a_pos]))
      (concatPath_forall (P := fun q => 0 < q.2)
        (fun u hu => by
          let s := (1 - u) * (D.θ a + 2 * Real.pi) + u * t_q
          have hs_in : s ∈ Set.Icc t_q (D.θ a + 2 * Real.pi) :=
            ⟨by nlinarith only [hu.1, hu.2, htq_oo.2], by nlinarith only [hu.1, hu.2, htq_oo.2]⟩
          have h1' := D.edgeR_pos a c hac s ⟨le_of_lt (lt_of_lt_of_le htq_oo.1 hs_in.1), hs_in.2⟩
          have h2' := D.edgeR_pos b c hbc s
            ⟨le_of_lt (lt_of_lt_of_le htq_oo.1 hs_in.1), by linarith only [hs_in.2, hθab]⟩
          dsimp only [γ3, mid]; linarith only [h1', h2'])
        (fun u hu => by
          have hmid_pos : 0 < mid t_q := by
            have h1' := D.edgeR_pos a c hac t_q ⟨le_of_lt htq_oo.1, le_of_lt htq_oo.2⟩
            have h2' := D.edgeR_pos b c hbc t_q ⟨le_of_lt htq_oo.1, by linarith only [htq_oo.2, hθab]⟩
            dsimp only [mid]; linarith only [h1', h2']
          dsimp only [γ4, segPath]
          exact lt_of_lt_of_le (lt_min hmid_pos hρ_pos)
            (by nlinarith only [hu.1, hu.2, min_le_left (mid t_q) ρ, min_le_right (mid t_q) ρ]))),
    by simpa [γall, γ12, γ1, concatPath_zero, segPath_zero] using hρ₀'_orig,
    by simp [γall, γ34, γ4, concatPath_one, segPath_one],
    concatPath_forall (P := fun q => ¬ D.OnEdgeSet T q)
      (concatPath_forall (P := fun q => ¬ D.OnEdgeSet T q) hγ1_av hγ2_av)
      (concatPath_forall (P := fun q => ¬ D.OnEdgeSet T q) hγ3_av hγ4_av)⟩

/-- Every point `p` with `0 < p.2`, `¬ OnEdgeSet T p`, and `edgeSetAboveParity T p = true` can be
    connected to `InPoleRegion .origin` by an explicit continuous path avoiding `T`. -/
theorem PolarGTDrawing.triangle_side_origin_path {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c)
    {p : ℝ × ℝ} (hp_pos : 0 < p.2)
    (havoid_p : ¬ D.OnEdgeSet ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) p)
    (hpar : D.edgeSetAboveParity ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) p = true) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
      D.InPoleRegion .origin (γ 0) ∧
      γ 1 = p ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ D.OnEdgeSet ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) (γ t) := by
  classical
  have hac := lt_trans hab hbc
  have hθab : D.θ a < D.θ b := D.θ_strictMono hab
  have hθbc : D.θ b < D.θ c := D.θ_strictMono hbc
  let T : Finset (Sym2 (Fin n)) := {s(a, b), s(a, c), s(b, c)}
  have hT_euler := triangle_eulerian hab hbc
  have hmemT : ∀ (i j : Fin n), i < j →
      (s(i, j) ∈ T ↔ (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)) := by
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
  -- Core solver for a generic point q = (α, ρ) with α ∈ (0, 2π) \ {θ a, θ b, θ c}!
  have hgeneric : ∀ (α ρ : ℝ), α ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) →
      α ≠ D.θ a → α ≠ D.θ b → α ≠ D.θ c → 0 < ρ →
      ¬ D.OnEdgeSet T (α, ρ) → D.edgeSetAboveParity T (α, ρ) = true →
      ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
        D.InPoleRegion .origin (γ 0) ∧
        γ 1 = (α, ρ) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ t) := by
    intro α ρ hα hna hnb hnc hρ_pos hav_q hpar_q
    have hwa : wrapAngle α = α := wrapAngle_eq_self ⟨le_of_lt hα.1, hα.2⟩
    obtain ⟨ρ₀_raw, hρ₀_raw_pos, hρ₀_raw_in⟩ := D.exists_inPoleRegion_origin α
    let ρ₀ := min ρ₀_raw (ρ / 2)
    have hρ₀_pos : 0 < ρ₀ := lt_min hρ₀_raw_pos (half_pos hρ_pos)
    have hρ₀_lt : ρ₀ < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)
    have hρ₀_in : ∀ x : ℝ, D.InPoleRegion .origin (x, ρ₀) := fun x =>
      ⟨hρ₀_pos, fun u => lt_of_le_of_lt (min_le_left _ _) (hρ₀_raw_in.2.1 u),
        fun i j hij t ht => lt_of_le_of_lt (min_le_left _ _) (hρ₀_raw_in.2.2 i j hij t ht)⟩
    -- Helper: vertical drop from (x, y_top) to (x, ρ₀) when only edge (i₀, j₀) is active (or y_top < all active edges)
    have hdrop_single : ∀ (x y_top : ℝ), 0 < y_top → ρ₀ < y_top →
        (∀ (i j : Fin n) (hij : i < j), s(i, j) ∈ T →
          (wrapAngle x ≤ D.θ i ∨ D.θ j ≤ wrapAngle x) → y_top < D.radAt i j hij (wrapAngle x)) →
        ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
          D.InPoleRegion .origin (γ 0) ∧
          γ 1 = (x, y_top) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ t) := by
      intro x y_top _ hlt hall
      refine ⟨segPath (x, ρ₀) (x, y_top), segPath_continuousOn _ _, ?_, ?_, segPath_one _ _, ?_⟩
      · intro t ht; dsimp [segPath]; nlinarith [ht.1, ht.2, hρ₀_pos]
      · simpa [segPath] using hρ₀_in x
      · intro t ht ⟨i, j, hij, hmem, hon⟩
        rw [D.onEdge_iff_wrap hij] at hon
        have hx_eq : (segPath (x, ρ₀) (x, y_top) t).1 = x := by dsimp [segPath]; ring
        have hy_le : (segPath (x, ρ₀) (x, y_top) t).2 ≤ y_top := by dsimp [segPath]; nlinarith [ht.1, ht.2]
        rw [hx_eq] at hon
        linarith [hall i j hij hmem hon.1, hon.2]
    -- Helper: unpack above-parity at (α, ρ) using explicit filter membership
    have hcount_mem : ∀ (i j : Fin n) (hij : i < j),
        ((i, j) ∈ @Finset.filter (Fin n × Fin n) (fun ij =>
          ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧
            ρ < D.radAt ij.1 ij.2 h α) (Classical.decPred _) Finset.univ) ↔
        (s(i, j) ∈ T ∧ D.edgeActiveHO i j α ∧ ρ < D.radAt i j hij α) := by
      intro i j hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨hij, h1, h2, h3⟩⟩
    by_cases h1 : D.θ a < α ∧ α < D.θ b
    · -- Case 1: α ∈ (θ a, θ b): only s(b, c) is active!
      have hlt_bc : ρ < D.radAt b c hbc α := by
        by_contra hge; push Not at hge
        have hcnt0 : D.edgeSetAboveCount T (α, ρ) = 0 := by
          rw [PolarGTDrawing.edgeSetAboveCount, hwa, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          rintro ⟨i, j⟩ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          rcases h with ⟨hij, hm, hact, hlt⟩
          rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · rw [hi, hj] at hact; rcases hact with h' | h' <;> linarith [h1.1, h1.2]
          · rw [hi, hj] at hact; rcases hact with h' | h' <;> linarith [h1.1, h1.2, hθbc]
          · subst hi; subst hj; linarith
        rw [PolarGTDrawing.edgeSetAboveParity, hcnt0] at hpar_q
        exact Bool.false_ne_true hpar_q
      refine hdrop_single α ρ hρ_pos hρ₀_lt fun i j hij hm hact => ?_
      rw [hwa] at hact ⊢
      rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj] at hact; rcases hact with h' | h' <;> linarith [h1.1, h1.2]
      · rw [hi, hj] at hact; rcases hact with h' | h' <;> linarith [h1.1, h1.2, hθbc]
      · subst hi; subst hj; exact hlt_bc
    · by_cases h2 : D.θ b < α ∧ α < D.θ c
      · -- Case 2: α ∈ (θ b, θ c): only s(a, b) is active!
        have hlt_ab : ρ < D.radAt a b hab α := by
          by_contra hge; push Not at hge
          have hcnt0 : D.edgeSetAboveCount T (α, ρ) = 0 := by
            rw [PolarGTDrawing.edgeSetAboveCount, hwa, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            rintro ⟨i, j⟩ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
            rcases h with ⟨hij, hm, hact, hlt⟩
            rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
            · subst hi; subst hj; linarith
            · rw [hi, hj] at hact; rcases hact with h' | h' <;> linarith [h2.1, h2.2, hθab]
            · rw [hi, hj] at hact; rcases hact with h' | h' <;> linarith [h2.1, h2.2]
          rw [PolarGTDrawing.edgeSetAboveParity, hcnt0] at hpar_q
          exact Bool.false_ne_true hpar_q
        refine hdrop_single α ρ hρ_pos hρ₀_lt fun i j hij hm hact => ?_
        rw [hwa] at hact ⊢
        rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · subst hi; subst hj; exact hlt_ab
        · rw [hi, hj] at hact; rcases hact with h' | h' <;> linarith [h2.1, h2.2, hθab]
        · rw [hi, hj] at hact; rcases hact with h' | h' <;> linarith [h2.1, h2.2]
      · -- Case 3: α < D.θ a ∨ D.θ c < α -> lift t ∈ (D.θ c, D.θ a + 2π)!
        have h3 : α < D.θ a ∨ D.θ c < α := by
          rcases lt_or_gt_of_ne hna with ha | ha
          · exact Or.inl ha
          · rcases lt_or_gt_of_ne hnb with hb | hb
            · exact absurd ⟨ha, hb⟩ h1
            · rcases lt_or_gt_of_ne hnc with hc | hc
              · exact absurd ⟨hb, hc⟩ h2
              · exact Or.inr hc
        let t_q : ℝ := if α < D.θ a then α + 2 * Real.pi else α
        let k_q : ℤ := if α < D.θ a then 1 else 0
        have htq_eq : t_q = α + (k_q : ℝ) * (2 * Real.pi) := by
          dsimp [t_q, k_q]; split_ifs <;> simp
        have htq_oo : t_q ∈ Set.Ioo (D.θ c) (D.θ a + 2 * Real.pi) := by
          dsimp [t_q]; split_ifs with ha
          · exact ⟨by linarith [hα.1, D.θ_lt_two_pi c], by linarith⟩
          · exact ⟨h3.resolve_left ha, by linarith [hα.2, D.θ_pos a]⟩
        have hrad_lift : D.radAt a b hab α = D.edgeR a b hab t_q ∧
            D.radAt a c hac α = D.edgeR a c hac t_q ∧
            D.radAt b c hbc α = D.edgeR b c hbc t_q := by
          by_cases ha : α < D.θ a
          · simp only [t_q, PolarGTDrawing.radAt, ha, le_of_lt ha,
              le_of_lt (lt_trans ha hθab), ↓reduceIte, and_self]
          · have hc : D.θ c < α := h3.resolve_left ha
            simp only [t_q, PolarGTDrawing.radAt, ha,
              not_le.mpr (lt_trans (lt_trans hθab hθbc) hc),
              not_le.mpr (lt_trans hθbc hc), ↓reduceIte, and_self]
        -- Note ρ ≠ edgeR of all 3 edges at t_q (since ¬ OnEdgeSet T (α, ρ))!
        have hne_ab : ρ ≠ D.edgeR a b hab t_q := by
          intro h; apply hav_q; refine ⟨a, b, hab, by simp [T], ?_⟩
          rw [D.onEdge_iff_wrap hab, hwa, hrad_lift.1]
          exact ⟨h3.imp le_of_lt (fun hc => le_of_lt (lt_trans hθbc hc)), h⟩
        have hne_ac : ρ ≠ D.edgeR a c hac t_q := by
          intro h; apply hav_q; refine ⟨a, c, hac, by simp [T], ?_⟩
          rw [D.onEdge_iff_wrap hac, hwa, hrad_lift.2.1]
          exact ⟨h3.imp le_of_lt le_of_lt, h⟩
        have hne_bc : ρ ≠ D.edgeR b c hbc t_q := by
          intro h; apply hav_q; refine ⟨b, c, hbc, by simp [T], ?_⟩
          rw [D.onEdge_iff_wrap hbc, hwa, hrad_lift.2.2]
          exact ⟨h3.imp (fun ha => le_of_lt (lt_trans ha hθab)) le_of_lt, h⟩
        -- Shift any path ending at (t_q, ρ) back by -k_q * 2π to end at (α, ρ)!
        have hshift_back : (∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
              (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
              D.InPoleRegion .origin (γ 0) ∧
              γ 1 = (t_q, ρ) ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ t)) →
            ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
              (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
              D.InPoleRegion .origin (γ 0) ∧
              γ 1 = (α, ρ) ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ t) := by
          rintro ⟨γ, hc, hp, h0, h1', hav⟩
          let γ' : ℝ → ℝ × ℝ := fun s => ((γ s).1 - (k_q : ℝ) * (2 * Real.pi), (γ s).2)
          refine ⟨γ', ContinuousOn.prodMk ((continuous_fst.comp_continuousOn hc).sub continuousOn_const)
            (continuous_snd.comp_continuousOn hc), hp, by simpa [γ', PolarGTDrawing.InPoleRegion] using h0,
            by rw [show γ' 1 = ((γ 1).1 - (k_q : ℝ) * (2 * Real.pi), (γ 1).2) from rfl, h1', htq_eq]; ext <;> simp, ?_⟩
          intro s hs ⟨i, j, hij, hm, k, hk1, hk2⟩
          apply hav s hs
          refine ⟨i, j, hij, hm, k + k_q, ?_, ?_⟩
          · have : (γ s).1 - ((k + k_q : ℤ) : ℝ) * (2 * Real.pi) = (γ' s).1 - (k : ℝ) * (2 * Real.pi) := by
              dsimp [γ']; push_cast; ring
            rwa [this]
          · have : (γ s).1 - ((k + k_q : ℤ) : ℝ) * (2 * Real.pi) = (γ' s).1 - (k : ℝ) * (2 * Real.pi) := by
              dsimp [γ']; push_cast; ring
            rwa [this]
        apply hshift_back
        -- Compute the 3-edge filter card mod 2 = 1 at α!
        have hact_all : D.edgeActiveHO a b α ∧ D.edgeActiveHO a c α ∧ D.edgeActiveHO b c α :=
          ⟨h3.imp id (fun hc => le_of_lt (lt_trans hθbc hc)), h3.imp id le_of_lt,
           h3.imp (fun ha => lt_trans ha hθab) le_of_lt⟩
        have hodd3 : ((if ρ < D.edgeR a b hab t_q then 1 else 0) +
            (if ρ < D.edgeR a c hac t_q then 1 else 0) +
            (if ρ < D.edgeR b c hbc t_q then 1 else 0)) % 2 = 1 := by
          let S := @Finset.filter (Fin n × Fin n) (fun ij =>
            ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧
              ρ < D.radAt ij.1 ij.2 h α) (Classical.decPred _) Finset.univ
          have hS_sub : S ⊆ {(a, b), (a, c), (b, c)} := by
            intro ⟨i, j⟩ h; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
            rcases h with ⟨hij, hm, _, _⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            exact (hmemT i j hij).mp hm
          have hS_eq : S = ({(a, b), (a, c), (b, c)} : Finset (Fin n × Fin n)).filter (fun ij => ij ∈ S) := by
            ext x; simp only [Finset.mem_filter]; exact ⟨fun hx => ⟨hS_sub hx, hx⟩, fun hx => hx.2⟩
          have hab_in : (a, b) ∈ S ↔ ρ < D.edgeR a b hab t_q := by
            rw [hcount_mem a b hab, hrad_lift.1]; exact ⟨fun h => h.2.2, fun h => ⟨by simp [T], hact_all.1, h⟩⟩
          have hac_in : (a, c) ∈ S ↔ ρ < D.edgeR a c hac t_q := by
            rw [hcount_mem a c hac, hrad_lift.2.1]; exact ⟨fun h => h.2.2, fun h => ⟨by simp [T], hact_all.2.1, h⟩⟩
          have hbc_in : (b, c) ∈ S ↔ ρ < D.edgeR b c hbc t_q := by
            rw [hcount_mem b c hbc, hrad_lift.2.2]; exact ⟨fun h => h.2.2, fun h => ⟨by simp [T], hact_all.2.2, h⟩⟩
          have hcardS : S.card = (if ρ < D.edgeR a b hab t_q then 1 else 0) +
              (if ρ < D.edgeR a c hac t_q then 1 else 0) +
              (if ρ < D.edgeR b c hbc t_q then 1 else 0) := by
            have hd12 : ((a, b) : Fin n × Fin n) ≠ (a, c) := fun h => ne_of_lt hbc (Prod.mk.inj h).2
            have hd13 : ((a, b) : Fin n × Fin n) ≠ (b, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1
            have hd23 : ((a, c) : Fin n × Fin n) ≠ (b, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1
            rw [hS_eq, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
            by_cases c1 : (a, b) ∈ S <;> by_cases c2 : (a, c) ∈ S <;> by_cases c3 : (b, c) ∈ S <;>
              simp [c1, c2, c3, hab_in.mp, hac_in.mp, hbc_in.mp, hd12, hd13, hd23,
                mt hab_in.mpr, mt hac_in.mpr, mt hbc_in.mpr]
          have hcntS : D.edgeSetAboveCount T (α, ρ) = S.card := by
            simp only [PolarGTDrawing.edgeSetAboveCount, hwa]
            apply congrArg Finset.card; ext x; simp [S]
          rw [PolarGTDrawing.edgeSetAboveParity, hcntS, beq_iff_eq] at hpar_q
          rwa [← hcardS]
        cases htri : D.triOrient a b c hab hbc
        · -- Subcase 3b: triOrient = false => bc < ac < ab on (θ c, θ a + 2π)
          obtain ⟨hbc_ab, hbc_ac, hac_ab, hrc_ab⟩ := D.triangle_order_false hab hbc htri
          have hlt1 : D.edgeR b c hbc t_q < D.edgeR a c hac t_q := hbc_ac t_q ⟨htq_oo.1, le_of_lt htq_oo.2⟩
          have hlt2 : D.edgeR a c hac t_q < D.edgeR a b hab t_q := hac_ab t_q ⟨le_of_lt htq_oo.1, htq_oo.2⟩
          by_cases hlow : ρ < D.edgeR b c hbc t_q
          · -- Straight drop!
            refine hdrop_single t_q ρ hρ_pos hρ₀_lt fun i j hij hm _ => ?_
            have hwt : wrapAngle t_q = α := by rw [htq_eq, wrapAngle_add_int_mul, hwa]
            rw [hwt]
            rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
            · subst hi; subst hj; rw [hrad_lift.1]; linarith
            · subst hi; subst hj; rw [hrad_lift.2.1]; linarith
            · subst hi; subst hj; rw [hrad_lift.2.2]; exact hlow
          · -- Upper corridor: edgeR a c t_q < ρ < edgeR a b t_q!
            push Not at hlow
            have hcorr : D.edgeR a c hac t_q < ρ ∧ ρ < D.edgeR a b hab t_q := by
              have h1' : ¬ ρ < D.edgeR b c hbc t_q := not_lt.mpr hlow
              by_cases h2' : ρ < D.edgeR a c hac t_q
              · by_cases h3' : ρ < D.edgeR a b hab t_q
                · simp [h1', h2', h3'] at hodd3
                · linarith
              · by_cases h3' : ρ < D.edgeR a b hab t_q
                · exact ⟨lt_of_le_of_ne (not_lt.mp h2') hne_ac.symm, h3'⟩
                · simp [h1', h2', h3'] at hodd3
            exact D.triangle_side_origin_corridor_false hab hbc htri hα hρ_pos htq_eq htq_oo hrad_lift hcorr
        · -- Subcase 3a: triOrient = true => ab < ac < bc on (θ c, θ a + 2π)
          obtain ⟨hab_bc, hac_bc, hab_ac, _⟩ := D.triangle_order_true hab hbc htri
          have hlt1 : D.edgeR a b hab t_q < D.edgeR a c hac t_q := hab_ac t_q ⟨le_of_lt htq_oo.1, htq_oo.2⟩
          have hlt2 : D.edgeR a c hac t_q < D.edgeR b c hbc t_q := hac_bc t_q ⟨htq_oo.1, le_of_lt htq_oo.2⟩
          by_cases hlow : ρ < D.edgeR a b hab t_q
          · -- Straight drop!
            refine hdrop_single t_q ρ hρ_pos hρ₀_lt fun i j hij hm _ => ?_
            have hwt : wrapAngle t_q = α := by rw [htq_eq, wrapAngle_add_int_mul, hwa]
            rw [hwt]
            rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
            · subst i; subst j; rw [hrad_lift.1]; exact hlow
            · subst i; subst j; rw [hrad_lift.2.1]; linarith
            · subst i; subst j; rw [hrad_lift.2.2]; linarith
          · -- Upper corridor: edgeR a c t_q < ρ < edgeR b c t_q!
            push Not at hlow
            have hcorr : D.edgeR a c hac t_q < ρ ∧ ρ < D.edgeR b c hbc t_q := by
              have h1' : ¬ ρ < D.edgeR a b hab t_q := not_lt.mpr hlow
              by_cases h2' : ρ < D.edgeR a c hac t_q
              · by_cases h3' : ρ < D.edgeR b c hbc t_q
                · simp [h1', h2', h3'] at hodd3
                · linarith
              · by_cases h3' : ρ < D.edgeR b c hbc t_q
                · exact ⟨lt_of_le_of_ne (not_lt.mp h2') hne_ac.symm, h3'⟩
                · simp [h1', h2', h3'] at hodd3
            exact D.triangle_side_origin_corridor_true hab hbc htri hα hρ_pos htq_eq htq_oo hrad_lift hcorr
  -- General p: nudge horizontally inside an avoiding box to a generic angle wrapAngle(p.1 + δ) ∉ {0, θ a, θ b, θ c}!
  obtain ⟨ε, hε, hbox⟩ := D.exists_box_avoiding_edgeSet T p havoid_p
  let badPts : Finset ℝ := {0, D.θ a, D.θ b, D.θ c}
  let gapR : ℝ → ℝ := fun x =>
    if wrapAngle p.1 < x then x - wrapAngle p.1 else x + 2 * Real.pi - wrapAngle p.1
  have hgapR_pos : ∀ x ∈ badPts, 0 < gapR x := by
    intro x hx; dsimp only [gapR]; split_ifs with hlt
    · linarith
    · have hx0 : 0 ≤ x := by
        simp only [badPts, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact le_rfl
        · exact le_of_lt (D.θ_pos a)
        · exact le_of_lt (D.θ_pos b)
        · exact le_of_lt (D.θ_pos c)
      linarith [(wrapAngle_mem_Ico p.1).2]
  obtain ⟨g0, hg0, hg0_le⟩ := exists_pos_le_all badPts gapR hgapR_pos
  let δ := min (ε / 2) (min (g0 / 2) Real.pi)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hg0) Real.pi_pos)
  have hδ_le_ε : δ ≤ ε := le_trans (min_le_left _ _) (le_of_lt (half_lt_self hε))
  have hδ_lt_g0 : δ < g0 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hg0)
  have hδ_lt_2p : δ < 2 * Real.pi := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith [Real.pi_pos])
  have hnot_bad : ∀ x ∈ badPts, wrapAngle (p.1 + δ) ≠ x := by
    intro x hx heq
    have hgx := hg0_le x hx
    have hwb : wrapAngle (p.1 + δ) =
        if wrapAngle p.1 + δ < 2 * Real.pi then wrapAngle p.1 + δ else wrapAngle p.1 + δ - 2 * Real.pi := by
      have h1 : p.1 + δ = (wrapAngle p.1 + δ) + (⌊p.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by simp [wrapAngle]; ring
      rw [h1, wrapAngle_add_int_mul]
      split_ifs with hlt
      · exact wrapAngle_eq_self ⟨by linarith [(wrapAngle_mem_Ico p.1).1], hlt⟩
      · push Not at hlt
        have h2 : wrapAngle p.1 + δ = (wrapAngle p.1 + δ - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        calc wrapAngle (wrapAngle p.1 + δ)
            = wrapAngle ((wrapAngle p.1 + δ - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi)) := congrArg wrapAngle h2
          _ = wrapAngle (wrapAngle p.1 + δ - 2 * Real.pi) := wrapAngle_add_int_mul _ _
          _ = wrapAngle p.1 + δ - 2 * Real.pi :=
              wrapAngle_eq_self ⟨by linarith, by linarith [(wrapAngle_mem_Ico p.1).2]⟩
    rw [hwb] at heq; dsimp only [gapR] at hgx
    split_ifs at heq hgx <;> linarith
  let α' := wrapAngle (p.1 + δ)
  let k' : ℤ := ⌊(p.1 + δ) / (2 * Real.pi)⌋
  have hα'_eq : p.1 + δ = α' + (k' : ℝ) * (2 * Real.pi) := by simp [α', k', wrapAngle]
  have hav_nudge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (segPath (p.1 + δ, p.2) p t) := by
    intro t ht
    apply hbox _
    · dsimp [segPath]; rw [show (1 - t) * (p.1 + δ) + t * p.1 - p.1 = (1 - t) * δ by ring,
        abs_of_nonneg (by nlinarith [ht.2, hδ_pos])]; nlinarith [ht.1, hδ_le_ε]
    · dsimp [segPath]; rw [show (1 - t) * p.2 + t * p.2 - p.2 = 0 by ring, abs_zero]; linarith
  have hpar_nudge : D.edgeSetAboveParity T (α', p.2) = true := by
    have hconst := D.eulerian_aboveParity_path_const T hT_euler (segPath_continuousOn (p.1 + δ, p.2) p) hav_nudge
      1 ⟨zero_le_one, le_rfl⟩
    rw [segPath_one, segPath_zero, hpar] at hconst
    have hper : D.edgeSetAboveParity T (α', p.2) = D.edgeSetAboveParity T (p.1 + δ, p.2) := by
      simp [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount,
        α', wrapAngle_eq_self (wrapAngle_mem_Ico _)]
    exact hper.trans hconst.symm
  have hav_q' : ¬ D.OnEdgeSet T (α', p.2) := by
    intro ⟨i, j, hij, hm, hon⟩
    apply hav_nudge 0 ⟨le_rfl, zero_le_one⟩
    rw [segPath_zero]
    refine ⟨i, j, hij, hm, ?_⟩
    rw [D.onEdge_iff_wrap hij] at hon ⊢
    have hw : wrapAngle α' = wrapAngle (p.1 + δ) := wrapAngle_eq_self (wrapAngle_mem_Ico (p.1 + δ))
    simpa [hw] using hon
  obtain ⟨γ0, hc0, hp0, h0_orig, h1_0, hav0⟩ := hgeneric α' p.2
    ⟨lt_of_le_of_ne (wrapAngle_mem_Ico _).1 (Ne.symm (hnot_bad 0 (by simp [badPts]))), (wrapAngle_mem_Ico _).2⟩
    (hnot_bad (D.θ a) (by simp [badPts])) (hnot_bad (D.θ b) (by simp [badPts])) (hnot_bad (D.θ c) (by simp [badPts]))
    hp_pos hav_q' hpar_nudge
  -- Shift γ0 by +k' * 2π to end at (p.1 + δ, p.2), then concatenate with segPath (p.1 + δ, p.2) p!
  let γ_sh : ℝ → ℝ × ℝ := fun t => ((γ0 t).1 + (k' : ℝ) * (2 * Real.pi), (γ0 t).2)
  have hγsh_cont : ContinuousOn γ_sh (Set.Icc 0 1) :=
    ContinuousOn.prodMk ((continuous_fst.comp_continuousOn hc0).add continuousOn_const)
      (continuous_snd.comp_continuousOn hc0)
  have hγsh_av : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ_sh t) := by
    intro t ht ⟨i, j, hij, hm, k, hk1, hk2⟩
    apply hav0 t ht
    refine ⟨i, j, hij, hm, k - k', ?_, ?_⟩
    · have : (γ0 t).1 - ((k - k' : ℤ) : ℝ) * (2 * Real.pi) = (γ_sh t).1 - (k : ℝ) * (2 * Real.pi) := by
        dsimp [γ_sh]; push_cast; ring
      rwa [this]
    · have : (γ0 t).1 - ((k - k' : ℤ) : ℝ) * (2 * Real.pi) = (γ_sh t).1 - (k : ℝ) * (2 * Real.pi) := by
        dsimp [γ_sh]; push_cast; ring
      rwa [this]
  have hmatch : γ_sh 1 = segPath (p.1 + δ, p.2) p 0 := by
    rw [segPath_zero]; dsimp [γ_sh]; rw [h1_0]; exact Prod.ext hα'_eq.symm rfl
  refine ⟨concatPath γ_sh (segPath (p.1 + δ, p.2) p),
    concatPath_continuousOn hγsh_cont (segPath_continuousOn _ _) hmatch,
    concatPath_forall (P := fun q => 0 < q.2) hp0 (fun t _ => by dsimp only [segPath]; linarith [hp_pos]),
    by simpa [γ_sh, concatPath_zero, PolarGTDrawing.InPoleRegion] using h0_orig,
    by rw [concatPath_one, segPath_one],
    concatPath_forall (P := fun q => ¬ D.OnEdgeSet T q) hγsh_av hav_nudge⟩

/-- Dual path-connectedness theorem for `Side_Z(T)`: every point `p` with `0 < p.2`,
    `¬ OnEdgeSet T p`, and `edgeSetAboveParity T p = false` connects to `InPoleRegion .infinity`
    avoiding `T` (proved via `D.invert`). -/
theorem PolarGTDrawing.triangle_side_infinity_path {n : ℕ} (D : PolarGTDrawing n)
    {a b c : Fin n} (hab : a < b) (hbc : b < c)
    {p : ℝ × ℝ} (hp_pos : 0 < p.2)
    (havoid_p : ¬ D.OnEdgeSet ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) p)
    (hpar : D.edgeSetAboveParity ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) p = false) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
      D.InPoleRegion .infinity (γ 0) ∧
      γ 1 = p ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ D.OnEdgeSet ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) (γ t) := by
  classical
  have hac := lt_trans hab hbc
  let T : Finset (Sym2 (Fin n)) := {s(a, b), s(a, c), s(b, c)}
  have hinv_onE : ∀ q : ℝ × ℝ, 0 < q.2 → (D.invert.OnEdgeSet T (q.1, q.2⁻¹) ↔ D.OnEdgeSet T q) := by
    intro q _
    exact ⟨fun ⟨i, j, hij, hm, k, h1, h2⟩ => ⟨i, j, hij, hm, k, h1, inv_injective h2⟩,
      fun ⟨i, j, hij, hm, k, h1, h2⟩ => ⟨i, j, hij, hm, k, h1, congr_arg Inv.inv h2⟩⟩
  -- Show D.invert.edgeSetAboveParity T (p.1, p.2⁻¹) = true!
  -- Because active edge count of T at ANY α ∈ [0, 2π) is ODD (1 or 3), and ¬ OnEdgeSet T p implies
  -- every active edge has EITHER p.2 < radAt OR radAt < p.2 (iff p.2⁻¹ < (radAt)⁻¹)!
  have hinv_par : D.invert.edgeSetAboveParity T (p.1, p.2⁻¹) = true := by
    let α := wrapAngle p.1
    have hα := wrapAngle_mem_Ico p.1
    have hmemT : ∀ (i j : Fin n), i < j →
        (s(i, j) ∈ T ↔ (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)) := by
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
    let S_act := @Finset.filter (Fin n × Fin n) (fun ij =>
      ∃ _ : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α) (Classical.decPred _) Finset.univ
    let S_D := @Finset.filter (Fin n × Fin n) (fun ij =>
      ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 α ∧ p.2 < D.radAt ij.1 ij.2 h α)
      (Classical.decPred _) Finset.univ
    let S_I := @Finset.filter (Fin n × Fin n) (fun ij =>
      ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.invert.edgeActiveHO ij.1 ij.2 α ∧ p.2⁻¹ < D.invert.radAt ij.1 ij.2 h α)
      (Classical.decPred _) Finset.univ
    have hrad_pos : ∀ (i j : Fin n) (hij : i < j), D.edgeActiveHO i j α → 0 < D.radAt i j hij α := by
      intro i j hij hact; unfold PolarGTDrawing.radAt; split_ifs with hle
      · exact D.edgeR_pos i j hij (α + 2 * Real.pi) ⟨by linarith [hα.1, D.θ_lt_two_pi j], by linarith⟩
      · exact D.edgeR_pos i j hij α ⟨hact.resolve_left (fun h => hle (le_of_lt h)), by linarith [hα.2, D.θ_pos i]⟩
    have hdisj : Disjoint S_D S_I := by
      rw [Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2
      simp only [S_D, S_I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨hij, _, hact, hlt1⟩; rcases h2 with ⟨_, _, _, hlt2⟩
      rw [D.invert_radAt] at hlt2
      have hgt := (inv_lt_inv₀ hp_pos (hrad_pos i j hij hact)).mp hlt2
      linarith
    have hunion : S_D ∪ S_I = S_act := by
      ext ⟨i, j⟩
      simp only [S_D, S_I, S_act, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hij, hm, ha, _⟩ | ⟨hij, hm, ha, _⟩) <;> exact ⟨hij, hm, ha⟩
      · rintro ⟨hij, hm, ha⟩
        have hne : p.2 ≠ D.radAt i j hij α := by
          intro heq; apply havoid_p
          exact ⟨i, j, hij, hm, (D.onEdge_iff_wrap hij p).mpr ⟨ha.imp le_of_lt id, heq⟩⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hij, hm, ha, hlt⟩
        · exact Or.inr ⟨hij, hm, ha, by rw [D.invert_radAt]; exact (inv_lt_inv₀ hp_pos (hrad_pos i j hij ha)).mpr hgt⟩
    have hact_odd : S_act.card % 2 = 1 := by
      have hθab := D.θ_strictMono hab; have hθbc := D.θ_strictMono hbc
      by_cases h1 : α < D.θ a ∨ D.θ c ≤ α
      · have hset : S_act = {(a, b), (a, c), (b, c)} := by
          ext ⟨i, j⟩
          simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hij, hm, _⟩; exact (hmemT i j hij).mp hm
          · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩)
            · rw [hi, hj]; exact ⟨hab, by simp [T], h1.elim Or.inl (fun hc => Or.inr (le_trans (le_of_lt hθbc) hc))⟩
            · rw [hi, hj]; exact ⟨hac, by simp [T], h1⟩
            · rw [hi, hj]; exact ⟨hbc, by simp [T], h1.elim (fun h => Or.inl (lt_trans h hθab)) Or.inr⟩
        rw [hset, Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt hbc]),
          Finset.card_pair (by simp [ne_of_lt hab])]
      · push Not at h1
        by_cases h2 : α < D.θ b
        · have hset : S_act = {(b, c)} := by
            ext ⟨i, j⟩
            simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hij, hm, ha⟩
              rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
              · rw [hi, hj] at ha; rcases ha with h' | h' <;> linarith
              · rw [hi, hj] at ha; rcases ha with h' | h' <;> linarith
              · exact ⟨hi, hj⟩
            · rintro ⟨hi, hj⟩; rw [hi, hj]; exact ⟨hbc, by simp [T], Or.inl h2⟩
          rw [hset, Finset.card_singleton]
        · push Not at h2
          have hset : S_act = {(a, b)} := by
            ext ⟨i, j⟩
            simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hij, hm, ha⟩
              rcases (hmemT i j hij).mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
              · exact ⟨hi, hj⟩
              · rw [hi, hj] at ha; rcases ha with h' | h' <;> linarith
              · rw [hi, hj] at ha; rcases ha with h' | h' <;> linarith
            · rintro ⟨hi, hj⟩; rw [hi, hj]; exact ⟨hab, by simp [T], Or.inr h2⟩
          rw [hset, Finset.card_singleton]
    have hsum : S_D.card + S_I.card = S_act.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcntD : D.edgeSetAboveCount T p = S_D.card := by
      simp only [PolarGTDrawing.edgeSetAboveCount]; apply congrArg Finset.card; ext x; simp [S_D, α]
    have hcntI : D.invert.edgeSetAboveCount T (p.1, p.2⁻¹) = S_I.card := by
      simp only [PolarGTDrawing.edgeSetAboveCount]; apply congrArg Finset.card; ext x; simp [S_I, α]
    rw [PolarGTDrawing.edgeSetAboveParity, hcntD, beq_eq_false_iff_ne] at hpar
    rw [PolarGTDrawing.edgeSetAboveParity, hcntI, beq_iff_eq]
    omega
  obtain ⟨γ', hc', hp', h0', h1', hav'⟩ :=
    D.invert.triangle_side_origin_path hab hbc (inv_pos.mpr hp_pos)
      (mt (hinv_onE p hp_pos).mp havoid_p) hinv_par
  let γ : ℝ → ℝ × ℝ := fun t => ((γ' t).1, ((γ' t).2)⁻¹)
  refine ⟨γ,
    ContinuousOn.prodMk (continuous_fst.comp_continuousOn hc')
      ((continuous_snd.comp_continuousOn hc').inv₀ (fun t ht => ne_of_gt (hp' t ht))),
    fun t ht => inv_pos.mpr (hp' t ht), ?_, ?_, ?_⟩
  · refine ⟨fun u => (inv_lt_inv₀ (inv_pos.mpr (hp' 0 ⟨le_rfl, zero_le_one⟩)) (D.r_pos u)).mp
        (by simpa [PolarGTDrawing.invert, inv_inv] using h0'.2.1 u),
      fun i j hij t ht => (inv_lt_inv₀ (inv_pos.mpr (hp' 0 ⟨le_rfl, zero_le_one⟩)) (D.edgeR_pos i j hij t ht)).mp
        (by simpa [PolarGTDrawing.invert, inv_inv] using h0'.2.2 i j hij t ht)⟩
  · simp [γ, h1', inv_inv]
  · intro t ht hon
    apply hav' t ht
    have h := (hinv_onE (γ t) (inv_pos.mpr (hp' t ht))).mpr hon
    simpa [γ, inv_inv] using h

/-- Unordered wrapper for `triangle_side_origin_path` and `triangle_side_infinity_path`. -/
lemma PolarGTDrawing.triangle_side_paths_unordered {n : ℕ} (D : PolarGTDrawing n)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {p : ℝ × ℝ} (hp_pos : 0 < p.2)
    (havoid_p : ¬ D.OnEdgeSet ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) p) :
    (D.edgeSetAboveParity ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) p = true →
      ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
        D.InPoleRegion .origin (γ 0) ∧ γ 1 = p ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ¬ D.OnEdgeSet ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) (γ t)) ∧
    (D.edgeSetAboveParity ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) p = false →
      ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
        D.InPoleRegion .infinity (γ 0) ∧ γ 1 = p ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ¬ D.OnEdgeSet ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) (γ t)) := by
  let S3 : Finset (Fin n) := {u, v, w}
  have hS3 : S3.card = 3 := by simp [S3, huv, huw, hvw]
  let e3 : Fin 3 ↪o Fin n := S3.orderEmbOfFin hS3
  have h01 : e3 0 < e3 1 := e3.strictMono (by decide)
  have h12 : e3 1 < e3 2 := e3.strictMono (by decide)
  have hTeq : ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) =
      {s(e3 0, e3 1), s(e3 0, e3 2), s(e3 1, e3 2)} := by
    have hsurj : ({u, v, w} : Finset (Fin n)) = {e3 0, e3 1, e3 2} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S3 hS3 _
      · change S3.card ≤ ({e3 0, e3 1, e3 2} : Finset (Fin n)).card
        rw [hS3, Finset.card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt (lt_trans h01 h12)]),
          Finset.card_pair (ne_of_lt h12)]
    ext e; induction e using Sym2.ind with
    | _ r t =>
      have hiff : ∀ {z1 z2 z3 : Fin n}, z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
          (s(r, t) ∈ ({s(z1, z2), s(z1, z3), s(z2, z3)} : Finset (Sym2 (Fin n))) ↔
            r ≠ t ∧ r ∈ ({z1, z2, z3} : Finset (Fin n)) ∧ t ∈ ({z1, z2, z3} : Finset (Fin n))) := by
        intro z1 z2 z3 n1 n2 n3
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
            first | exact ⟨by assumption, by simp, by simp⟩ | exact ⟨Ne.symm (by assumption), by simp, by simp⟩
        · rintro ⟨hrt, (rfl | rfl | rfl), (rfl | rfl | rfl)⟩ <;> first | exact absurd rfl hrt | simp
      rw [hiff huv huw hvw, hiff (ne_of_lt h01) (ne_of_lt (lt_trans h01 h12)) (ne_of_lt h12), hsurj]
  rw [hTeq] at havoid_p ⊢
  exact ⟨D.triangle_side_origin_path h01 h12 hp_pos havoid_p,
    D.triangle_side_infinity_path h01 h12 hp_pos havoid_p⟩

/-! ## 3. Pole-Triangular-Face Equivalence, Vertex Deletion, and Cycle Insertion -/

lemma PolarGTDrawing.triangle_eulerian_and_poles_unordered {n : ℕ} (D : PolarGTDrawing n)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (∀ z : Fin n, Even (edgeDegree ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) z)) ∧
    (∀ q : ℝ × ℝ, D.InPoleRegion .origin q →
      D.edgeSetAboveParity ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) q = true) ∧
    (∀ q : ℝ × ℝ, D.InPoleRegion .infinity q →
      D.edgeSetAboveParity ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) q = false) := by
  let S3 : Finset (Fin n) := {u, v, w}
  have hS3 : S3.card = 3 := by simp [S3, huv, huw, hvw]
  let e3 : Fin 3 ↪o Fin n := S3.orderEmbOfFin hS3
  have h01 : e3 0 < e3 1 := e3.strictMono (by decide)
  have h12 : e3 1 < e3 2 := e3.strictMono (by decide)
  have hTeq : ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) =
      {s(e3 0, e3 1), s(e3 0, e3 2), s(e3 1, e3 2)} := by
    have hsurj : ({u, v, w} : Finset (Fin n)) = {e3 0, e3 1, e3 2} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S3 hS3 _
      · change S3.card ≤ ({e3 0, e3 1, e3 2} : Finset (Fin n)).card
        rw [hS3, Finset.card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt (lt_trans h01 h12)]),
          Finset.card_pair (ne_of_lt h12)]
    ext e; induction e using Sym2.ind with
    | _ r t =>
      have hiff : ∀ {z1 z2 z3 : Fin n}, z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
          (s(r, t) ∈ ({s(z1, z2), s(z1, z3), s(z2, z3)} : Finset (Sym2 (Fin n))) ↔
            r ≠ t ∧ r ∈ ({z1, z2, z3} : Finset (Fin n)) ∧ t ∈ ({z1, z2, z3} : Finset (Fin n))) := by
        intro z1 z2 z3 n1 n2 n3
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
            first | exact ⟨by assumption, by simp, by simp⟩ | exact ⟨Ne.symm (by assumption), by simp, by simp⟩
        · rintro ⟨hrt, (rfl | rfl | rfl), (rfl | rfl | rfl)⟩ <;> first | exact absurd rfl hrt | simp
      rw [hiff huv huw hvw, hiff (ne_of_lt h01) (ne_of_lt (lt_trans h01 h12)) (ne_of_lt h12), hsurj]
  rw [hTeq]
  exact ⟨triangle_eulerian h01 h12,
    fun q hq => (D.triangle_aboveParity_pole h01 h12 q).1 hq,
    fun q hq => (D.triangle_aboveParity_pole h01 h12 q).2 hq⟩

/-- Sufficiency: if every off-triangle point of `E \ T` and every non-triangle vertex has
    `edgeSetAboveParity T = false`, then `T = {v, w, x}` is the `.origin`-pole triangular face. -/
lemma PolarGTDrawing.isPoleTriangularFace_origin_of_aboveParity {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {v w x : Fin n}
    (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x)
    (he1 : s(v, w) ∈ E) (he2 : s(v, x) ∈ E) (he3 : s(w, x) ∈ E)
    (hfalse : ∀ p : ℝ × ℝ, 0 < p.2 →
      (D.OnEdgeSet (E \ {s(v, w), s(v, x), s(w, x)}) p ∨
        ∃ u : Fin n, u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ D.OnVertex u p) →
      ¬ D.OnEdgeSet ({s(v, w), s(v, x), s(w, x)} : Finset (Sym2 (Fin n))) p →
      D.edgeSetAboveParity ({s(v, w), s(v, x), s(w, x)} : Finset (Sym2 (Fin n))) p = false) :
    D.IsPoleTriangularFace .origin E v w x := by
  refine ⟨hvw, hvx, hwx, he1, he2, he3, fun p hp γ hcont hpos h0 h1 => ?_⟩
  by_contra hno; push Not at hno
  obtain ⟨hTeul, hTorig, _⟩ := D.triangle_eulerian_and_poles_unordered hvw hvx hwx
  have hc := D.eulerian_aboveParity_path_const _ hTeul hcont hno 1 ⟨zero_le_one, le_rfl⟩
  rw [h1, hTorig (γ 0) h0,
    hfalse p (h1 ▸ hpos 1 ⟨zero_le_one, le_rfl⟩) hp (h1 ▸ hno 1 ⟨zero_le_one, le_rfl⟩)] at hc
  exact Bool.false_ne_true hc

/-- Necessity (via `triangle_side_paths_unordered`): on the `.origin`-pole triangular face `T`,
    every off-triangle point of `E \ T` or non-triangle vertex has `edgeSetAboveParity T = false`. -/
lemma PolarGTDrawing.aboveParity_false_of_isPoleTriangularFace_origin {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {v w x : Fin n}
    (hface : D.IsPoleTriangularFace .origin E v w x)
    {p : ℝ × ℝ} (hp_pos : 0 < p.2)
    (hp : D.OnEdgeSet (E \ {s(v, w), s(v, x), s(w, x)}) p ∨
      ∃ u : Fin n, u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ D.OnVertex u p)
    (hav : ¬ D.OnEdgeSet ({s(v, w), s(v, x), s(w, x)} : Finset (Sym2 (Fin n))) p) :
    D.edgeSetAboveParity ({s(v, w), s(v, x), s(w, x)} : Finset (Sym2 (Fin n))) p = false := by
  rcases hface with ⟨hvw, hvx, hwx, _, _, _, hsep⟩
  cases h : D.edgeSetAboveParity ({s(v, w), s(v, x), s(w, x)} : Finset (Sym2 (Fin n))) p
  · rfl
  · exfalso
    obtain ⟨γ, hcont, hpos, h0, h1, hno⟩ :=
      (D.triangle_side_paths_unordered hvw hvx hwx hp_pos hav).1 h
    obtain ⟨t, ht, hon⟩ := hsep p hp γ hcont hpos h0 h1
    exact hno t ht hon

/-- Helper: vertex `u ∉ {p1, p2, p3}` does not lie on triangle `{p1, p2, p3}`. -/
lemma PolarGTDrawing.vertex_not_on_triangle {n : ℕ} (D : PolarGTDrawing n)
    {u p1 p2 p3 : Fin n} (h1 : u ≠ p1) (h2 : u ≠ p2) (h3 : u ≠ p3) :
    ¬ D.OnEdgeSet ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) (D.θ u, D.r u) := by
  rintro ⟨i, j, hij, hm, hon⟩
  have hni : i ≠ u := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact h1.symm | exact h2.symm | exact h3.symm
  have hnj : j ≠ u := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact h1.symm | exact h2.symm | exact h3.symm
  rw [D.onEdge_iff_wrap hij, wrapAngle_eq_self ⟨le_of_lt (D.θ_pos u), D.θ_lt_two_pi u⟩] at hon
  rcases lt_or_gt_of_ne hni.symm with hui | hiu
  · simp only [PolarGTDrawing.radAt, le_of_lt (D.θ_strictMono hui), ↓reduceIte] at hon
    exact (D.avoid_vertex i j hij u hni.symm hnj.symm).1 hui hon.2.symm
  · have hnot : ¬ D.θ u ≤ D.θ i := not_le.mpr (D.θ_strictMono hiu)
    have hju : j < u := by
      rcases hon.1 with h' | h'
      · exact absurd h' hnot
      · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne h' (fun he => hnj (D.θ_strictMono.injective he)))
    simp only [PolarGTDrawing.radAt, hnot, ↓reduceIte] at hon
    exact (D.avoid_vertex i j hij u hni.symm hnj.symm).2 hju hon.2.symm

/-- If an edge `s(a, b)` does not cross any edge of triangle `T = {p1, p2, p3}`, and one endpoint
    `u ∈ {a, b}` lies outside `{p1, p2, p3}`, then every point `q` on `s(a, b)` that is not on `T`
    has the same `edgeSetAboveParity T` as `(D.θ u, D.r u)`. -/
lemma PolarGTDrawing.edge_noncrossing_triangle_aboveParity {n : ℕ} (D : PolarGTDrawing n)
    {p1 p2 p3 a b u : Fin n} (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hab : a < b) (hu_end : u = a ∨ u = b)
    (hu1 : u ≠ p1) (hu2 : u ≠ p2) (hu3 : u ≠ p3)
    (hnc1 : ¬ D.crossSystem.crosses s(a, b) s(p1, p2))
    (hnc2 : ¬ D.crossSystem.crosses s(a, b) s(p1, p3))
    (hnc3 : ¬ D.crossSystem.crosses s(a, b) s(p2, p3))
    {q : ℝ × ℝ} (hq_on : D.OnEdge a b hab q)
    (hq_not : ¬ D.OnEdgeSet ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) q) :
    D.edgeSetAboveParity ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) q =
    D.edgeSetAboveParity ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) (D.θ u, D.r u) := by
  let T : Finset (Sym2 (Fin n)) := {s(p1, p2), s(p1, p3), s(p2, p3)}
  have hTeul := (D.triangle_eulerian_and_poles_unordered h12 h13 h23).1
  rcases hq_on with ⟨kq, hkq_in, hkq_eq⟩
  let tq := q.1 - (kq : ℝ) * (2 * Real.pi)
  have hpar_shift : D.edgeSetAboveParity T q = D.edgeSetAboveParity T (tq, D.edgeR a b hab tq) := by
    have hq_eq : q = (q.1, D.edgeR a b hab tq) := Prod.ext rfl hkq_eq
    have hw : wrapAngle tq = wrapAngle q.1 := wrapAngle_sub_int_mul q.1 kq
    rw [hq_eq]
    unfold PolarGTDrawing.edgeSetAboveParity PolarGTDrawing.edgeSetAboveCount
    dsimp only; rw [hw]
  rw [hpar_shift]
  -- Every strictly interior point (t, edgeR a b t) (t ∈ (θ b, θ a + 2π)) avoids T!
  have hint_av : ∀ t ∈ Set.Ioo (D.θ b) (D.θ a + 2 * Real.pi), ¬ D.OnEdgeSet T (t, D.edgeR a b hab t) := by
    intro t ht ⟨i, j, hij, hmem, hon⟩
    have hwt1 := (D.onEdge_iff_wrap hab (t, D.edgeR a b hab t)).mp
      ⟨0, by simpa using ⟨le_of_lt ht.1, le_of_lt ht.2⟩, by simp⟩
    have hwt2 := (D.onEdge_iff_wrap hij (t, D.edgeR a b hab t)).mp hon
    have hne_pair : a ≠ i ∨ b ≠ j := by
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hu_end with rfl | rfl <;>
        (rcases hmem with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          first | exact hu1 hA | exact hu2 hA | exact hu3 hA | exact hu1 hB | exact hu2 hB | exact hu3 hB)
    by_cases hadj : a = i ∨ a = j ∨ b = i ∨ b = j
    · have hnot_end : ¬ ((wrapAngle t = D.θ a ∨ wrapAngle t = D.θ b) ∧
          (wrapAngle t = D.θ i ∨ wrapAngle t = D.θ j)) := by
        rintro ⟨he1, _⟩
        have h1 : t = wrapAngle t + (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by simp [wrapAngle]
        have h2p : 0 < 2 * Real.pi := by positivity
        rcases he1 with ha' | hb'
        · have hk_lo : (0 : ℝ) < (⌊t / (2 * Real.pi)⌋ : ℝ) := by
            have hta : 0 < t - D.θ a := by linarith [ht.1, D.θ_strictMono hab]
            nlinarith [h1, ha', h2p, hta]
          have hk_hi : (⌊t / (2 * Real.pi)⌋ : ℝ) < 1 := by
            have hta : t - D.θ a < 2 * Real.pi := by linarith [ht.2]
            nlinarith [h1, ha', h2p, hta]
          have h1' : (0 : ℤ) < ⌊t / (2 * Real.pi)⌋ := by exact_mod_cast hk_lo
          have h2' : ⌊t / (2 * Real.pi)⌋ < (1 : ℤ) := by exact_mod_cast hk_hi
          omega
        · have hk_lo : (0 : ℝ) < (⌊t / (2 * Real.pi)⌋ : ℝ) := by
            have htb : 0 < t - D.θ b := by linarith [ht.1]
            nlinarith [h1, hb', h2p, htb]
          have hk_hi : (⌊t / (2 * Real.pi)⌋ : ℝ) < 1 := by
            have htb : t - D.θ b < 2 * Real.pi := by linarith [ht.2, D.θ_strictMono hab]
            nlinarith [h1, hb', h2p, htb]
          have h1' : (0 : ℤ) < ⌊t / (2 * Real.pi)⌋ := by exact_mod_cast hk_lo
          have h2' : ⌊t / (2 * Real.pi)⌋ < (1 : ℤ) := by exact_mod_cast hk_hi
          omega
      exact D.adj_disjoint a b hab i j hij hne_pair hadj (wrapAngle t) (wrapAngle_mem_Ico t)
        hwt1.1 hwt2.1 hnot_end (hwt1.2.symm.trans hwt2.2)
    · push Not at hadj
      have hcr : D.crossSystem.crosses s(a, b) s(i, j) :=
        ⟨a, b, hab, i, j, hij, rfl, rfl, hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2,
          wrapAngle t, wrapAngle_mem_Ico t, hwt1.1, hwt2.1, hwt1.2.symm.trans hwt2.2⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h <;> rw [h] at hcr
      · exact hnc1 hcr
      · exact hnc2 hcr
      · exact hnc3 hcr
  -- Also (tq, edgeR a b tq) avoids T (since q avoids T)!
  have hnot_tq : ¬ D.OnEdgeSet T (tq, D.edgeR a b hab tq) := by
    rintro ⟨i, j, hij, hm, hon⟩; apply hq_not
    refine ⟨i, j, hij, hm, ?_⟩
    rw [D.onEdge_iff_wrap hij] at hon ⊢
    rwa [show wrapAngle tq = wrapAngle q.1 from wrapAngle_sub_int_mul q.1 kq, ← hkq_eq] at hon
  -- Walk along edgeR a b from tq to the u-endpoint (θ a + 2π if u = a, θ b if u = b)!
  rcases hu_end with hu_eq | hu_eq
  · -- u = a: endpoint is t_end = D.θ a + 2π!
    subst u
    have hnot_end : ¬ D.OnEdgeSet T (D.θ a + 2 * Real.pi, D.edgeR a b hab (D.θ a + 2 * Real.pi)) := by
      rw [D.edgeR_end a b hab]; rintro ⟨i, j, hij, hm, hon⟩
      apply D.vertex_not_on_triangle hu1 hu2 hu3
      refine ⟨i, j, hij, hm, ?_⟩
      rw [D.onEdge_iff_wrap hij] at hon ⊢
      have : wrapAngle (D.θ a + 2 * Real.pi) = wrapAngle (D.θ a) := by
        have h1 : D.θ a + 2 * Real.pi = D.θ a + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [h1, wrapAngle_add_int_mul]
      rwa [this] at hon
    let γ : ℝ → ℝ × ℝ := fun s =>
      let t := (1 - s) * tq + s * (D.θ a + 2 * Real.pi)
      (t, D.edgeR a b hab t)
    have hlin : ContinuousOn (fun s : ℝ => (1 - s) * tq + s * (D.θ a + 2 * Real.pi)) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hcont : ContinuousOn γ (Set.Icc 0 1) :=
      ContinuousOn.prodMk hlin ((D.edgeR_cont a b hab).comp hlin (fun s hs =>
        ⟨by nlinarith [hs.1, hs.2, hkq_in.1, hkq_in.2], by nlinarith [hs.1, hs.2, hkq_in.1, hkq_in.2]⟩))
    have hav : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ s) := by
      intro s hs
      by_cases h0 : s = 0
      · subst h0; simpa [γ] using hnot_tq
      · by_cases h1 : s = 1
        · subst h1; simpa [γ] using hnot_end
        · by_cases heq : tq = D.θ a + 2 * Real.pi
          · have : (1 - s) * tq + s * (D.θ a + 2 * Real.pi) = D.θ a + 2 * Real.pi := by rw [heq]; ring
            dsimp [γ]; rw [this]; exact hnot_end
          · have hlt : tq < D.θ a + 2 * Real.pi := lt_of_le_of_ne hkq_in.2 heq
            have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
            have hs1 : s < 1 := lt_of_le_of_ne hs.2 h1
            exact hint_av _ ⟨by nlinarith [hkq_in.1], by nlinarith⟩
    have hc := D.eulerian_aboveParity_path_const T hTeul hcont hav 1 ⟨zero_le_one, le_rfl⟩
    simp only [γ, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, D.edgeR_end a b hab] at hc
    rw [← hc]
    simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount]
    have : wrapAngle (D.θ a + 2 * Real.pi) = wrapAngle (D.θ a) := by
      have h1 : D.θ a + 2 * Real.pi = D.θ a + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [h1, wrapAngle_add_int_mul]
    rw [this]
  · -- u = b: endpoint is t_end = D.θ b!
    subst u
    have hnot_end : ¬ D.OnEdgeSet T (D.θ b, D.edgeR a b hab (D.θ b)) := by
      rw [D.edgeR_start a b hab]; exact D.vertex_not_on_triangle hu1 hu2 hu3
    let γ : ℝ → ℝ × ℝ := fun s =>
      let t := (1 - s) * tq + s * D.θ b
      (t, D.edgeR a b hab t)
    have hlin : ContinuousOn (fun s : ℝ => (1 - s) * tq + s * D.θ b) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hcont : ContinuousOn γ (Set.Icc 0 1) :=
      ContinuousOn.prodMk hlin ((D.edgeR_cont a b hab).comp hlin (fun s hs =>
        ⟨by nlinarith [hs.1, hs.2, hkq_in.1, hkq_in.2], by nlinarith [hs.1, hs.2, hkq_in.1, hkq_in.2]⟩))
    have hav : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ s) := by
      intro s hs
      by_cases h0 : s = 0
      · subst h0; simpa [γ] using hnot_tq
      · by_cases h1 : s = 1
        · subst h1; simpa [γ] using hnot_end
        · by_cases heq : tq = D.θ b
          · have : (1 - s) * tq + s * D.θ b = D.θ b := by rw [heq]; ring
            dsimp [γ]; rw [this]; exact hnot_end
          · have hgt : D.θ b < tq := lt_of_le_of_ne hkq_in.1 (Ne.symm heq)
            have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
            have hs1 : s < 1 := lt_of_le_of_ne hs.2 h1
            exact hint_av _ ⟨by nlinarith, by nlinarith [hkq_in.2]⟩
    have hc := D.eulerian_aboveParity_path_const T hTeul hcont hav 1 ⟨zero_le_one, le_rfl⟩
    simp only [γ, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, D.edgeR_start a b hab] at hc
    exact hc.symm

/-- Deleting a pole-cell vertex `v` along an uncrossed edge `vw` makes `w` incident with the
    same pole cell in `D.deleteVertex v`. -/
lemma PolarGTDrawing.deleteVertex_incidentWithPoleCell_origin {m : ℕ}
    (D : PolarGTDrawing (m + 1)) {v : Fin (m + 1)} {w' : Fin m}
    (hv : D.IncidentWithPoleCell .origin v)
    (hvw : IsUncrossed D.crossSystem v (v.succAbove w')) :
    (D.deleteVertex v).IncidentWithPoleCell .origin w' := by
  let w := v.succAbove w'
  have hne_vw : v ≠ w := (Fin.succAbove_ne v w').symm
  rcases hv with ⟨γ_raw, hc_raw, hp_raw, h0_raw, ⟨k_v, hk1, hk2⟩, hav_raw⟩
  let γ1 : ℝ → ℝ × ℝ := fun t => ((γ_raw t).1 - (k_v : ℝ) * (2 * Real.pi), (γ_raw t).2)
  have hγ1_cont : ContinuousOn γ1 (Set.Icc 0 1) :=
    ContinuousOn.prodMk ((continuous_fst.comp_continuousOn hc_raw).sub continuousOn_const)
      (continuous_snd.comp_continuousOn hc_raw)
  have hγ1_1 : γ1 1 = (D.θ v, D.r v) := Prod.ext (by dsimp [γ1]; linarith [hk1]) hk2
  have hγ1_0 : (D.deleteVertex v).InPoleRegion .origin (γ1 0) :=
    ⟨h0_raw.1, fun u => h0_raw.2.1 (v.succAbove u),
      fun i j hij t ht => h0_raw.2.2 (v.succAbove i) (v.succAbove j) (Fin.strictMono_succAbove v hij) t ht⟩
  have hγ1_av : ∀ t ∈ Set.Ico (0 : ℝ) 1, ¬ D.OnDrawing (γ1 t) := by
    intro t ht hon; apply hav_raw t ht
    rcases hon with ⟨u, k, h1, h2⟩ | ⟨i, j, hij, k, h1, h2⟩
    · left; refine ⟨u, k + k_v, ?_, h2⟩
      dsimp [γ1] at h1; push_cast; linarith
    · right; refine ⟨i, j, hij, k + k_v, ?_, ?_⟩
      · have : (γ_raw t).1 - ((k + k_v : ℤ) : ℝ) * (2 * Real.pi) = (γ1 t).1 - (k : ℝ) * (2 * Real.pi) := by
          dsimp [γ1]; push_cast; ring
        rwa [this]
      · have : (γ_raw t).1 - ((k + k_v : ℤ) : ℝ) * (2 * Real.pi) = (γ1 t).1 - (k : ℝ) * (2 * Real.pi) := by
          dsimp [γ1]; push_cast; ring
        rwa [this]
  have hnot_v_del : ¬ (D.deleteVertex v).OnDrawing (D.θ v, D.r v) := by
    rintro (⟨u', k, h1, _⟩ | ⟨i', j', hij', hon⟩)
    · have hne_u : v.succAbove u' ≠ v := Fin.succAbove_ne v u'
      have hwu : wrapAngle (D.θ v) = wrapAngle (D.θ (v.succAbove u')) := by
        have h1' : D.θ v = D.θ (v.succAbove u') + (k : ℝ) * (2 * Real.pi) := h1
        rw [h1', wrapAngle_add_int_mul]
      rw [wrapAngle_eq_self ⟨le_of_lt (D.θ_pos v), D.θ_lt_two_pi v⟩,
        wrapAngle_eq_self ⟨le_of_lt (D.θ_pos _), D.θ_lt_two_pi _⟩] at hwu
      exact hne_u (D.θ_strictMono.injective hwu.symm)
    · have hij : v.succAbove i' < v.succAbove j' := Fin.strictMono_succAbove v hij'
      have hni : v.succAbove i' ≠ v := Fin.succAbove_ne v i'
      have hnj : v.succAbove j' ≠ v := Fin.succAbove_ne v j'
      have honD : D.OnEdge (v.succAbove i') (v.succAbove j') hij (D.θ v, D.r v) := hon
      rw [D.onEdge_iff_wrap hij, wrapAngle_eq_self ⟨le_of_lt (D.θ_pos v), D.θ_lt_two_pi v⟩] at honD
      rcases lt_or_gt_of_ne hni.symm with hvi | hiv
      · simp only [PolarGTDrawing.radAt, le_of_lt (D.θ_strictMono hvi), ↓reduceIte] at honD
        exact (D.avoid_vertex _ _ hij v hni.symm hnj.symm).1 hvi honD.2.symm
      · have hnot : ¬ D.θ v ≤ D.θ (v.succAbove i') := not_le.mpr (D.θ_strictMono hiv)
        have hjv : v.succAbove j' < v := by
          rcases honD.1 with h' | h'
          · exact absurd h' hnot
          · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne h' (fun he => hnj (D.θ_strictMono.injective he)))
        simp only [PolarGTDrawing.radAt, hnot, ↓reduceIte] at honD
        exact (D.avoid_vertex _ _ hij v hni.symm hnj.symm).2 hjv honD.2.symm
  -- Interior of edge s(v, w) avoids (D.deleteVertex v).OnDrawing!
  have hint_del_av : ∀ (a b : Fin (m + 1)) (hab : a < b), s(a, b) = s(v, w) →
      ∀ t ∈ Set.Ioo (D.θ b) (D.θ a + 2 * Real.pi),
      ¬ (D.deleteVertex v).OnDrawing (t, D.edgeR a b hab t) := by
    intro a b hab heq t ht hon
    have hnot_end_ab : wrapAngle t ≠ D.θ a ∧ wrapAngle t ≠ D.θ b := by
      have h1 : t = wrapAngle t + (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by simp [wrapAngle]
      have h2p : 0 < 2 * Real.pi := by positivity
      constructor <;> intro he
      · have hk_lo : (0 : ℝ) < (⌊t / (2 * Real.pi)⌋ : ℝ) := by
          have hta : 0 < t - D.θ a := by linarith [ht.1, D.θ_strictMono hab]
          nlinarith [h1, he, h2p, hta]
        have hk_hi : (⌊t / (2 * Real.pi)⌋ : ℝ) < 1 := by
          have hta : t - D.θ a < 2 * Real.pi := by linarith [ht.2]
          nlinarith [h1, he, h2p, hta]
        have h1' : (0 : ℤ) < ⌊t / (2 * Real.pi)⌋ := by exact_mod_cast hk_lo
        have h2' : ⌊t / (2 * Real.pi)⌋ < (1 : ℤ) := by exact_mod_cast hk_hi
        omega
      · have hk_lo : (0 : ℝ) < (⌊t / (2 * Real.pi)⌋ : ℝ) := by
          have htb : 0 < t - D.θ b := by linarith [ht.1]
          nlinarith [h1, he, h2p, htb]
        have hk_hi : (⌊t / (2 * Real.pi)⌋ : ℝ) < 1 := by
          have htb : t - D.θ b < 2 * Real.pi := by linarith [ht.2, D.θ_strictMono hab]
          nlinarith [h1, he, h2p, htb]
        have h1' : (0 : ℤ) < ⌊t / (2 * Real.pi)⌋ := by exact_mod_cast hk_lo
        have h2' : ⌊t / (2 * Real.pi)⌋ < (1 : ℤ) := by exact_mod_cast hk_hi
        omega
    have hwt1 := (D.onEdge_iff_wrap hab (t, D.edgeR a b hab t)).mp
      ⟨0, by simpa using ⟨le_of_lt ht.1, le_of_lt ht.2⟩, by simp⟩
    rcases hon with ⟨u', k, h1, h2⟩ | ⟨i', j', hij', hon_e⟩
    · let u := v.succAbove u'
      have hwu : wrapAngle t = D.θ u := by
        have h1' : t = D.θ u + (k : ℝ) * (2 * Real.pi) := h1
        rw [h1', wrapAngle_add_int_mul, wrapAngle_eq_self ⟨le_of_lt (D.θ_pos u), D.θ_lt_two_pi u⟩]
      have hua : u ≠ a := fun h => hnot_end_ab.1 (hwu.trans (congrArg D.θ h))
      have hub : u ≠ b := fun h => hnot_end_ab.2 (hwu.trans (congrArg D.θ h))
      rw [hwu, h2] at hwt1
      rcases lt_or_gt_of_ne hua with hlt | hgt
      · simp only [PolarGTDrawing.radAt, le_of_lt (D.θ_strictMono hlt), ↓reduceIte] at hwt1
        exact (D.avoid_vertex a b hab u hua hub).1 hlt hwt1.2.symm
      · have hnot : ¬ D.θ u ≤ D.θ a := not_le.mpr (D.θ_strictMono hgt)
        have hbu : b < u := by
          rcases hwt1.1 with h' | h'
          · exact absurd h' hnot
          · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne h' (fun he => hub (D.θ_strictMono.injective he.symm)))
        simp only [PolarGTDrawing.radAt, hnot, ↓reduceIte] at hwt1
        exact (D.avoid_vertex a b hab u hua hub).2 hbu hwt1.2.symm
    · let i := v.succAbove i'; let j := v.succAbove j'
      have hij : i < j := Fin.strictMono_succAbove v hij'
      have hni : i ≠ v := Fin.succAbove_ne v i'
      have hnj : j ≠ v := Fin.succAbove_ne v j'
      have hwt2 := (D.onEdge_iff_wrap hij (t, D.edgeR a b hab t)).mp hon_e
      have hne_pair : a ≠ i ∨ b ≠ j := by
        by_contra h; push Not at h; rcases h with ⟨hai, hbj⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hni (hai.symm.trans h1)
        · exact hnj (hbj.symm.trans h2)
      by_cases hadj : a = i ∨ a = j ∨ b = i ∨ b = j
      · exact D.adj_disjoint a b hab i j hij hne_pair hadj (wrapAngle t) (wrapAngle_mem_Ico t)
          hwt1.1 hwt2.1 (fun ⟨h1', _⟩ => h1'.elim hnot_end_ab.1 hnot_end_ab.2) (hwt1.2.symm.trans hwt2.2)
      · push Not at hadj
        exact hvw.2 s(i, j) (heq ▸ ⟨a, b, hab, i, j, hij, rfl, rfl, hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2,
          wrapAngle t, wrapAngle_mem_Ico t, hwt1.1, hwt2.1, hwt1.2.symm.trans hwt2.2⟩)
  -- Build edge path γ2 from (D.θ v, D.r v) to w' depending on whether w < v or v < w!
  rcases lt_or_gt_of_ne hne_vw.symm with hwv | hvw'
  · -- w < v: t runs from D.θ v to D.θ w + 2π
    let γ2 : ℝ → ℝ × ℝ := fun u =>
      let t := (1 - u) * D.θ v + u * (D.θ w + 2 * Real.pi)
      (t, D.edgeR w v hwv t)
    have hlin : ContinuousOn (fun u : ℝ => (1 - u) * D.θ v + u * (D.θ w + 2 * Real.pi)) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hmap : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (1 - u) * D.θ v + u * (D.θ w + 2 * Real.pi) ∈ Set.Icc (D.θ v) (D.θ w + 2 * Real.pi) := fun u hu =>
      ⟨by nlinarith [hu.1, hu.2, D.θ_pos w, D.θ_lt_two_pi v],
       by nlinarith [hu.1, hu.2, D.θ_pos w, D.θ_lt_two_pi v]⟩
    have hγ2_cont : ContinuousOn γ2 (Set.Icc 0 1) :=
      ContinuousOn.prodMk hlin ((D.edgeR_cont w v hwv).comp hlin hmap)
    have hmatch : γ1 1 = γ2 0 := by
      rw [hγ1_1]; simp [γ2, D.edgeR_start w v hwv]
    refine ⟨concatPath γ1 γ2, concatPath_continuousOn hγ1_cont hγ2_cont hmatch,
      concatPath_forall (P := fun q => 0 < q.2) hp_raw (fun u hu => D.edgeR_pos w v hwv _ (hmap u hu)),
      by rw [concatPath_zero]; exact hγ1_0,
      ⟨1, by simp [concatPath_one, γ2, PolarGTDrawing.deleteVertex, w],
        by simp [concatPath_one, γ2, D.edgeR_end w v hwv, PolarGTDrawing.deleteVertex, w]⟩, ?_⟩
    intro t ht
    dsimp only [concatPath]
    split_ifs with hle
    · by_cases hhalf : t = (1 : ℝ) / 2
      · subst hhalf; rw [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by ring, hγ1_1]; exact hnot_v_del
      · have hlt : 2 * t < 1 := by linarith [lt_of_le_of_ne hle hhalf]
        intro hon; apply hγ1_av (2 * t) ⟨by linarith [ht.1], hlt⟩
        rcases hon with ⟨u', h⟩ | ⟨i', j', hij', h⟩
        · exact Or.inl ⟨v.succAbove u', h⟩
        · exact Or.inr ⟨v.succAbove i', v.succAbove j', Fin.strictMono_succAbove v hij', h⟩
    · have hu0 : 0 < 2 * t - 1 := by linarith
      have hu1 : 2 * t - 1 < 1 := by linarith [ht.2]
      exact hint_del_av w v hwv Sym2.eq_swap _
        ⟨by nlinarith [D.θ_pos w, D.θ_lt_two_pi v], by nlinarith [D.θ_pos w, D.θ_lt_two_pi v]⟩
  · -- v < w: t runs from D.θ v + 2π down to D.θ w (shifted by -2π so γ2 0 = (D.θ v, D.r v))
    let γ2 : ℝ → ℝ × ℝ := fun u =>
      let t := (1 - u) * (D.θ v + 2 * Real.pi) + u * D.θ w
      (t - 2 * Real.pi, D.edgeR v w hvw' t)
    have hlin : ContinuousOn (fun u : ℝ => (1 - u) * (D.θ v + 2 * Real.pi) + u * D.θ w) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hmap : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (1 - u) * (D.θ v + 2 * Real.pi) + u * D.θ w ∈ Set.Icc (D.θ w) (D.θ v + 2 * Real.pi) := fun u hu =>
      ⟨by nlinarith [hu.1, hu.2, D.θ_pos v, D.θ_lt_two_pi w],
       by nlinarith [hu.1, hu.2, D.θ_pos v, D.θ_lt_two_pi w]⟩
    have hγ2_cont : ContinuousOn γ2 (Set.Icc 0 1) :=
      ContinuousOn.prodMk (hlin.sub continuousOn_const) ((D.edgeR_cont v w hvw').comp hlin hmap)
    have hmatch : γ1 1 = γ2 0 := by
      rw [hγ1_1]; simp [γ2, D.edgeR_end v w hvw']
    refine ⟨concatPath γ1 γ2, concatPath_continuousOn hγ1_cont hγ2_cont hmatch,
      concatPath_forall (P := fun q => 0 < q.2) hp_raw (fun u hu => D.edgeR_pos v w hvw' _ (hmap u hu)),
      by rw [concatPath_zero]; exact hγ1_0,
      ⟨-1, by simp [concatPath_one, γ2, PolarGTDrawing.deleteVertex, w]; ring,
        by simp [concatPath_one, γ2, D.edgeR_start v w hvw', PolarGTDrawing.deleteVertex, w]⟩, ?_⟩
    intro t ht
    dsimp only [concatPath]
    split_ifs with hle
    · by_cases hhalf : t = (1 : ℝ) / 2
      · subst hhalf; rw [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by ring, hγ1_1]; exact hnot_v_del
      · have hlt : 2 * t < 1 := by linarith [lt_of_le_of_ne hle hhalf]
        intro hon; apply hγ1_av (2 * t) ⟨by linarith [ht.1], hlt⟩
        rcases hon with ⟨u', h⟩ | ⟨i', j', hij', h⟩
        · exact Or.inl ⟨v.succAbove u', h⟩
        · exact Or.inr ⟨v.succAbove i', v.succAbove j', Fin.strictMono_succAbove v hij', h⟩
    · have hu0 : 0 < 2 * t - 1 := by linarith
      have hu1 : 2 * t - 1 < 1 := by linarith [ht.2]
      intro hon
      apply hint_del_av v w hvw' rfl ((1 - (2 * t - 1)) * (D.θ v + 2 * Real.pi) + (2 * t - 1) * D.θ w)
        ⟨by nlinarith [D.θ_pos v, D.θ_lt_two_pi w], by nlinarith [D.θ_pos v, D.θ_lt_two_pi w]⟩
      rcases hon with ⟨u', k, h1, h2⟩ | ⟨i', j', hij', k, h1, h2⟩
      · left; exact ⟨u', k + 1, by push_cast; linarith, h2⟩
      · right; refine ⟨i', j', hij', k + 1, ?_, ?_⟩
        · have : ((1 - (2 * t - 1)) * (D.θ v + 2 * Real.pi) + (2 * t - 1) * D.θ w) - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              ((1 - (2 * t - 1)) * (D.θ v + 2 * Real.pi) + (2 * t - 1) * D.θ w - 2 * Real.pi) - (k : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rwa [this]
        · have : ((1 - (2 * t - 1)) * (D.θ v + 2 * Real.pi) + (2 * t - 1) * D.θ w) - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              ((1 - (2 * t - 1)) * (D.θ v + 2 * Real.pi) + (2 * t - 1) * D.θ w - 2 * Real.pi) - (k : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rwa [this]

/-- Purely combinatorial ear-insertion into a polygon triangulation: inserting a new degree-2
    vertex `v` adjacent to consecutive cycle vertices `w', z'` extends `(E', cyc')` to a polygon
    triangulation on `Fin (m + 1)`. -/
lemma insert_vertex_in_triangulation {m : ℕ} (hm : 3 ≤ m)
    (v : Fin (m + 1)) (E' : Finset (Sym2 (Fin m))) (cyc' : Fin m ≃ Fin m)
    {w' z' : Fin m} (hwz' : w' ≠ z')
    (htri : IsPolygonTriangulation E' cyc')
    (hadj : ∃ j₀ : Fin m, (cyc' j₀ = w' ∧ cyc' (cycNext j₀) = z') ∨
      (cyc' j₀ = z' ∧ cyc' (cycNext j₀) = w')) :
    let ι : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb v
    let E : Finset (Sym2 (Fin (m + 1))) :=
      insert s(v, ι w') (insert s(v, ι z') (E'.image (Sym2.map ι)))
    ∃ cyc : Fin (m + 1) ≃ Fin (m + 1),
      IsPolygonTriangulation E cyc ∧
      edgeDegree E v = 2 ∧
      (∃ i : Fin (m + 1), (cyc i = v ∧ cyc (cycNext i) = ι w') ∨ (cyc i = ι w' ∧ cyc (cycNext i) = v)) ∧
      (∃ j : Fin (m + 1), (cyc j = v ∧ cyc (cycNext j) = ι z') ∨ (cyc j = ι z' ∧ cyc (cycNext j) = v)) := by
  classical
  let ι : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb v
  let E0 : Finset (Sym2 (Fin (m + 1))) := E'.image (Sym2.map ι)
  let E : Finset (Sym2 (Fin (m + 1))) := insert s(v, ι w') (insert s(v, ι z') E0)
  have hv_not_ι : ∀ u : Fin m, ι u ≠ v := fun u => Fin.succAbove_ne v u
  have hwz : ι w' ≠ ι z' := fun h => hwz' (ι.injective h)
  have hv_not_E0 : ∀ u : Fin (m + 1), s(v, u) ∉ E0 := by
    intro u hmem; rcases Finset.mem_image.mp hmem with ⟨e, _, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      change s(ι a, ι b) = s(v, u) at he
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h, _⟩ | ⟨_, h⟩ <;> exact hv_not_ι _ h
  have hE0_card : E0.card = E'.card := by
    apply Finset.card_image_of_injective
    intro e₁ e₂ he
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        change s(ι a, ι b) = s(ι c, ι d) at he
        rw [Sym2.eq_iff] at he ⊢
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨ι.injective h1, ι.injective h2⟩
        · exact Or.inr ⟨ι.injective h1, ι.injective h2⟩
  have hE_card : E.card = E'.card + 2 := by
    have hne_wz : s(v, ι w') ≠ s(v, ι z') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwz h2
      · exact (hv_not_ι z').symm h1
    rw [Finset.card_insert_of_notMem (by simp [hne_wz, hv_not_E0]),
      Finset.card_insert_of_notMem (hv_not_E0 _), hE0_card]
  have hdeg_v : edgeDegree E v = 2 := by
    unfold edgeDegree
    have hset : Finset.univ.filter (fun u : Fin (m + 1) => u ≠ v ∧ s(v, u) ∈ E) = {ι w', ι z'} := by
      ext u; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hne, h | h | h⟩
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h2
          · exact absurd h1.symm (hv_not_ι w')
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact absurd h1.symm (hv_not_ι z')
        · exact absurd h (hv_not_E0 u)
      · rintro (rfl | rfl)
        · exact ⟨hv_not_ι w', Or.inl rfl⟩
        · exact ⟨hv_not_ι z', Or.inr (Or.inl rfl)⟩
    rw [hset, Finset.card_pair hwz]
  -- Build cyc by inserting v at p_idx = j₀.succ!
  rcases hadj with ⟨j₀, hj₀⟩
  let p_idx : Fin (m + 1) := j₀.succ
  have hex_pre : ∀ k : Fin (m + 1), k ≠ p_idx → ∃ i : Fin m, p_idx.succAbove i = k := by
    intro k hk
    exact Fin.exists_succAbove_eq hk
  let cycFn : Fin (m + 1) → Fin (m + 1) := fun k =>
    if h : k = p_idx then v else ι (cyc' (Classical.choose (hex_pre k h)))
  have hcyc_p : cycFn p_idx = v := by simp [cycFn]
  have hcyc_sa : ∀ i : Fin m, cycFn (p_idx.succAbove i) = ι (cyc' i) := by
    intro i
    have hne : p_idx.succAbove i ≠ p_idx := Fin.succAbove_ne p_idx i
    simp only [cycFn, hne, ↓reduceDIte]
    have hch := Classical.choose_spec (hex_pre (p_idx.succAbove i) hne)
    rw [Fin.succAbove_right_injective hch]
  have hcyc_inj : Function.Injective cycFn := by
    intro k1 k2 heq
    by_cases h1 : k1 = p_idx <;> by_cases h2 : k2 = p_idx
    · exact h1.trans h2.symm
    · obtain ⟨i2, rfl⟩ := hex_pre k2 h2
      rw [h1, hcyc_p, hcyc_sa] at heq; exact absurd heq.symm (hv_not_ι _)
    · obtain ⟨i1, rfl⟩ := hex_pre k1 h1
      rw [h2, hcyc_p, hcyc_sa] at heq; exact absurd heq (hv_not_ι _)
    · obtain ⟨i1, rfl⟩ := hex_pre k1 h1; obtain ⟨i2, rfl⟩ := hex_pre k2 h2
      rw [hcyc_sa, hcyc_sa] at heq
      rw [cyc'.injective (ι.injective heq)]
  let cyc : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective cycFn (Finite.injective_iff_bijective.mp hcyc_inj)
  have hcyc_p' : cyc p_idx = v := hcyc_p
  have hcyc_sa' : ∀ i : Fin m, cyc (p_idx.succAbove i) = ι (cyc' i) := hcyc_sa
  -- Key cycNext relations for p_idx = j₀.succ!
  have hsa_j0 : p_idx.succAbove j₀ = j₀.castSucc :=
    Fin.succAbove_of_castSucc_lt p_idx j₀ (by simp [p_idx, Fin.lt_def])
  have hnext_j0 : cycNext (p_idx.succAbove j₀) = p_idx := by
    rw [hsa_j0]; apply Fin.ext
    have hj0_lt : j₀.1 + 1 < m + 1 := Nat.succ_lt_succ j₀.2
    simp [cycNext, p_idx, hj0_lt]
  have hnext_p : cycNext p_idx = p_idx.succAbove (cycNext j₀) := by
    by_cases hj : j₀.1 + 1 < m
    · have hle : p_idx ≤ (cycNext j₀).castSucc := by
        change p_idx.1 ≤ (cycNext j₀).1
        simp only [p_idx, cycNext, hj, ↓reduceDIte, Fin.val_succ]; omega
      rw [Fin.succAbove_of_le_castSucc p_idx (cycNext j₀) hle]
      apply Fin.ext; simp [cycNext, p_idx, hj]
    · have hlt : (cycNext j₀).castSucc < p_idx := by
        change (cycNext j₀).1 < p_idx.1
        simp only [p_idx, cycNext, hj, ↓reduceDIte, Fin.val_succ]; omega
      rw [Fin.succAbove_of_castSucc_lt p_idx (cycNext j₀) hlt]
      apply Fin.ext; simp [cycNext, p_idx, hj]
  have hnext_other : ∀ i : Fin m, i ≠ j₀ → cycNext (p_idx.succAbove i) = p_idx.succAbove (cycNext i) := by
    intro i hi
    have hne : i.1 ≠ j₀.1 := fun h => hi (Fin.ext h)
    by_cases hlt : i.castSucc < p_idx
    · have hil : i.1 < j₀.1 := by
        have h' : i.1 < p_idx.1 := hlt
        simp only [p_idx, Fin.val_succ] at h'; omega
      have hi1 : i.1 + 1 < m := by omega
      have hi1' : i.1 + 1 < m + 1 := by omega
      have hlt2 : (cycNext i).castSucc < p_idx := by
        change (cycNext i).1 < p_idx.1
        simp only [p_idx, cycNext, hi1, ↓reduceDIte, Fin.val_succ]; omega
      rw [Fin.succAbove_of_castSucc_lt p_idx i hlt, Fin.succAbove_of_castSucc_lt p_idx (cycNext i) hlt2]
      apply Fin.ext; simp [cycNext, hi1, hi1']
    · have hle : p_idx ≤ i.castSucc := le_of_not_gt hlt
      rw [Fin.succAbove_of_le_castSucc p_idx i hle]
      by_cases hi1 : i.1 + 1 < m
      · have hi2 : i.1 + 1 + 1 < m + 1 := by omega
        have hle2 : p_idx ≤ (cycNext i).castSucc := by
          have hle' : p_idx.1 ≤ i.1 := hle
          change p_idx.1 ≤ (cycNext i).1
          simp only [p_idx, cycNext, hi1, ↓reduceDIte, Fin.val_succ] at hle' ⊢; omega
        rw [Fin.succAbove_of_le_castSucc p_idx (cycNext i) hle2]
        apply Fin.ext; simp [cycNext, hi1, hi2]
      · have hi2 : ¬ i.1 + 1 + 1 < m + 1 := by omega
        have hlt2 : (cycNext i).castSucc < p_idx := by
          change (cycNext i).1 < p_idx.1
          simp only [p_idx, cycNext, hi1, ↓reduceDIte, Fin.val_succ]; omega
        rw [Fin.succAbove_of_castSucc_lt p_idx (cycNext i) hlt2]
        apply Fin.ext; simp [cycNext, hi1, hi2]
  -- Simple edge set
  have hsimple : IsSimpleEdgeSet E := by
    intro e he
    simp only [E, Finset.mem_insert] at he
    rcases he with rfl | rfl | he0
    · exact fun hd => (hv_not_ι w').symm (Sym2.mk_isDiag_iff.mp hd)
    · exact fun hd => (hv_not_ι z').symm (Sym2.mk_isDiag_iff.mp hd)
    · rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        intro hd; exact htri.1 s(a, b) he' (Sym2.mk_isDiag_iff.mpr (ι.injective (Sym2.mk_isDiag_iff.mp hd)))
  -- Hamiltonian cycle
  have hham : IsHamiltonianCycle E cyc := by
    refine ⟨by omega, fun k => ?_⟩
    by_cases hkp : k = p_idx
    · rw [hkp, hcyc_p', hnext_p, hcyc_sa']
      rcases hj₀ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> simp [E]
    · obtain ⟨i, rfl⟩ := hex_pre k hkp
      by_cases hij : i = j₀
      · rw [hij, hnext_j0, hcyc_sa', hcyc_p', Sym2.eq_swap]
        rcases hj₀ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> simp [E]
      · rw [hnext_other i hij, hcyc_sa', hcyc_sa']
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨s(cyc' i, cyc' (cycNext i)), htri.2.1.2 i, rfl⟩))
  -- No alternating diagonals!
  have hno_alt : ∀ a b c d : Fin (m + 1), a < b → b < c → c < d →
      ¬ (s(cyc a, cyc c) ∈ E ∧ s(cyc b, cyc d) ∈ E) := by
    intro a b c d hab hbc hcd ⟨hac, hbd⟩
    -- Any neighbor of cyc p_idx = v in E must be at p_idx.succAbove j₀ or p_idx.succAbove (cycNext j₀)!
    have hv_nb : ∀ q : Fin (m + 1), s(v, cyc q) ∈ E →
        q = p_idx.succAbove j₀ ∨ q = p_idx.succAbove (cycNext j₀) := by
      intro q hq
      have hq_val : cyc q = ι w' ∨ cyc q = ι z' := by
        simp only [E, Finset.mem_insert] at hq
        rcases hq with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h2
          · exact absurd h1.symm (hv_not_ι w')
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact absurd h1.symm (hv_not_ι z')
        · exact absurd h (hv_not_E0 _)
      rcases hj₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq_val with hq' | hq'
      · left; exact cyc.injective (hq'.trans (by rw [hcyc_sa', h1]))
      · right; exact cyc.injective (hq'.trans (by rw [hcyc_sa', h2]))
      · right; exact cyc.injective (hq'.trans (by rw [hcyc_sa', h2]))
      · left; exact cyc.injective (hq'.trans (by rw [hcyc_sa', h1]))
    have hnb_pos : ∀ q : Fin (m + 1), s(v, cyc q) ∈ E →
        q.1 + 1 = p_idx.1 ∨ (p_idx.1 + 1 = q.1) ∨ (p_idx.1 = m ∧ q.1 = 0) := by
      intro q hq
      rcases hv_nb q hq with rfl | rfl
      · left; rw [hsa_j0]; simp [p_idx]
      · rw [← hnext_p]; simp only [cycNext, p_idx, Fin.val_succ]
        split_ifs with hlt
        · right; left; simp
        · right; right; exact ⟨by omega, rfl⟩
    have ha_ne : a ≠ p_idx := by
      intro h; have h_eq : a.1 = p_idx.1 := congrArg Fin.val h; rw [h, hcyc_p'] at hac
      rcases hnb_pos c hac with h1 | h2 | ⟨h1, h2⟩ <;>
        (have : a.1 < b.1 := hab; have : b.1 < c.1 := hbc; have : c.1 < d.1 := hcd; omega)
    have hb_ne : b ≠ p_idx := by
      intro h; have h_eq : b.1 = p_idx.1 := congrArg Fin.val h; rw [h, hcyc_p'] at hbd
      rcases hnb_pos d hbd with h1 | h2 | ⟨h1, h2⟩ <;>
        (have : a.1 < b.1 := hab; have : b.1 < c.1 := hbc; have : c.1 < d.1 := hcd; omega)
    have hc_ne : c ≠ p_idx := by
      intro h; have h_eq : c.1 = p_idx.1 := congrArg Fin.val h; rw [h, hcyc_p', Sym2.eq_swap] at hac
      rcases hnb_pos a hac with h1 | h2 | ⟨h1, h2⟩ <;>
        (have : a.1 < b.1 := hab; have : b.1 < c.1 := hbc; have : c.1 < d.1 := hcd; have := d.2; omega)
    have hd_ne : d ≠ p_idx := by
      intro h; have h_eq : d.1 = p_idx.1 := congrArg Fin.val h; rw [h, hcyc_p', Sym2.eq_swap] at hbd
      rcases hnb_pos b hbd with h1 | h2 | ⟨h1, h2⟩ <;>
        (have : a.1 < b.1 := hab; have : b.1 < c.1 := hbc; have : c.1 < d.1 := hcd; omega)
    obtain ⟨a', rfl⟩ := hex_pre a ha_ne
    obtain ⟨b', rfl⟩ := hex_pre b hb_ne
    obtain ⟨c', rfl⟩ := hex_pre c hc_ne
    obtain ⟨d', rfl⟩ := hex_pre d hd_ne
    have hab' : a' < b' := (Fin.strictMono_succAbove p_idx).lt_iff_lt.mp hab
    have hbc' : b' < c' := (Fin.strictMono_succAbove p_idx).lt_iff_lt.mp hbc
    have hcd' : c' < d' := (Fin.strictMono_succAbove p_idx).lt_iff_lt.mp hcd
    have hmem_E' : ∀ x y : Fin m, s(ι x, ι y) ∈ E → s(x, y) ∈ E' := by
      intro x y hm
      simp only [E, Finset.mem_insert] at hm
      rcases hm with h | h | h
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact absurd h1 (hv_not_ι _)
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact absurd h1 (hv_not_ι _)
      · rcases Finset.mem_image.mp h with ⟨e', he', he⟩
        induction e' using Sym2.ind with
        | _ r t =>
          change s(ι r, ι t) = s(ι x, ι y) at he
          rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← ι.injective h1, ← ι.injective h2]; exact he'
          · rw [← ι.injective h1, ← ι.injective h2, Sym2.eq_swap]; exact he'
    rw [hcyc_sa', hcyc_sa'] at hac hbd
    exact htri.2.2.2 a' b' c' d' hab' hbc' hcd' ⟨hmem_E' _ _ hac, hmem_E' _ _ hbd⟩
  refine ⟨cyc, ⟨hsimple, hham, by change E.card + 3 = 2 * (m + 1); have := htri.2.2.1; omega, hno_alt⟩, hdeg_v, ?_, ?_⟩
  · rcases hj₀ with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨p_idx.succAbove j₀, Or.inr ⟨by rw [hcyc_sa', h1], by rw [hnext_j0, hcyc_p']⟩⟩
    · exact ⟨p_idx, Or.inl ⟨hcyc_p', by rw [hnext_p, hcyc_sa', h2]⟩⟩
  · rcases hj₀ with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨p_idx, Or.inl ⟨hcyc_p', by rw [hnext_p, hcyc_sa', h2]⟩⟩
    · exact ⟨p_idx.succAbove j₀, Or.inr ⟨by rw [hcyc_sa', h1], by rw [hnext_j0, hcyc_p']⟩⟩

/-! ## 4. Main Inductive Proof of Core 1 (`generalized_twisted_pole_triangulation`) -/

/-- Step 5 helper: once `v`, `vw`, `vz` lie on `Side_O(T0)` (`T0 = {w, z, y}`), `E0 \ T0` and
    other vertices lie on `Side_Z(T0)`, `vy × wz` crosses, and `vz` does not cross `wy`, the new
    triangle `Tnew = {v, w, z}` is the `.origin` pole triangular face of `insert vw (insert vz E0)`. -/
private lemma PolarGTDrawing.inductive_step_pole_face {n : ℕ} (D : PolarGTDrawing n)
    {v w z y : Fin n} (E0 : Finset (Sym2 (Fin n)))
    (hvw_ne : v ≠ w) (hvz_ne : v ≠ z) (hvy_ne : v ≠ y)
    (hwz_ne : w ≠ z) (hwy_ne : w ≠ y) (hzy_ne : z ≠ y)
    (hwz_in : s(w, z) ∈ E0)
    (hvw : IsUncrossed D.crossSystem v w)
    (hcr_vy_wz : D.crossSystem.crosses s(v, y) s(w, z))
    (hnc_vz_wy : ¬ D.crossSystem.crosses s(v, z) s(w, y))
    (hv_sideO : D.edgeSetAboveParity ({s(w, z), s(w, y), s(z, y)} : Finset (Sym2 (Fin n)))
      (D.θ v, D.r v) = true)
    (hvw_sideO : ∀ q : ℝ × ℝ, D.OnEdgeSet ({s(v, w)} : Finset (Sym2 (Fin n))) q →
      ¬ D.OnEdgeSet ({s(w, z), s(w, y), s(z, y)} : Finset (Sym2 (Fin n))) q →
      D.edgeSetAboveParity ({s(w, z), s(w, y), s(z, y)} : Finset (Sym2 (Fin n))) q = true)
    (hvz_sideO : ∀ q : ℝ × ℝ, D.OnEdgeSet ({s(v, z)} : Finset (Sym2 (Fin n))) q →
      ¬ D.OnEdgeSet ({s(w, z), s(w, y), s(z, y)} : Finset (Sym2 (Fin n))) q →
      D.edgeSetAboveParity ({s(w, z), s(w, y), s(z, y)} : Finset (Sym2 (Fin n))) q = true)
    (hE0_sideZ : ∀ q : ℝ × ℝ, 0 < q.2 →
      (D.OnEdgeSet (E0 \ {s(w, z), s(w, y), s(z, y)}) q ∨
        ∃ u : Fin n, u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ u ≠ y ∧ D.OnVertex u q) →
      ¬ D.OnEdgeSet ({s(w, z), s(w, y), s(z, y)} : Finset (Sym2 (Fin n))) q →
      D.edgeSetAboveParity ({s(w, z), s(w, y), s(z, y)} : Finset (Sym2 (Fin n))) q = false) :
    D.IsPoleTriangularFace .origin (insert s(v, w) (insert s(v, z) E0)) v w z := by
  let E : Finset (Sym2 (Fin n)) := insert s(v, w) (insert s(v, z) E0)
  let T0 : Finset (Sym2 (Fin n)) := {s(w, z), s(w, y), s(z, y)}
  let Tnew : Finset (Sym2 (Fin n)) := {s(v, w), s(v, z), s(w, z)}
  have hy_Tnew : D.edgeSetAboveParity Tnew (D.θ y, D.r y) = false := by
    have hopp := D.triangle_aboveParity_opp_across_crossing hcr_vy_wz
    have hT0_eq : ({s(y, w), s(y, z), s(w, z)} : Finset (Sym2 (Fin n))) = T0 := by
      ext e; simp only [T0, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_swap (a := y) (b := w),
        Sym2.eq_swap (a := y) (b := z)]; tauto
    rw [hT0_eq, hv_sideO] at hopp
    cases h : D.edgeSetAboveParity Tnew (D.θ y, D.r y)
    · rfl
    · exact absurd h hopp
  have hSideZ_to_Tnew : ∀ q : ℝ × ℝ, 0 < q.2 → ¬ D.OnEdgeSet T0 q →
      D.edgeSetAboveParity T0 q = false → D.edgeSetAboveParity Tnew q = false := by
    intro q hq_pos hq_not_T0 hq_T0_F
    obtain ⟨η, hη_cont, _, hη_0, hη_1, hη_av_T0⟩ :=
      (D.triangle_side_paths_unordered hwz_ne hwy_ne hzy_ne hq_pos hq_not_T0).2 hq_T0_F
    obtain ⟨hT0_eul, _, hT0_inf⟩ := D.triangle_eulerian_and_poles_unordered hwz_ne hwy_ne hzy_ne
    obtain ⟨hTn_eul, _, hTn_inf⟩ := D.triangle_eulerian_and_poles_unordered hvw_ne hvz_ne hwz_ne
    have hη_T0_F : ∀ t ∈ Set.Icc (0 : ℝ) 1, D.edgeSetAboveParity T0 (η t) = false := fun t ht =>
      (D.eulerian_aboveParity_path_const T0 hT0_eul hη_cont hη_av_T0 t ht).trans (hT0_inf (η 0) hη_0)
    have hη_av_Tnew : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet Tnew (η t) := by
      intro t ht ⟨i, j, hij, hm, hon⟩
      simp only [Tnew, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · have hT := hvw_sideO (η t) ⟨i, j, hij, by simp [h], hon⟩ (hη_av_T0 t ht)
        exact Bool.false_ne_true ((hη_T0_F t ht).symm.trans hT)
      · have hT := hvz_sideO (η t) ⟨i, j, hij, by simp [h], hon⟩ (hη_av_T0 t ht)
        exact Bool.false_ne_true ((hη_T0_F t ht).symm.trans hT)
      · exact hη_av_T0 t ht ⟨i, j, hij, by simp [h], hon⟩
    have hc := D.eulerian_aboveParity_path_const Tnew hTn_eul hη_cont hη_av_Tnew 1 ⟨zero_le_one, le_rfl⟩
    rw [hη_1, hTn_inf (η 0) hη_0] at hc; exact hc
  apply D.isPoleTriangularFace_origin_of_aboveParity hvw_ne hvz_ne hwz_ne
    (by simp) (by simp) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwz_in))
  intro q hq_pos hq hnot_Tnew
  by_cases hqy : D.OnVertex y q
  · rcases hqy with ⟨ky, hky1, hky2⟩
    have hper : D.edgeSetAboveParity Tnew q = D.edgeSetAboveParity Tnew (D.θ y, D.r y) := by
      have hq_eq : q = (D.θ y + (ky : ℝ) * (2 * Real.pi), D.r y) := Prod.ext hky1 hky2
      rw [hq_eq]
      unfold PolarGTDrawing.edgeSetAboveParity PolarGTDrawing.edgeSetAboveCount
      dsimp only; rw [wrapAngle_add_int_mul]
    exact hper.trans hy_Tnew
  · by_cases hq_T0 : D.OnEdgeSet T0 q
    · rcases hq_T0 with ⟨a, b, hab, hmT0, honT0⟩
      simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hmT0
      rcases hmT0 with h | h | h
      · exact absurd ⟨a, b, hab, by simp [h], honT0⟩ hnot_Tnew
      · have hu_end : y = a ∨ y = b := by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have hnc1 : ¬ D.crossSystem.crosses s(a, b) s(v, w) := fun hc => D.crossSystem.disjoint (h ▸ hc) w ⟨by simp, by simp⟩
        have hnc2 : ¬ D.crossSystem.crosses s(a, b) s(v, z) := fun hc => hnc_vz_wy (D.crossSystem.symm (h ▸ hc))
        have hnc3 : ¬ D.crossSystem.crosses s(a, b) s(w, z) := fun hc => D.crossSystem.disjoint (h ▸ hc) w ⟨by simp, by simp⟩
        rw [D.edge_noncrossing_triangle_aboveParity hvw_ne hvz_ne hwz_ne hab hu_end
          hvy_ne.symm hwy_ne.symm hzy_ne.symm hnc1 hnc2 hnc3 honT0 hnot_Tnew]
        exact hy_Tnew
      · have hu_end : y = a ∨ y = b := by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have hnc1 : ¬ D.crossSystem.crosses s(a, b) s(v, w) := fun hc => hvw.2 _ (D.crossSystem.symm (h ▸ hc))
        have hnc2 : ¬ D.crossSystem.crosses s(a, b) s(v, z) := fun hc => D.crossSystem.disjoint (h ▸ hc) z ⟨by simp, by simp⟩
        have hnc3 : ¬ D.crossSystem.crosses s(a, b) s(w, z) := fun hc => D.crossSystem.disjoint (h ▸ hc) z ⟨by simp, by simp⟩
        rw [D.edge_noncrossing_triangle_aboveParity hvw_ne hvz_ne hwz_ne hab hu_end
          hvy_ne.symm hwy_ne.symm hzy_ne.symm hnc1 hnc2 hnc3 honT0 hnot_Tnew]
        exact hy_Tnew
    · apply hSideZ_to_Tnew q hq_pos hq_T0
      apply hE0_sideZ q hq_pos _ hq_T0
      rcases hq with ⟨a, b, hab, hm, hon⟩ | ⟨u, hu1, hu2, hu3, hu_on⟩
      · left
        rw [Finset.mem_sdiff] at hm
        have hmE0 : s(a, b) ∈ E0 := by
          simp only [Finset.mem_insert] at hm
          rcases hm.1 with h | h | h
          · exact absurd (by simp [h]) hm.2
          · exact absurd (by simp [h]) hm.2
          · exact h
        have hnotT0 : s(a, b) ∉ T0 := fun hT => hq_T0 ⟨a, b, hab, hT, hon⟩
        exact ⟨a, b, hab, Finset.mem_sdiff.mpr ⟨hmE0, hnotT0⟩, hon⟩
      · right
        have huy : u ≠ y := fun h => hqy (h ▸ hu_on)
        exact ⟨u, hu1, hu2, hu3, huy, hu_on⟩

/-- Core 1 specialized to `P = .origin`, proved by induction on `n ≥ 3`. -/
theorem generalized_twisted_pole_triangulation_origin (n : ℕ) (hn : 3 ≤ n)
    (D : PolarGTDrawing n) :
    (∃ v : Fin n, D.IncidentWithPoleCell .origin v) ∧
    ∀ v : Fin n, D.IncidentWithPoleCell .origin v →
      1 ≤ (uncrossedNeighbors D.crossSystem v).card ∧
      (uncrossedNeighbors D.crossSystem v).card ≤ 2 ∧
      ∀ w : Fin n, IsUncrossed D.crossSystem v w →
        ∃ (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n) (x : Fin n),
          IsPlaneEdgeSet D.crossSystem E ∧
          IsPolygonTriangulation E cyc ∧
          edgeDegree E v = 2 ∧
          (∃ i : Fin n, (cyc i = v ∧ cyc (cycNext i) = w) ∨ (cyc i = w ∧ cyc (cycNext i) = v)) ∧
          (∃ j : Fin n, (cyc j = v ∧ cyc (cycNext j) = x) ∨ (cyc j = x ∧ cyc (cycNext j) = v)) ∧
          D.IsPoleTriangularFace .origin E v w x := by
  classical
  induction n with
  | zero => omega
  | succ m ih =>
    refine ⟨D.exists_incidentWithPoleCell hn .origin, fun v hv => ?_⟩
    obtain ⟨ord, hord⟩ := D.polar_cut_is_valid_neighbor_cut .origin hv
    have hcomb := pole_vertex_uncrossed_edges_combinatorial (m + 1) hn D.crossSystem D.locallyTwisted5 v ord hord
    refine ⟨hcomb.2.2.1, hcomb.2.2.2, fun w hvw => ?_⟩
    by_cases hm3 : m < 3
    · -- Base case: n = 3 (m = 2)!
      have hm2 : m = 2 := by omega
      subst hm2
      -- Pick the unique third vertex x ∈ Fin 3 distinct from v, w!
      have hcard_rem : ((Finset.univ : Finset (Fin 3)) \ {v, w}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hvw.1]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_rem
      have hxv : x ≠ v := by
        have hm : x ∈ (Finset.univ : Finset (Fin 3)) \ {v, w} := by rw [hx_eq]; simp
        intro h; rw [Finset.mem_sdiff] at hm; exact hm.2 (by simp [h])
      have hxw : x ≠ w := by
        have hm : x ∈ (Finset.univ : Finset (Fin 3)) \ {v, w} := by rw [hx_eq]; simp
        intro h; rw [Finset.mem_sdiff] at hm; exact hm.2 (by simp [h])
      have hall3 : ∀ u : Fin 3, u = v ∨ u = w ∨ u = x := by
        intro u
        by_cases h1 : u = v; · exact Or.inl h1
        by_cases h2 : u = w; · exact Or.inr (Or.inl h2)
        have hm : u ∈ (Finset.univ : Finset (Fin 3)) \ {v, w} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [h1, h2]⟩
        rw [hx_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inr hm)
      let E : Finset (Sym2 (Fin 3)) := {s(v, w), s(v, x), s(w, x)}
      let cycFn : Fin 3 → Fin 3 := fun i => match i with | ⟨0, _⟩ => v | ⟨1, _⟩ => w | ⟨2, _⟩ => x
      have hcyc_inj : Function.Injective cycFn := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [cycFn] at hij ⊢ <;>
          first | exact absurd hij hvw.1 | exact absurd hij hxv.symm | exact absurd hij hxw.symm |
            exact absurd hij.symm hvw.1 | exact absurd hij.symm hxv.symm | exact absurd hij.symm hxw.symm
      let cyc : Fin 3 ≃ Fin 3 := Equiv.ofBijective cycFn (Finite.injective_iff_bijective.mp hcyc_inj)
      have hsimple : IsSimpleEdgeSet E := by
        intro e he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact fun hd => hvw.1 (Sym2.mk_isDiag_iff.mp hd)
        · exact fun hd => hxv.symm (Sym2.mk_isDiag_iff.mp hd)
        · exact fun hd => hxw.symm (Sym2.mk_isDiag_iff.mp hd)
      have hplane : IsPlaneEdgeSet D.crossSystem E := by
        refine ⟨hsimple, fun e1 _ e2 _ hcr => ?_⟩
        -- No two disjoint non-degenerate edges exist on Fin 3!
        induction e1 using Sym2.ind with
        | _ a1 b1 =>
          induction e2 using Sym2.ind with
          | _ a2 b2 =>
            have hd := D.crossSystem.disjoint hcr; have hn' := D.crossSystem.nondeg hcr
            have hne1 : a1 ≠ b1 := fun h => hn'.1 (Sym2.mk_isDiag_iff.mpr h)
            have hne2 : a2 ≠ b2 := fun h => hn'.2 (Sym2.mk_isDiag_iff.mpr h)
            have h13 : a1 ≠ a2 := fun h => hd a1 ⟨by simp, by simp [h]⟩
            have h14 : a1 ≠ b2 := fun h => hd a1 ⟨by simp, by simp [h]⟩
            have h23 : b1 ≠ a2 := fun h => hd b1 ⟨by simp, by simp [h]⟩
            have h24 : b1 ≠ b2 := fun h => hd b1 ⟨by simp, by simp [h]⟩
            have hc4 : ({a1, b1, a2, b2} : Finset (Fin 3)).card = 4 := by simp [hne1, h13, h14, h23, h24, hne2]
            have hle3 : ({a1, b1, a2, b2} : Finset (Fin 3)).card ≤ 3 :=
              (Finset.card_le_univ _).trans (by simp)
            omega
      have hE_card : E.card = 3 := by
        have h1 : s(v, w) ≠ s(v, x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩; exact hxw.symm h'; exact hxv.symm h'
        have h2 : s(v, w) ≠ s(w, x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩; exact hvw.1 h'; exact hxv.symm h'
        have h3 : s(v, x) ≠ s(w, x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩; exact hvw.1 h'; exact hxw h'
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
      have htri : IsPolygonTriangulation E cyc := by
        refine ⟨hsimple, ⟨le_rfl, fun i => ?_⟩, by omega, fun a b c d hab hbc hcd => ?_⟩
        · fin_cases i <;> simp [cyc, cycFn, cycNext, E, Sym2.eq_swap]
        · exfalso; have : a.1 < b.1 := hab; have : b.1 < c.1 := hbc; have : c.1 < d.1 := hcd; have := d.2; omega
      have hdeg : edgeDegree E v = 2 := by
        unfold edgeDegree
        have hset : Finset.univ.filter (fun u : Fin 3 => u ≠ v ∧ s(v, u) ∈ E) = {w, x} := by
          ext u; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, _⟩; rcases hall3 u with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hvw.1.symm, Or.inl rfl⟩
            · exact ⟨hxv, Or.inr (Or.inl rfl)⟩
        rw [hset, Finset.card_pair hxw.symm]
      have hface : D.IsPoleTriangularFace .origin E v w x := by
        refine ⟨hvw.1, hxv.symm, hxw.symm, by simp [E], by simp [E], by simp [E], fun p hp => ?_⟩
        exfalso
        rcases hp with ⟨i, j, _, hm, _⟩ | ⟨u, hu1, hu2, hu3, _⟩
        · simp [E] at hm
        · rcases hall3 u with rfl | rfl | rfl <;> [exact hu1 rfl; exact hu2 rfl; exact hu3 rfl]
      refine ⟨E, cyc, x, hplane, htri, hdeg,
        ⟨0, Or.inl ⟨rfl, rfl⟩⟩, ⟨2, Or.inr ⟨rfl, rfl⟩⟩, hface⟩
    · -- Inductive step: m ≥ 3 (so n = m + 1 ≥ 4)!
      push Not at hm3
      let D' := D.deleteVertex v
      let ι : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb v
      have hι_mono : StrictMono ι := Fin.strictMono_succAbove v
      have hι_ne : ∀ u : Fin m, ι u ≠ v := fun u => Fin.succAbove_ne v u
      obtain ⟨w', hw'_eq⟩ := Fin.exists_succAbove_eq hvw.1.symm
      have hw_ι : ι w' = w := hw'_eq
      have hw'_inc : D'.IncidentWithPoleCell .origin w' :=
        D.deleteVertex_incidentWithPoleCell_origin hv (show IsUncrossed D.crossSystem v (v.succAbove w') by rwa [hw'_eq])
      have hIH := (ih hm3 D').2 w' hw'_inc
      -- Pick ANY uncrossed neighbor z0' of w' in D'!
      obtain ⟨z0', hz0'_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hIH.1)
      have hz0'_unc : IsUncrossed D'.crossSystem w' z0' := by
        unfold uncrossedNeighbors at hz0'_mem
        exact (Finset.mem_filter.mp hz0'_mem).2
      obtain ⟨E', cyc', y0', hplane', htri', _hdeg_w', hadj_z0', hadj_y0', hface'⟩ :=
        hIH.2.2 z0' hz0'_unc
      -- Lift the two cycle neighbors z0', y0' of w' into D:
      -- On the 4-subset {v, w, ι z0', ι y0'}, vw is uncrossed, so EXACTLY ONE of
      -- {s(v, ι z0') × s(w, ι y0'), s(v, ι y0') × s(w, ι z0')} crosses!
      -- Choose (z', y') as a swap of (z0', y0') so that s(v, ι y') × s(w, ι z') crosses
      -- and ¬ crosses s(v, ι z') s(w, ι y')!
      have hchoose_zy : ∃ (z' y' : Fin m),
          (z' = z0' ∧ y' = y0' ∨ z' = y0' ∧ y' = z0') ∧
          D.crossSystem.crosses s(v, ι y') s(w, ι z') ∧
          ¬ D.crossSystem.crosses s(v, ι z') s(w, ι y') := by
        have hne_wz0 : w ≠ ι z0' := fun h => hface'.1 (ι.injective (hw_ι.trans h))
        have hne_wy0 : w ≠ ι y0' := fun h => hface'.2.1 (ι.injective (hw_ι.trans h))
        have hne_zy0 : ι z0' ≠ ι y0' := fun h => hface'.2.2.1 (ι.injective h)
        obtain ⟨hor, _, hne13, hne23⟩ :=
          D.four_distinct_exact_one_crossing hvw.1 (hι_ne z0').symm (hι_ne y0').symm hne_wz0 hne_wy0 hne_zy0
        rcases hor with h1 | h2 | h3
        · exact absurd h1 (hvw.2 _)
        · exact ⟨y0', z0', Or.inr ⟨rfl, rfl⟩, h2, fun hc => hne23 ⟨h2, hc⟩⟩
        · exact ⟨z0', y0', Or.inl ⟨rfl, rfl⟩, h3, fun hc => hne23 ⟨hc, h3⟩⟩
      rcases hchoose_zy with ⟨z', y', hzy_swap, hcr_vy_wz, hnc_vz_wy⟩
      let z := ι z'; let y := ι y'
      have hface'_zy : D'.IsPoleTriangularFace .origin E' w' z' y' := by
        rcases hzy_swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hface'
        · rcases hface' with ⟨h1, h2, h3, h4, h5, h6, hsep⟩
          have hTsw : ({s(w', y'), s(w', z'), s(y', z')} : Finset (Sym2 (Fin m))) =
              {s(w', z'), s(w', y'), s(z', y')} := by
            ext e; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_swap (a := y') (b := z')]; tauto
          refine ⟨h2, h1, h3.symm, h5, h4, Sym2.eq_swap ▸ h6, fun p hp γ hc hp' h0 h1' => ?_⟩
          rw [← hTsw] at hp ⊢
          exact hsep p (by rcases hp with h | ⟨u, u1, u2, u3, hu⟩; exact Or.inl h; exact Or.inr ⟨u, u1, u3, u2, hu⟩)
            γ hc hp' h0 h1'
      have hadj_z' : ∃ j₀ : Fin m, (cyc' j₀ = w' ∧ cyc' (cycNext j₀) = z') ∨
          (cyc' j₀ = z' ∧ cyc' (cycNext j₀) = w') := by
        rcases hzy_swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      -- Basic distinctness of v, w, z, y
      have hvw_ne : v ≠ w := hvw.1
      have hvz_ne : v ≠ z := (hι_ne z').symm
      have hvy_ne : v ≠ y := (hι_ne y').symm
      have hwz_ne : w ≠ z := fun h => hface'_zy.1 (ι.injective (hw_ι.trans h))
      have hwy_ne : w ≠ y := fun h => hface'_zy.2.1 (ι.injective (hw_ι.trans h))
      have hzy_ne : z ≠ y := fun h => hface'_zy.2.2.1 (ι.injective h)
      -- Lifted edge set E0 and new edge set E = {vw, vz} ∪ E0!
      let E0 : Finset (Sym2 (Fin (m + 1))) := E'.image (Sym2.map ι)
      let E : Finset (Sym2 (Fin (m + 1))) := insert s(v, w) (insert s(v, z) E0)
      let T0 : Finset (Sym2 (Fin (m + 1))) := {s(w, z), s(w, y), s(z, y)}
      let T0' : Finset (Sym2 (Fin m)) := {s(w', z'), s(w', y'), s(z', y')}
      let Tnew : Finset (Sym2 (Fin (m + 1))) := {s(v, w), s(v, z), s(w, z)}
      -- Relating D' and D on edges & aboveParity of T0' vs T0!
      have hcross_del : ∀ e1 e2 : Sym2 (Fin m),
          D'.crossSystem.crosses e1 e2 ↔ D.crossSystem.crosses (e1.map ι) (e2.map ι) := by
        intro e1 e2; constructor
        · rintro ⟨i1, j1, h1, i2, j2, h2, he1, he2, d1, d2, d3, d4, α, hα, ha1, ha2, heq⟩
          exact ⟨ι i1, ι j1, hι_mono h1, ι i2, ι j2, hι_mono h2,
            by rw [he1]; rfl, by rw [he2]; rfl,
            fun h => d1 (ι.injective h), fun h => d2 (ι.injective h),
            fun h => d3 (ι.injective h), fun h => d4 (ι.injective h),
            α, hα, ha1, ha2, heq⟩
        · rintro ⟨a1, b1, ha1, a2, b2, ha2, he1, he2, d1, d2, d3, d4, α, hα, act1, act2, heq⟩
          induction e1 using Sym2.ind with
          | _ i1 j1 =>
            induction e2 using Sym2.ind with
            | _ i2 j2 =>
              have h1 : ∃ p1 q1 : Fin m, p1 < q1 ∧ s(i1, j1) = s(p1, q1) ∧ ι p1 = a1 ∧ ι q1 = b1 := by
                change s(ι i1, ι j1) = s(a1, b1) at he1
                rw [Sym2.eq_iff] at he1
                rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨i1, j1, hι_mono.lt_iff_lt.mp ha1, rfl, rfl, rfl⟩
                · exact ⟨j1, i1, hι_mono.lt_iff_lt.mp ha1, Sym2.eq_swap, rfl, rfl⟩
              have h2 : ∃ p2 q2 : Fin m, p2 < q2 ∧ s(i2, j2) = s(p2, q2) ∧ ι p2 = a2 ∧ ι q2 = b2 := by
                change s(ι i2, ι j2) = s(a2, b2) at he2
                rw [Sym2.eq_iff] at he2
                rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨i2, j2, hι_mono.lt_iff_lt.mp ha2, rfl, rfl, rfl⟩
                · exact ⟨j2, i2, hι_mono.lt_iff_lt.mp ha2, Sym2.eq_swap, rfl, rfl⟩
              rcases h1 with ⟨p1, q1, hpq1, he1', rfl, rfl⟩
              rcases h2 with ⟨p2, q2, hpq2, he2', rfl, rfl⟩
              exact ⟨p1, q1, hpq1, p2, q2, hpq2, he1', he2',
                fun h => d1 (congrArg ι h), fun h => d2 (congrArg ι h),
                fun h => d3 (congrArg ι h), fun h => d4 (congrArg ι h),
                α, hα, act1, act2, heq⟩
      have hOnEdgeSet_img : ∀ (S' : Finset (Sym2 (Fin m))) (p : ℝ × ℝ),
          D'.OnEdgeSet S' p ↔ D.OnEdgeSet (S'.image (Sym2.map ι)) p := by
        intro S' p; constructor
        · rintro ⟨i, j, hij, hm, hon⟩
          exact ⟨ι i, ι j, hι_mono hij, Finset.mem_image.mpr ⟨s(i, j), hm, rfl⟩, hon⟩
        · rintro ⟨a, b, hab, hm, hon⟩
          rcases Finset.mem_image.mp hm with ⟨e', he', he⟩
          induction e' using Sym2.ind with
          | _ i j =>
            change s(ι i, ι j) = s(a, b) at he
            rw [Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨i, j, hι_mono.lt_iff_lt.mp hab, he', hon⟩
            · exact ⟨j, i, hι_mono.lt_iff_lt.mp hab, Sym2.eq_swap ▸ he', hon⟩
      have hT0_img : T0'.image (Sym2.map ι) = T0 := by
        ext e; simp [T0', T0, hw_ι, z, y]
      have hpar_T0_del : ∀ p : ℝ × ℝ, D'.edgeSetAboveParity T0' p = D.edgeSetAboveParity T0 p := by
        intro p
        simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount]
        apply congrArg (fun k => k % 2 == 1)
        refine Finset.card_bij (fun ij _ => (ι ij.1, ι ij.2)) ?_ ?_ ?_
        · intro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          rcases h with ⟨hij, hm, ha, hr⟩
          exact ⟨hι_mono hij, by rw [← hT0_img]; exact Finset.mem_image.mpr ⟨s(i, j), hm, rfl⟩, ha, hr⟩
        · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
          exact Prod.ext (ι.injective (Prod.mk.inj heq).1) (ι.injective (Prod.mk.inj heq).2)
        · intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          rcases h with ⟨hab, hm, ha, hr⟩
          rw [← hT0_img] at hm; rcases Finset.mem_image.mp hm with ⟨e', he', he⟩
          induction e' using Sym2.ind with
          | _ i j =>
            change s(ι i, ι j) = s(a, b) at he
            rw [Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(i, j), (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hι_mono.lt_iff_lt.mp hab, he', ha, hr⟩), rfl⟩
            · exact ⟨(j, i), (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hι_mono.lt_iff_lt.mp hab, Sym2.eq_swap ▸ he', ha, hr⟩), rfl⟩
      -- Step 1: v lies on Side_O(T0), i.e., edgeSetAboveParity D T0 (D.θ v, D.r v) = true!
      have hv_sideO : D.edgeSetAboveParity T0 (D.θ v, D.r v) = true := by
        rcases hv with ⟨γ, hcont, _, h0, ⟨kv, hkv1, hkv2⟩, hav⟩
        obtain ⟨hTeul, hTorig, _⟩ := D.triangle_eulerian_and_poles_unordered hwz_ne hwy_ne hzy_ne
        have hav_T0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T0 (γ t) := by
          intro t ht hon
          by_cases h1 : t = 1
          · subst h1
            apply D.vertex_not_on_triangle hvw_ne hvz_ne hvy_ne
            rcases hon with ⟨i, j, hij, hm, hon_ij⟩
            refine ⟨i, j, hij, hm, ?_⟩
            rw [D.onEdge_iff_wrap hij] at hon_ij ⊢
            have hw1 : wrapAngle (γ 1).1 = wrapAngle (D.θ v) := by
              have h1' : (γ 1).1 = D.θ v + (kv : ℝ) * (2 * Real.pi) := by linarith
              rw [h1', wrapAngle_add_int_mul]
            rwa [hw1, hkv2] at hon_ij
          · exact hav t ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
              (Or.inr (let ⟨i, j, hij, _, hon'⟩ := hon; ⟨i, j, hij, hon'⟩))
        have hc := D.eulerian_aboveParity_path_const T0 hTeul hcont hav_T0 1 ⟨zero_le_one, le_rfl⟩
        rw [hTorig (γ 0) h0] at hc
        have hper : D.edgeSetAboveParity T0 (D.θ v, D.r v) = D.edgeSetAboveParity T0 (γ 1) := by
          have hγ1_eq : γ 1 = ((γ 1).1, D.r v) := Prod.ext rfl hkv2
          have hw1 : wrapAngle (γ 1).1 = wrapAngle (D.θ v) := by
            have h1' : (γ 1).1 = D.θ v + (kv : ℝ) * (2 * Real.pi) := by linarith
            rw [h1', wrapAngle_add_int_mul]
          rw [hγ1_eq]
          unfold PolarGTDrawing.edgeSetAboveParity PolarGTDrawing.edgeSetAboveCount
          dsimp only; rw [hw1]
        exact hper.trans hc
      -- Step 2: Every point of s(v, w) or s(v, z) not on T0 has edgeSetAboveParity D T0 = true!
      have hvw_sideO : ∀ q : ℝ × ℝ, D.OnEdgeSet ({s(v, w)} : Finset (Sym2 (Fin (m + 1)))) q →
          ¬ D.OnEdgeSet T0 q → D.edgeSetAboveParity T0 q = true := by
        intro q ⟨a, b, hab, hm, hon⟩ hnot
        rw [Finset.mem_singleton] at hm
        have hu_end : v = a ∨ v = b := by
          rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rw [D.edge_noncrossing_triangle_aboveParity hwz_ne hwy_ne hzy_ne hab hu_end
          hvw_ne hvz_ne hvy_ne (hm ▸ hvw.2 _) (hm ▸ hvw.2 _) (hm ▸ hvw.2 _) hon hnot]
        exact hv_sideO
      have hvz_sideO : ∀ q : ℝ × ℝ, D.OnEdgeSet ({s(v, z)} : Finset (Sym2 (Fin (m + 1)))) q →
          ¬ D.OnEdgeSet T0 q → D.edgeSetAboveParity T0 q = true := by
        intro q ⟨a, b, hab, hm, hon⟩ hnot
        rw [Finset.mem_singleton] at hm
        have hu_end : v = a ∨ v = b := by
          rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have hnc1 : ¬ D.crossSystem.crosses s(a, b) s(w, z) := fun hcr =>
          D.crossSystem.disjoint (hm ▸ hcr) z ⟨by simp, by simp⟩
        have hnc2 : ¬ D.crossSystem.crosses s(a, b) s(w, y) := hm ▸ hnc_vz_wy
        have hnc3 : ¬ D.crossSystem.crosses s(a, b) s(z, y) := fun hcr =>
          D.crossSystem.disjoint (hm ▸ hcr) z ⟨by simp, by simp⟩
        rw [D.edge_noncrossing_triangle_aboveParity hwz_ne hwy_ne hzy_ne hab hu_end
          hvw_ne hvz_ne hvy_ne hnc1 hnc2 hnc3 hon hnot]
        exact hv_sideO
      -- Step 3: Every point of E0 \ T0 (with pos radius, not on T0) has edgeSetAboveParity D T0 = false!
      have hE0_sideZ : ∀ q : ℝ × ℝ, 0 < q.2 →
          (D.OnEdgeSet (E0 \ T0) q ∨ ∃ u : Fin (m + 1), u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ u ≠ y ∧ D.OnVertex u q) →
          ¬ D.OnEdgeSet T0 q → D.edgeSetAboveParity T0 q = false := by
        intro q hq_pos hq hnot
        rw [← hpar_T0_del q]
        have hnot' : ¬ D'.OnEdgeSet T0' q := by
          rwa [hOnEdgeSet_img T0' q, hT0_img]
        have hq' : D'.OnEdgeSet (E' \ T0') q ∨ ∃ u' : Fin m, u' ≠ w' ∧ u' ≠ z' ∧ u' ≠ y' ∧ D'.OnVertex u' q := by
          rcases hq with ⟨a, b, hab, hm, hon⟩ | ⟨u, huv, huw, huz, huy, hu_on⟩
          · left
            rw [Finset.mem_sdiff] at hm
            rcases Finset.mem_image.mp hm.1 with ⟨e', he', he⟩
            have hnot_T0' : e' ∉ T0' := fun h => hm.2 (by rw [← hT0_img]; exact Finset.mem_image.mpr ⟨e', h, he⟩)
            induction e' using Sym2.ind with
            | _ i j =>
              change s(ι i, ι j) = s(a, b) at he
              rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨i, j, hι_mono.lt_iff_lt.mp hab, Finset.mem_sdiff.mpr ⟨he', hnot_T0'⟩, hon⟩
              · exact ⟨j, i, hι_mono.lt_iff_lt.mp hab, Finset.mem_sdiff.mpr ⟨Sym2.eq_swap ▸ he', by rwa [Sym2.eq_swap]⟩, hon⟩
          · right
            obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq huv
            exact ⟨u', fun h => huw (hw_ι ▸ congrArg ι h), fun h => huz (congrArg ι h),
              fun h => huy (congrArg ι h), hu_on⟩
        exact D'.aboveParity_false_of_isPoleTriangularFace_origin hface'_zy hq_pos hq' hnot'
      -- Step 4: IsPlaneEdgeSet D.crossSystem E!
      have hE_simple : IsSimpleEdgeSet E := by
        intro e he; simp only [E, Finset.mem_insert] at he
        rcases he with rfl | rfl | he0
        · exact fun hd => hvw_ne (Sym2.mk_isDiag_iff.mp hd)
        · exact fun hd => hvz_ne (Sym2.mk_isDiag_iff.mp hd)
        · rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩
          induction e' using Sym2.ind with
          | _ a b =>
            intro hd; exact hplane'.1 s(a, b) he' (Sym2.mk_isDiag_iff.mpr (ι.injective (Sym2.mk_isDiag_iff.mp hd)))
      have hE_plane : IsPlaneEdgeSet D.crossSystem E := by
        refine ⟨hE_simple, fun e1 he1 e2 he2 hcr => ?_⟩
        -- Helper: s(v, z) cannot cross any edge e ∈ E0!
        have hno_vz_E0 : ∀ e ∈ E0, ¬ D.crossSystem.crosses s(v, z) e := by
          intro e he hcr_vz
          by_cases hT : e ∈ T0
          · simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hT
            rcases hT with rfl | rfl | rfl
            · exact D.crossSystem.disjoint hcr_vz z ⟨by simp, by simp⟩
            · exact hnc_vz_wy hcr_vz
            · exact D.crossSystem.disjoint hcr_vz z ⟨by simp, by simp⟩
          · -- Extract the crossing point q = (α, ρ) of s(v, z) and e ∈ E0 \ T0!
            rcases hcr_vz with ⟨a1, b1, h1, a2, b2, h2, he1', he2', d1, d2, d3, d4, α, hα, ha1, ha2, heq⟩
            let q : ℝ × ℝ := (α, D.radAt a1 b1 h1 α)
            have hq_pos : 0 < q.2 := by
              dsimp [q, PolarGTDrawing.radAt]; split_ifs with hle
              · exact D.edgeR_pos a1 b1 h1 (α + 2 * Real.pi) ⟨by linarith [hα.1, D.θ_lt_two_pi b1], by linarith⟩
              · exact D.edgeR_pos a1 b1 h1 α ⟨ha1.resolve_left hle, by linarith [hα.2, D.θ_pos a1]⟩
            have hq_on1 : D.OnEdge a1 b1 h1 q := (D.onEdge_iff_wrap h1 q).mpr
              ⟨by rw [wrapAngle_eq_self hα]; exact ha1, by rw [wrapAngle_eq_self hα]⟩
            have hq_on2 : D.OnEdge a2 b2 h2 q := (D.onEdge_iff_wrap h2 q).mpr
              ⟨by rw [wrapAngle_eq_self hα]; exact ha2, by rw [wrapAngle_eq_self hα]; exact heq⟩
            -- Can q lie on T0? NO! Because q is an interior point of s(v, z) (since s(v, z) crosses s(a2, b2) at α ≠ θ a1, θ b1,
            -- and s(v, z) doesn't cross any edge of T0!)
            have hq_not_T0 : ¬ D.OnEdgeSet T0 q := by
              rintro ⟨i, j, hij, hmT, honT⟩
              have hqT := (D.onEdge_iff_wrap hij q).mp honT
              rw [wrapAngle_eq_self hα] at hqT
              -- Note α ≠ θ a1, θ b1, θ a2, θ b2 (otherwise avoid_vertex contradicts crossing)!
              have hne_end : α ≠ D.θ a1 ∧ α ≠ D.θ b1 := by
                constructor <;> intro hαe
                · have hr : D.radAt a1 b1 h1 α = D.r a1 := by
                    simp [PolarGTDrawing.radAt, hαe, D.edgeR_end a1 b1 h1]
                  rw [hr] at heq
                  rcases lt_or_gt_of_ne d1 with hlt | hgt
                  · simp only [PolarGTDrawing.radAt, hαe, le_of_lt (D.θ_strictMono hlt), ↓reduceIte] at heq
                    exact (D.avoid_vertex a2 b2 h2 a1 d1 d2).1 hlt heq.symm
                  · have hnot : ¬ D.θ a1 ≤ D.θ a2 := not_le.mpr (D.θ_strictMono hgt)
                    have hb2a1 : b2 < a1 := by
                      rcases ha2 with h' | h'
                      · exact absurd (hαe ▸ h') hnot
                      · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne (hαe ▸ h') (fun h' => d2.symm (D.θ_strictMono.injective h')))
                    simp only [PolarGTDrawing.radAt, hαe, hnot, ↓reduceIte] at heq
                    exact (D.avoid_vertex a2 b2 h2 a1 d1 d2).2 hb2a1 heq.symm
                · have hnot1 : ¬ D.θ b1 ≤ D.θ a1 := not_le.mpr (D.θ_strictMono h1)
                  have hr : D.radAt a1 b1 h1 α = D.r b1 := by
                    simp [PolarGTDrawing.radAt, hαe, hnot1, D.edgeR_start a1 b1 h1]
                  rw [hr] at heq
                  rcases lt_or_gt_of_ne d3 with hlt | hgt
                  · simp only [PolarGTDrawing.radAt, hαe, le_of_lt (D.θ_strictMono hlt), ↓reduceIte] at heq
                    exact (D.avoid_vertex a2 b2 h2 b1 d3 d4).1 hlt heq.symm
                  · have hnot : ¬ D.θ b1 ≤ D.θ a2 := not_le.mpr (D.θ_strictMono hgt)
                    have hb2b1 : b2 < b1 := by
                      rcases ha2 with h' | h'
                      · exact absurd (hαe ▸ h') hnot
                      · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne (hαe ▸ h') (fun h' => d4.symm (D.θ_strictMono.injective h')))
                    simp only [PolarGTDrawing.radAt, hαe, hnot, ↓reduceIte] at heq
                    exact (D.avoid_vertex a2 b2 h2 b1 d3 d4).2 hb2b1 heq.symm
              have hne_pair : a1 ≠ i ∨ b1 ≠ j := by
                by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
                rw [← he1'] at hmT; simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hmT
                rcases hmT with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
                  first | exact hvw_ne hA | exact hvz_ne hA | exact hvy_ne hA
              by_cases hadj : a1 = i ∨ a1 = j ∨ b1 = i ∨ b1 = j
              · exact D.adj_disjoint a1 b1 h1 i j hij hne_pair hadj α hα ha1 hqT.1
                  (fun ⟨h', _⟩ => h'.elim hne_end.1 hne_end.2) hqT.2
              · push Not at hadj
                have hcr' : D.crossSystem.crosses s(v, z) s(i, j) :=
                  ⟨a1, b1, h1, i, j, hij, he1', rfl, hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2, α, hα, ha1, hqT.1, hqT.2⟩
                simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hmT
                rcases hmT with h | h | h <;> rw [h] at hcr'
                · exact D.crossSystem.disjoint hcr' z ⟨by simp, by simp⟩
                · exact hnc_vz_wy hcr'
                · exact D.crossSystem.disjoint hcr' z ⟨by simp, by simp⟩
            have hT_par := hvz_sideO q ⟨a1, b1, h1, by rw [← he1']; simp, hq_on1⟩ hq_not_T0
            have hF := hE0_sideZ q hq_pos
              (Or.inl ⟨a2, b2, h2, Finset.mem_sdiff.mpr ⟨he2' ▸ he, he2' ▸ hT⟩, hq_on2⟩) hq_not_T0
            exact Bool.false_ne_true (hF.symm.trans hT_par)
        simp only [E, Finset.mem_insert] at he1 he2
        rcases he1 with rfl | rfl | he1' <;> rcases he2 with rfl | rfl | he2'
        · exact D.crossSystem.disjoint hcr v ⟨by simp, by simp⟩
        · exact D.crossSystem.disjoint hcr v ⟨by simp, by simp⟩
        · exact hvw.2 e2 hcr
        · exact D.crossSystem.disjoint hcr v ⟨by simp, by simp⟩
        · exact D.crossSystem.disjoint hcr v ⟨by simp, by simp⟩
        · exact hno_vz_E0 e2 he2' hcr
        · exact hvw.2 e1 (D.crossSystem.symm hcr)
        · exact hno_vz_E0 e1 he1' (D.crossSystem.symm hcr)
        · rcases Finset.mem_image.mp he1' with ⟨f1, hf1, rfl⟩
          rcases Finset.mem_image.mp he2' with ⟨f2, hf2, rfl⟩
          exact hplane'.2 f1 hf1 f2 hf2 ((hcross_del f1 f2).mpr hcr)
      -- Step 5: D.IsPoleTriangularFace .origin E v w z!
      have hwz_in_E0 : s(w, z) ∈ E0 :=
        Finset.mem_image.mpr ⟨s(w', z'), hface'_zy.2.2.2.1, by simp [hw_ι, z]⟩
      have hface_new : D.IsPoleTriangularFace .origin E v w z :=
        D.inductive_step_pole_face E0 hvw_ne hvz_ne hvy_ne hwz_ne hwy_ne hzy_ne
          hwz_in_E0 hvw hcr_vy_wz hnc_vz_wy hv_sideO hvw_sideO hvz_sideO hE0_sideZ
      -- Step 6: Combine with insert_vertex_in_triangulation!
      obtain ⟨cyc, htri_new, hdeg_v, hadj_w, hadj_z⟩ :=
        insert_vertex_in_triangulation hm3 v E' cyc' hface'_zy.1 htri' hadj_z'
      refine ⟨E, cyc, z, hE_plane, by simpa [E, E0, ι, hw_ι, z] using htri_new,
        by simpa [E, E0, ι, hw_ι, z] using hdeg_v,
        by simpa [ι, hw_ι] using hadj_w,
        by simpa [ι, z] using hadj_z, hface_new⟩

/-- Core 1: Strengthened pole-vertex uncrossed-edge and polygon-triangulation theorem (`n ≥ 3`)
    for both poles `P ∈ {.origin, .infinity}`. -/
theorem generalized_twisted_pole_triangulation (n : ℕ) (hn : 3 ≤ n)
    (D : PolarGTDrawing n) (P : Pole) :
    (∃ v : Fin n, D.IncidentWithPoleCell P v) ∧
    ∀ v : Fin n, D.IncidentWithPoleCell P v →
      1 ≤ (uncrossedNeighbors D.crossSystem v).card ∧
      (uncrossedNeighbors D.crossSystem v).card ≤ 2 ∧
      ∀ w : Fin n, IsUncrossed D.crossSystem v w →
        ∃ (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n) (x : Fin n),
          IsPlaneEdgeSet D.crossSystem E ∧
          IsPolygonTriangulation E cyc ∧
          edgeDegree E v = 2 ∧
          (∃ i : Fin n, (cyc i = v ∧ cyc (cycNext i) = w) ∨ (cyc i = w ∧ cyc (cycNext i) = v)) ∧
          (∃ j : Fin n, (cyc j = v ∧ cyc (cycNext j) = x) ∨ (cyc j = x ∧ cyc (cycNext j) = v)) ∧
          D.IsPoleTriangularFace P E v w x := by
  cases P with
  | origin => exact generalized_twisted_pole_triangulation_origin n hn D
  | infinity =>
    have hinv := generalized_twisted_pole_triangulation_origin n hn D.invert
    have hunc_eq : ∀ v w : Fin n, IsUncrossed D.invert.crossSystem v w ↔ IsUncrossed D.crossSystem v w := by
      intro v w; simp only [IsUncrossed, D.invert_sameCrossings _ _]
    have hnb_eq : ∀ v : Fin n, uncrossedNeighbors D.invert.crossSystem v = uncrossedNeighbors D.crossSystem v := by
      intro v; ext w; simp only [uncrossedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, hunc_eq]
    have hpl_eq : ∀ E : Finset (Sym2 (Fin n)),
        IsPlaneEdgeSet D.invert.crossSystem E ↔ IsPlaneEdgeSet D.crossSystem E := by
      intro E; simp only [IsPlaneEdgeSet, D.invert_sameCrossings _ _]
    refine ⟨let ⟨v, hv⟩ := hinv.1; ⟨v, (D.invert_incidentWithPoleCell_origin v).mp hv⟩, fun v hv => ?_⟩
    have h2 := hinv.2 v ((D.invert_incidentWithPoleCell_origin v).mpr hv)
    rw [hnb_eq v] at h2
    refine ⟨h2.1, h2.2.1, fun w hvw => ?_⟩
    obtain ⟨E, cyc, x, hpl, htri, hdeg, hw, hx, hface⟩ := h2.2.2 w ((hunc_eq v w).mpr hvw)
    exact ⟨E, cyc, x, (hpl_eq E).mp hpl, htri, hdeg, hw, hx,
      (D.invert_isPoleTriangularFace_origin E v w x).mp hface⟩

end GeneralizedTwistedDrawings
