/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.PolarGeometry
public import GeneralizedTwistedDrawings.TwistedFive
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

/-- Finite minimum of positive real values over a `Finset`. -/
lemma exists_pos_le_all {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, δ ≤ f x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a t _ ih =>
    obtain ⟨δ, hδ, hle⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine ⟨min (f a) δ, lt_min (hf a (Finset.mem_insert_self a t)) hδ, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hle x hx)

private lemma convex_combo_abs_le {s ρ₁ ρ₂ c r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : |ρ₁ - c| ≤ r) (h2 : |ρ₂ - c| ≤ r) : |(1 - s) * ρ₁ + s * ρ₂ - c| ≤ r := by
  have h1a := (abs_le.mp h1).1; have h1b := (abs_le.mp h1).2
  have h2a := (abs_le.mp h2).1; have h2b := (abs_le.mp h2).2
  have ha1 : 0 ≤ (1 - s) * (ρ₁ - c + r) := mul_nonneg (sub_nonneg.mpr hs1) (by linarith)
  have ha2 : 0 ≤ s * (ρ₂ - c + r) := mul_nonneg hs0 (by linarith)
  have hb1 : 0 ≤ (1 - s) * (r - (ρ₁ - c)) := mul_nonneg (sub_nonneg.mpr hs1) (by linarith)
  have hb2 : 0 ≤ s * (r - (ρ₂ - c)) := mul_nonneg hs0 (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma triangle_finset_eq_of_set {n : ℕ} {p1 p2 p3 q1 q2 q3 : Fin n}
    (hEq : ({p1, p2, p3} : Finset (Fin n)) = {q1, q2, q3})
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp23 : p2 ≠ p3)
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3) :
    ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) = {s(q1, q2), s(q1, q3), s(q2, q3)} := by
  ext e
  induction e using Sym2.ind with
  | _ r t =>
    have hiff : ∀ {z1 z2 z3 : Fin n}, z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
        (s(r, t) ∈ ({s(z1, z2), s(z1, z3), s(z2, z3)} : Finset (Sym2 (Fin n))) ↔
          r ≠ t ∧ r ∈ ({z1, z2, z3} : Finset (Fin n)) ∧ t ∈ ({z1, z2, z3} : Finset (Fin n))) := by
      intro z1 z2 z3 h12 h13 h23
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
          first | exact ⟨by assumption, by simp, by simp⟩ | exact ⟨Ne.symm (by assumption), by simp, by simp⟩
      · rintro ⟨hrt, (rfl | rfl | rfl), (rfl | rfl | rfl)⟩ <;>
          first | exact absurd rfl hrt | simp
    rw [hiff hp12 hp13 hp23, hiff hq12 hq13 hq23, hEq]

private lemma finset3_eq_of_mem {α : Type*} [DecidableEq α] {a b c x y z : α}
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    ({a, b, c} : Finset α) = {x, y, z} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl); exact ha; exact hb; exact hc,
         by rintro (rfl | rfl | rfl); exact hx; exact hy; exact hz⟩

private lemma triangle_ordered_repr {n : ℕ} {p1 p2 p3 : Fin n}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧
      ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) = {s(a, b), s(a, c), s(b, c)} := by
  let S3 : Finset (Fin n) := {p1, p2, p3}
  have hS3 : S3.card = 3 := by simp [S3, h12, h13, h23]
  let e3 : Fin 3 ↪o Fin n := S3.orderEmbOfFin hS3
  have h01 : e3 0 < e3 1 := e3.strictMono (by decide)
  have h12' : e3 1 < e3 2 := e3.strictMono (by decide)
  have h02 : e3 0 < e3 2 := lt_trans h01 h12'
  have hsurj : ({p1, p2, p3} : Finset (Fin n)) = {e3 0, e3 1, e3 2} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S3 hS3 _
    · have hcL : ({p1, p2, p3} : Finset (Fin n)).card = 3 := hS3
      have hcR : ({e3 0, e3 1, e3 2} : Finset (Fin n)).card = 3 := by
        simp [ne_of_lt h01, ne_of_lt h02, ne_of_lt h12']
      omega
  exact ⟨e3 0, e3 1, e3 2, h01, h12',
    triangle_finset_eq_of_set hsurj h12 h13 h23 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h12')⟩

private lemma triangle_eulerian_unordered {n : ℕ} {p1 p2 p3 : Fin n}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    ∀ u : Fin n, Even (edgeDegree ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) u) := by
  obtain ⟨a, b, c, hab, hbc, hTeq⟩ := triangle_ordered_repr h12 h13 h23
  rw [hTeq]; exact triangle_eulerian hab hbc

private lemma PolarGTDrawing.triangle_aboveParity_pole_unordered {n : ℕ} (D : PolarGTDrawing n)
    {p1 p2 p3 : Fin n} (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (q : ℝ × ℝ) :
    (D.InPoleRegion .origin q →
      D.edgeSetAboveParity ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) q = true) ∧
    (D.InPoleRegion .infinity q →
      D.edgeSetAboveParity ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) q = false) := by
  obtain ⟨a, b, c, hab, hbc, hTeq⟩ := triangle_ordered_repr h12 h13 h23
  rw [hTeq]; exact D.triangle_aboveParity_pole hab hbc q

private lemma PolarGTDrawing.vertex_not_on_triangle_edges {n : ℕ} (D : PolarGTDrawing n)
    {w p1 p2 p3 : Fin n} (hw1 : w ≠ p1) (hw2 : w ≠ p2) (hw3 : w ≠ p3) :
    ¬ D.OnEdgeSet ({s(p1, p2), s(p1, p3), s(p2, p3)} : Finset (Sym2 (Fin n))) (D.θ w, D.r w) := by
  rintro ⟨i, j, hij, hmem, hon⟩
  have hne_i : i ≠ w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact hw1.symm | exact hw2.symm | exact hw3.symm
  have hne_j : j ≠ w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact hw1.symm | exact hw2.symm | exact hw3.symm
  rw [D.onEdge_iff_wrap hij, wrapAngle_eq_self ⟨le_of_lt (D.θ_pos w), D.θ_lt_two_pi w⟩] at hon
  rcases lt_or_gt_of_ne hne_i.symm with hwi | hiw
  · simp only [PolarGTDrawing.radAt, le_of_lt (D.θ_strictMono hwi), ↓reduceIte] at hon
    exact (D.avoid_vertex i j hij w hne_i.symm hne_j.symm).1 hwi hon.2.symm
  · have hnot_le : ¬ D.θ w ≤ D.θ i := not_le.mpr (D.θ_strictMono hiw)
    have hjw : j < w := by
      rcases hon.1 with h' | h'
      · exact absurd h' hnot_le
      · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne h' (fun he => hne_j (D.θ_strictMono.injective he)))
    simp only [PolarGTDrawing.radAt, hnot_le, ↓reduceIte] at hon
    exact (D.avoid_vertex i j hij w hne_i.symm hne_j.symm).2 hjw hon.2.symm

/-!
# Geometric Cut-Vertex Bridge (`polar_cut_is_valid_neighbor_cut`)

Connects the polar geometry of `PolarGTDrawing n` (`PolarGeometry.lean`) to the `T_5` cut-row
classification (`TwistedFive.lean`) and the combinatorial digraph theorem (`UncrossedEdge.lean`):
for every vertex `v` incident with the cell of pole `P`, cutting the CCW cyclic neighbor order at
`v` along a pole-cell path `γ` yields a linear embedding `ord : Fin (n - 1) ↪ Fin n` satisfying
`IsValidNeighborCut D.crossSystem v ord`.

Also exports `triangle_aboveParity_opp_across_crossing` (opposite triangle above-parity across
every crossing diagonal of a 4-subset), reused directly in Section 3 (`Induction.lean`).
-/

/-! ## 1. Combinatorial Formula for `edgeSetAboveParity` at a Fourth Vertex -/

/-- Boolean formula for `edgeSetAboveParity D {a, b, c} (D.θ u, D.r u)` when `u ∉ {a, b, c}`
    and `a < b < c`, expressed purely in terms of `triOrient`. -/
lemma PolarGTDrawing.triangle_aboveParity_at_vertex {n : ℕ} (D : PolarGTDrawing n)
    {a b c u : Fin n} (hab : a < b) (hbc : b < c)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) :
    let contrib (i j : Fin n) (hij : i < j) (_hui : u ≠ i) (_huj : u ≠ j) : Bool :=
      if h1 : u < i then D.triOrient u i j h1 hij
      else if h2 : j < u then !D.triOrient i j u hij h2
      else false
    D.edgeSetAboveParity ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) (D.θ u, D.r u) =
      xor (xor (contrib a b hab hua hub) (contrib a c (lt_trans hab hbc) hua huc))
          (contrib b c hbc hub huc) := by
  classical
  have hac := lt_trans hab hbc
  let T : Finset (Sym2 (Fin n)) := {s(a, b), s(a, c), s(b, c)}
  have hwrap : wrapAngle (D.θ u) = D.θ u :=
    wrapAngle_eq_self ⟨le_of_lt (D.θ_pos u), D.θ_lt_two_pi u⟩
  have hmemT : ∀ (i j : Fin n), i < j →
      (s(i, j) ∈ T ↔ (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)) := by
    intro i j hij
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd (lt_trans hij hab) (lt_irrefl _)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd (lt_trans hij hac) (lt_irrefl _)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd (lt_trans hij hbc) (lt_irrefl _)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hedge_iff : ∀ (i j : Fin n) (hij : i < j) (hui : u ≠ i) (huj : u ≠ j),
      (D.edgeActiveHO i j (D.θ u) ∧ D.r u < D.radAt i j hij (D.θ u)) ↔
        (if h1 : u < i then D.triOrient u i j h1 hij
         else if h2 : j < u then !D.triOrient i j u hij h2
         else false) = true := by
    intro i j hij hui huj
    by_cases h1 : u < i
    · simp only [h1, ↓reduceDIte]
      have hθ : D.θ u < D.θ i := D.θ_strictMono h1
      simp only [PolarGTDrawing.edgeActiveHO, PolarGTDrawing.radAt, hθ, le_of_lt hθ, ↓reduceIte,
        true_or, true_and]
      exact (D.triOrient_eq_true_iff h1 hij).symm
    · have hi_lt : i < u := lt_of_le_of_ne (not_lt.mp h1) hui.symm
      by_cases h2 : j < u
      · simp only [h1, h2, ↓reduceDIte]
        have hθi : D.θ i < D.θ u := D.θ_strictMono hi_lt
        have hθj : D.θ j < D.θ u := D.θ_strictMono h2
        have hnoti : ¬ D.θ u ≤ D.θ i := not_le.mpr hθi
        simp only [PolarGTDrawing.edgeActiveHO, PolarGTDrawing.radAt, hnoti, ↓reduceIte,
          le_of_lt hθj, or_true, true_and]
        cases hs : D.triOrient i j u hij h2
        · simp only [Bool.not_false, iff_true]
          exact (D.triangle_order_false hij h2 hs).2.2.2
        · simp only [Bool.not_true, Bool.false_eq_true, iff_false, not_lt]
          exact le_of_lt (D.triangle_order_true hij h2 hs).2.2.2
      · have hu_lt : u < j := lt_of_le_of_ne (not_lt.mp h2) huj
        simp only [h1, h2, ↓reduceDIte, Bool.false_eq_true, iff_false]
        rintro ⟨hact, _⟩
        rcases hact with h | h
        · exact not_lt.mpr (le_of_lt (D.θ_strictMono hi_lt)) h
        · exact not_le.mpr (D.θ_strictMono hu_lt) h
  -- Express edgeSetAboveCount as sum of 3 0/1 indicators on {(a,b), (a,c), (b,c)}
  let P (ij : Fin n × Fin n) : Prop :=
    ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ T ∧ D.edgeActiveHO ij.1 ij.2 (D.θ u) ∧
      D.r u < D.radAt ij.1 ij.2 h (D.θ u)
  have hsub : (Finset.univ : Finset (Fin n × Fin n)).filter P ⊆ {(a, b), (a, c), (b, c)} := by
    intro ⟨i, j⟩ h
    rcases (Finset.mem_filter.mp h).2 with ⟨hij, he, _, _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact (hmemT i j hij).mp he
  let b1 : Bool := if h1 : u < a then D.triOrient u a b h1 hab
    else if h2 : b < u then !D.triOrient a b u hab h2 else false
  let b2 : Bool := if h1 : u < a then D.triOrient u a c h1 hac
    else if h2 : c < u then !D.triOrient a c u hac h2 else false
  let b3 : Bool := if h1 : u < b then D.triOrient u b c h1 hbc
    else if h2 : c < u then !D.triOrient b c u hbc h2 else false
  have hp1 : P (a, b) ↔ b1 = true := by
    simp only [P, b1]
    exact ⟨fun ⟨_, _, ha, hr⟩ => (hedge_iff a b hab hua hub).mp ⟨ha, hr⟩,
      fun hb => let ⟨ha, hr⟩ := (hedge_iff a b hab hua hub).mpr hb
        ⟨hab, (hmemT a b hab).mpr (Or.inl ⟨rfl, rfl⟩), ha, hr⟩⟩
  have hp2 : P (a, c) ↔ b2 = true := by
    simp only [P, b2]
    exact ⟨fun ⟨_, _, ha, hr⟩ => (hedge_iff a c hac hua huc).mp ⟨ha, hr⟩,
      fun hb => let ⟨ha, hr⟩ := (hedge_iff a c hac hua huc).mpr hb
        ⟨hac, (hmemT a c hac).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ha, hr⟩⟩
  have hp3 : P (b, c) ↔ b3 = true := by
    simp only [P, b3]
    exact ⟨fun ⟨_, _, ha, hr⟩ => (hedge_iff b c hbc hub huc).mp ⟨ha, hr⟩,
      fun hb => let ⟨ha, hr⟩ := (hedge_iff b c hbc hub huc).mpr hb
        ⟨hbc, (hmemT b c hbc).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ha, hr⟩⟩
  have hfilt_eq : (Finset.univ : Finset (Fin n × Fin n)).filter P =
      ({(a, b), (a, c), (b, c)} : Finset (Fin n × Fin n)).filter P := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), hx⟩, fun hx => hx.2⟩
  have hd12 : ((a, b) : Fin n × Fin n) ≠ (a, c) := fun h => ne_of_lt hbc (Prod.mk.inj h).2
  have hd13 : ((a, b) : Fin n × Fin n) ≠ (b, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1
  have hd23 : ((a, c) : Fin n × Fin n) ≠ (b, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1
  have hcard : ((Finset.univ : Finset (Fin n × Fin n)).filter P).card =
      (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) := by
    rw [hfilt_eq]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have hite : ∀ (q : Bool) (Q : Prop) [Decidable Q], (q = true ↔ Q) →
        (if q = true then (1 : ℕ) else 0) = if Q then 1 else 0 := by
      intro q Q _ hiff
      by_cases c1 : q = true
      · simp [c1, hiff.mp c1]
      · simp [c1, mt hiff.mpr c1]
    rw [hite b1 (P (a, b)) hp1.symm, hite b2 (P (a, c)) hp2.symm, hite b3 (P (b, c)) hp3.symm]
    by_cases h1 : P (a, b) <;> by_cases h2 : P (a, c) <;> by_cases h3 : P (b, c) <;>
      simp [h1, h2, h3, hd12, hd13, hd23]
  have hcnt : D.edgeSetAboveCount {s(a, b), s(a, c), s(b, c)} (D.θ u, D.r u) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter P).card := by
    simp only [PolarGTDrawing.edgeSetAboveCount, hwrap]
    apply congrArg Finset.card
    ext x; simp only [P, T, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [PolarGTDrawing.edgeSetAboveParity, hcnt, hcard]
  change (((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)) % 2 == 1) =
    xor (xor b1 b2) b3
  generalize b1 = x1; generalize b2 = x2; generalize b3 = x3
  cases x1 <;> cases x2 <;> cases x3 <;> decide

/-- Opposite triangle above-parity across ANY crossing edge on 4 ordered vertices `a < b < c < d`:
    for all 4 endpoints of the unique crossing, `edgeSetAboveParity` at the two endpoints of each
    crossing edge are opposite (`≠`). -/
lemma PolarGTDrawing.triangle_aboveParity_opp_ordered {n : ℕ} (D : PolarGTDrawing n)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let pa := D.edgeSetAboveParity ({s(b, c), s(b, d), s(c, d)} : Finset (Sym2 (Fin n))) (D.θ a, D.r a)
    let pb := D.edgeSetAboveParity ({s(a, c), s(a, d), s(c, d)} : Finset (Sym2 (Fin n))) (D.θ b, D.r b)
    let pc := D.edgeSetAboveParity ({s(a, b), s(a, d), s(b, d)} : Finset (Sym2 (Fin n))) (D.θ c, D.r c)
    let pd := D.edgeSetAboveParity ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) (D.θ d, D.r d)
    (D.crossSystem.crosses s(a, d) s(b, c) → pa ≠ pd ∧ pb ≠ pc) ∧
    (D.crossSystem.crosses s(a, b) s(c, d) → pa ≠ pb ∧ pc ≠ pd) := by
  have hac := lt_trans hab hbc
  have had := lt_trans hac hcd
  have hbd := lt_trans hbc hcd
  obtain ⟨hqv, h_ad, h_ab, _⟩ := D.four_vertex_class hab hbc hcd
  have hpa := D.triangle_aboveParity_at_vertex hbc hcd (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt had)
  have hpb := D.triangle_aboveParity_at_vertex hac hcd (ne_of_lt hab).symm (ne_of_lt hbc) (ne_of_lt hbd)
  have hpc := D.triangle_aboveParity_at_vertex hab hbd (ne_of_lt hac).symm (ne_of_lt hbc).symm (ne_of_lt hcd)
  have hpd := D.triangle_aboveParity_at_vertex hab hbc (ne_of_lt had).symm (ne_of_lt hbd).symm (ne_of_lt hcd).symm
  have ha_eq : D.edgeSetAboveParity {s(b, c), s(b, d), s(c, d)} (D.θ a, D.r a) =
      xor (xor (D.triOrient a b c hab hbc) (D.triOrient a b d hab hbd)) (D.triOrient a c d hac hcd) := by
    simpa [hab, hac, had] using hpa
  have hb_eq : D.edgeSetAboveParity {s(a, c), s(a, d), s(c, d)} (D.θ b, D.r b) =
      xor (xor false false) (D.triOrient b c d hbc hcd) := by
    have hna : ¬ b < a := not_lt.mpr (le_of_lt hab)
    have hnc : ¬ c < b := not_lt.mpr (le_of_lt hbc)
    have hnd : ¬ d < b := not_lt.mpr (le_of_lt hbd)
    simpa [hna, hnc, hnd, hbc] using hpb
  have hc_eq : D.edgeSetAboveParity {s(a, b), s(a, d), s(b, d)} (D.θ c, D.r c) =
      xor (xor (!D.triOrient a b c hab hbc) false) false := by
    have hna : ¬ c < a := not_lt.mpr (le_of_lt hac)
    have hnb : ¬ c < b := not_lt.mpr (le_of_lt hbc)
    have hnd : ¬ d < c := not_lt.mpr (le_of_lt hcd)
    simpa [hna, hnb, hnd, hbc] using hpc
  have hd_eq : D.edgeSetAboveParity {s(a, b), s(a, c), s(b, c)} (D.θ d, D.r d) =
      xor (xor (!D.triOrient a b d hab hbd) (!D.triOrient a c d hac hcd)) (!D.triOrient b c d hbc hcd) := by
    have hna : ¬ d < a := not_lt.mpr (le_of_lt had)
    have hnb : ¬ d < b := not_lt.mpr (le_of_lt hbd)
    simpa [hna, hnb, hbd, hcd] using hpd
  have hdec : ∀ b1 b2 b3 b4 : Bool, quadValid b1 b2 b3 b4 = true →
      (b1 = b4 → xor (xor b1 b2) b3 ≠ xor (xor (!b2) (!b3)) (!b4) ∧
        xor (xor false false) b4 ≠ xor (xor (!b1) false) false) ∧
      (b1 ≠ b4 → xor (xor b1 b2) b3 ≠ xor (xor false false) b4 ∧
        xor (xor (!b1) false) false ≠ xor (xor (!b2) (!b3)) (!b4)) := by
    decide
  have hres := hdec _ _ _ _ hqv
  refine ⟨fun hcr => ?_, fun hcr => ?_⟩
  · rw [ha_eq, hb_eq, hc_eq, hd_eq]; exact hres.1 (h_ad.mp hcr)
  · rw [ha_eq, hb_eq, hc_eq, hd_eq]; exact hres.2 (h_ab.mp hcr)

/-- Unordered version of opposite triangle above-parity: if `s(u, w)` crosses `s(x, y)` in `D`,
    then `edgeSetAboveParity D {u, x, y} (D.θ w, D.r w) ≠ edgeSetAboveParity D {w, x, y} (D.θ u, D.r u)`. -/
lemma PolarGTDrawing.triangle_aboveParity_opp_across_crossing {n : ℕ} (D : PolarGTDrawing n)
    {u w x y : Fin n} (hcr : D.crossSystem.crosses s(u, w) s(x, y)) :
    D.edgeSetAboveParity ({s(u, x), s(u, y), s(x, y)} : Finset (Sym2 (Fin n))) (D.θ w, D.r w) ≠
    D.edgeSetAboveParity ({s(w, x), s(w, y), s(x, y)} : Finset (Sym2 (Fin n))) (D.θ u, D.r u) := by
  have hdisj := D.crossSystem.disjoint hcr
  have hnd := D.crossSystem.nondeg hcr
  have huw : u ≠ w := fun h => hnd.1 (Sym2.mk_isDiag_iff.mpr h)
  have hxy : x ≠ y := fun h => hnd.2 (Sym2.mk_isDiag_iff.mpr h)
  have hux : u ≠ x := fun h => hdisj u ⟨by simp, by simp [h]⟩
  have huy : u ≠ y := fun h => hdisj u ⟨by simp, by simp [h]⟩
  have hwx : w ≠ x := fun h => hdisj w ⟨by simp, by simp [h]⟩
  have hwy : w ≠ y := fun h => hdisj w ⟨by simp, by simp [h]⟩
  have hset_eq : ∀ {p q r : Fin n},
      ({s(p, q), s(p, r), s(q, r)} : Finset (Sym2 (Fin n))) = {s(p, r), s(p, q), s(q, r)} := by
    intro p q r; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have htri_symm : ∀ {p q r : Fin n},
      ({s(p, q), s(p, r), s(q, r)} : Finset (Sym2 (Fin n))) = {s(q, p), s(q, r), s(p, r)} := by
    intro p q r; ext e
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_swap (a := q) (b := p)]; tauto
  -- Sort {u, w, x, y} into a < b < c < d
  let S : Finset (Fin n) := {u, w, x, y}
  have hScard : S.card = 4 := by simp [S, huw, hux, huy, hwx, hwy, hxy]
  let emb : Fin 4 ↪o Fin n := S.orderEmbOfFin hScard
  let a := emb 0; let b := emb 1; let c := emb 2; let d := emb 3
  have hab : a < b := emb.strictMono (by decide)
  have hbc : b < c := emb.strictMono (by decide)
  have hcd : c < d := emb.strictMono (by decide)
  have h4 := D.four_vertex_class hab hbc hcd
  have hopp := D.triangle_aboveParity_opp_ordered hab hbc hcd
  have hmemS : ∀ z : Fin n, z ∈ S → z = a ∨ z = b ∨ z = c ∨ z = d := by
    intro z hz
    have hsurj : Finset.univ.image emb = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem S hScard i
      · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin, hScard]
    rw [← hsurj] at hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    fin_cases i <;> simp [a, b, c, d]
  -- Identify {u, w} and {x, y} among the 3 matchings of {a, b, c, d}
  have hu_in := hmemS u (by simp [S])
  have hw_in := hmemS w (by simp [S])
  have hx_in := hmemS x (by simp [S])
  have hy_in := hmemS y (by simp [S])
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  -- WLOG check the 4 possible ordered assignments of (u, w) with s(u, w) ∈ {s(a,d), s(b,c), s(a,b), s(c,d)}
  have hnot_ac : ¬ (s(u, w) = s(a, c) ∧ s(x, y) = s(b, d)) ∧ ¬ (s(u, w) = s(b, d) ∧ s(x, y) = s(a, c)) := by
    refine ⟨fun ⟨h1, h2⟩ => h4.2.2.2 (h1 ▸ h2 ▸ hcr),
      fun ⟨h1, h2⟩ => h4.2.2.2 (D.crossSystem.symm (h1 ▸ h2 ▸ hcr))⟩
  have hmatch : (s(u, w) = s(a, d) ∧ s(x, y) = s(b, c)) ∨
      (s(u, w) = s(b, c) ∧ s(x, y) = s(a, d)) ∨
      (s(u, w) = s(a, b) ∧ s(x, y) = s(c, d)) ∨
      (s(u, w) = s(c, d) ∧ s(x, y) = s(a, b)) := by
    have htwo : ∀ {p q r t : Fin n}, p ≠ q → (p = r ∨ p = t) → (q = r ∨ q = t) → s(p, q) = s(r, t) := by
      intro p q r t hpq hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hpq
    have ha_hit : u = a ∨ w = a ∨ x = a ∨ y = a := by
      have hm : a ∈ S := Finset.orderEmbOfFin_mem S hScard 0
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h <;> simp [h]
    have hpair3 : ∀ {p1 p2 p3 : Fin n},
        (p1 = b ∨ p1 = c ∨ p1 = d) → (p2 = b ∨ p2 = c ∨ p2 = d) → (p3 = b ∨ p3 = c ∨ p3 = d) →
        p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        (s(a, p1) = s(a, d) ∧ s(p2, p3) = s(b, c)) ∨
        (s(a, p1) = s(a, b) ∧ s(p2, p3) = s(c, d)) ∨
        (s(a, p1) = s(a, c) ∧ s(p2, p3) = s(b, d)) := by
      intro p1 p2 p3 h1 h2 h3 h12 h13 h23
      rcases h1 with rfl | rfl | rfl
      · right; left; exact ⟨rfl, htwo h23 (h2.resolve_left h12.symm) (h3.resolve_left h13.symm)⟩
      · right; right
        have h2' : p2 = b ∨ p2 = d := by rcases h2 with h | h | h; exact Or.inl h; exact absurd h h12.symm; exact Or.inr h
        have h3' : p3 = b ∨ p3 = d := by rcases h3 with h | h | h; exact Or.inl h; exact absurd h h13.symm; exact Or.inr h
        exact ⟨rfl, htwo h23 h2' h3'⟩
      · left
        have h2' : p2 = b ∨ p2 = c := by rcases h2 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h h12.symm
        have h3' : p3 = b ∨ p3 = c := by rcases h3 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h h13.symm
        exact ⟨rfl, htwo h23 h2' h3'⟩
    rcases ha_hit with h_ua | h_wa | h_xa | h_ya
    · rw [h_ua] at hu_in huw hux huy ⊢
      rcases hpair3 (hw_in.resolve_left huw.symm) (hx_in.resolve_left hux.symm) (hy_in.resolve_left huy.symm)
          hwx hwy hxy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd (by simpa [h_ua] using h) hnot_ac.1
    · rw [h_wa] at hw_in huw hwx hwy ⊢
      rcases hpair3 (hu_in.resolve_left huw) (hx_in.resolve_left hwx.symm) (hy_in.resolve_left hwy.symm)
          hux huy hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Sym2.eq_swap.trans h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap.trans h1, h2⟩))
      · exact absurd ⟨by simpa [h_wa] using Sym2.eq_swap.trans h1, h2⟩ hnot_ac.1
    · rw [h_xa] at hx_in hux hwx hxy ⊢
      rcases hpair3 (hy_in.resolve_left hxy.symm) (hu_in.resolve_left hux) (hw_in.resolve_left hwx)
          huy.symm hwy.symm huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
      · exact absurd ⟨h2, by simpa [h_xa] using h1⟩ hnot_ac.2
    · rw [h_ya] at hy_in huy hwy hxy ⊢
      rcases hpair3 (hx_in.resolve_left hxy) (hu_in.resolve_left huy) (hw_in.resolve_left hwy)
          hux.symm hwx.symm huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h2, Sym2.eq_swap.trans h1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h2, Sym2.eq_swap.trans h1⟩))
      · exact absurd ⟨h2, by simpa [h_ya] using Sym2.eq_swap.trans h1⟩ hnot_ac.2
  have htri_sym : ∀ {p q1 q2 r1 r2 : Fin n},
      s(q1, q2) = s(r1, r2) →
      ({s(p, q1), s(p, q2), s(q1, q2)} : Finset (Sym2 (Fin n))) = {s(p, r1), s(p, r2), s(r1, r2)} := by
    intro p q1 q2 r1 r2 h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_swap (a := r2) (b := r1)]
      exact ⟨by rintro (h | h | h); exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
             by rintro (h | h | h); exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
  rcases hmatch with ⟨huw', hxy'⟩ | ⟨huw', hxy'⟩ | ⟨huw', hxy'⟩ | ⟨huw', hxy'⟩
  · have hcr' : D.crossSystem.crosses s(a, d) s(b, c) := huw' ▸ hxy' ▸ hcr
    have h1 := (hopp.1 hcr').1
    rw [htri_sym hxy', htri_sym hxy']
    have hT_d : ({s(d, b), s(d, c), s(b, c)} : Finset (Sym2 (Fin n))) = {s(b, c), s(b, d), s(c, d)} :=
      triangle_finset_eq_of_set
        (finset3_eq_of_mem (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl))
        (ne_of_lt hbd).symm (ne_of_lt hcd).symm (ne_of_lt hbc)
        (ne_of_lt hbc) (ne_of_lt hbd) (ne_of_lt hcd)
    rcases Sym2.eq_iff.mp huw' with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw, hT_d]; exact h1.symm
    · rw [hu, hw, hT_d]; exact h1
  · have hcr' : D.crossSystem.crosses s(a, d) s(b, c) := D.crossSystem.symm (huw' ▸ hxy' ▸ hcr)
    have h1 := (hopp.1 hcr').2
    rw [htri_sym hxy', htri_sym hxy']
    have hT_b : ({s(b, a), s(b, d), s(a, d)} : Finset (Sym2 (Fin n))) = {s(a, b), s(a, d), s(b, d)} :=
      triangle_finset_eq_of_set
        (finset3_eq_of_mem (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
          (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)))
        (ne_of_lt hab).symm (ne_of_lt hbd) (ne_of_lt had)
        (ne_of_lt hab) (ne_of_lt had) (ne_of_lt hbd)
    have hT_c : ({s(c, a), s(c, d), s(a, d)} : Finset (Sym2 (Fin n))) = {s(a, c), s(a, d), s(c, d)} :=
      triangle_finset_eq_of_set
        (finset3_eq_of_mem (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
          (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)))
        (ne_of_lt hac).symm (ne_of_lt hcd) (ne_of_lt had)
        (ne_of_lt hac) (ne_of_lt had) (ne_of_lt hcd)
    rcases Sym2.eq_iff.mp huw' with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw, hT_b, hT_c]; exact h1.symm
    · rw [hu, hw, hT_b, hT_c]; exact h1
  · have hcr' : D.crossSystem.crosses s(a, b) s(c, d) := huw' ▸ hxy' ▸ hcr
    have h1 := (hopp.2 hcr').1
    rw [htri_sym hxy', htri_sym hxy']
    rcases Sym2.eq_iff.mp huw' with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw]; exact h1.symm
    · rw [hu, hw]; exact h1
  · have hcr' : D.crossSystem.crosses s(a, b) s(c, d) := D.crossSystem.symm (huw' ▸ hxy' ▸ hcr)
    have h1 := (hopp.2 hcr').2
    rw [htri_sym hxy', htri_sym hxy']
    have hT_c : ({s(c, a), s(c, b), s(a, b)} : Finset (Sym2 (Fin n))) = {s(a, b), s(a, c), s(b, c)} :=
      triangle_finset_eq_of_set
        (finset3_eq_of_mem (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl))
        (ne_of_lt hac).symm (ne_of_lt hbc).symm (ne_of_lt hab)
        (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbc)
    have hT_d : ({s(d, a), s(d, b), s(a, b)} : Finset (Sym2 (Fin n))) = {s(a, b), s(a, d), s(b, d)} :=
      triangle_finset_eq_of_set
        (finset3_eq_of_mem (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl))
        (ne_of_lt had).symm (ne_of_lt hbd).symm (ne_of_lt hab)
        (ne_of_lt hab) (ne_of_lt had) (ne_of_lt hbd)
    rcases Sym2.eq_iff.mp huw' with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw, hT_c, hT_d]; exact h1.symm
    · rw [hu, hw, hT_c, hT_d]; exact h1

/-! ## 2. Parity-Flip Helpers (Vertical Segment and Transverse Crossing) -/

/-- Moving vertically across a single active edge `s(i, j) ∈ Γ` at a non-vertex angle `α ∈ (0, 2π)`
    flips `edgeSetAboveParity D Γ`. -/
lemma PolarGTDrawing.aboveParity_flip_vertical {n : ℕ} (D : PolarGTDrawing n)
    (Γ : Finset (Sym2 (Fin n)))
    {i₀ j₀ : Fin n} (h₀ : i₀ < j₀) (he₀ : s(i₀, j₀) ∈ Γ)
    {α ρ₁ ρ₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hact₀ : D.edgeActiveHO i₀ j₀ α)
    (hρ₁ : ρ₁ < D.radAt i₀ j₀ h₀ α) (hρ₂ : D.radAt i₀ j₀ h₀ α < ρ₂)
    (hother : ∀ (i j : Fin n) (h : i < j), s(i, j) ∈ Γ → (i, j) ≠ (i₀, j₀) →
      D.edgeActiveHO i j α → D.radAt i j h α < ρ₁ ∨ ρ₂ < D.radAt i j h α) :
    D.edgeSetAboveParity Γ (α, ρ₁) ≠ D.edgeSetAboveParity Γ (α, ρ₂) := by
  classical
  have hwrap : wrapAngle α = α := wrapAngle_eq_self ⟨le_of_lt hα.1, hα.2⟩
  let S₁ : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij =>
    ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 α ∧ ρ₁ < D.radAt ij.1 ij.2 h α)
  let S₂ : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij =>
    ∃ h : ij.1 < ij.2, s(ij.1, ij.2) ∈ Γ ∧ D.edgeActiveHO ij.1 ij.2 α ∧ ρ₂ < D.radAt ij.1 ij.2 h α)
  have hnot_in₂ : (i₀, j₀) ∉ S₂ := by
    intro hm
    rcases (Finset.mem_filter.mp hm).2 with ⟨_, _, _, hlt⟩
    linarith
  have hS₁_eq : S₁ = insert (i₀, j₀) S₂ := by
    ext ⟨i, j⟩
    simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, he, hact, hlt⟩
      by_cases heq : (i, j) = (i₀, j₀)
      · exact Or.inl (Prod.mk.inj heq)
      · right
        refine ⟨hij, he, hact, ?_⟩
        rcases hother i j hij he heq hact with hlt' | hgt'
        · linarith
        · exact hgt'
    · rintro (⟨rfl, rfl⟩ | ⟨hij, he, hact, hlt⟩)
      · exact ⟨h₀, he₀, hact₀, hρ₁⟩
      · exact ⟨hij, he, hact, lt_trans (lt_trans hρ₁ hρ₂) hlt⟩
  have hcard : S₁.card = S₂.card + 1 := by
    rw [hS₁_eq, Finset.card_insert_of_notMem hnot_in₂]
  have hcnt1 : D.edgeSetAboveCount Γ (α, ρ₁) = S₁.card := by
    simp only [PolarGTDrawing.edgeSetAboveCount, hwrap]
    apply congrArg Finset.card
    ext x; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcnt2 : D.edgeSetAboveCount Γ (α, ρ₂) = S₂.card := by
    simp only [PolarGTDrawing.edgeSetAboveCount, hwrap]
    apply congrArg Finset.card
    ext x; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [PolarGTDrawing.edgeSetAboveParity, hcnt1, hcnt2, hcard]
  intro heq
  have h1 : ((S₂.card + 1) % 2 == 1) = true ↔ (S₂.card + 1) % 2 = 1 := beq_iff_eq
  have h2 : (S₂.card % 2 == 1) = true ↔ S₂.card % 2 = 1 := beq_iff_eq
  rw [heq] at h1
  have heq' : (S₂.card + 1) % 2 = 1 ↔ S₂.card % 2 = 1 := h1.symm.trans h2
  omega

/-- Local sign-change neighborhood around a transverse crossing point `tStar` of disjoint edges. -/
private lemma PolarGTDrawing.crossing_edge_sign_change {n : ℕ} (D : PolarGTDrawing n)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (hdisj_idx : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂)
    {t_lo t_hi tStar : ℝ} (htStar_oo : tStar ∈ Set.Ioo t_lo t_hi)
    (htStar_dom : tStar ∈ Set.Ioo (D.θ j₁) (D.θ i₁ + 2 * Real.pi))
    {kStar : ℤ}
    (hkStar_in : tStar - (kStar : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j₂) (D.θ i₂ + 2 * Real.pi))
    (hkStar_eq : D.edgeR i₁ j₁ h₁ tStar = D.edgeR i₂ j₂ h₂ (tStar - (kStar : ℝ) * (2 * Real.pi))) :
    ∃ ε : ℝ, 0 < ε ∧
      t_lo < tStar - ε ∧ tStar + ε < t_hi ∧
      (∀ x ∈ Set.Icc (tStar - ε) (tStar + ε),
        x - (kStar : ℝ) * (2 * Real.pi) ∈ Set.Ioo (D.θ j₂) (D.θ i₂ + 2 * Real.pi)) ∧
      (∀ x ∈ Set.Ioo (tStar - ε) tStar, ∀ y ∈ Set.Ioo tStar (tStar + ε),
        (D.edgeR i₁ j₁ h₁ x - D.edgeR i₂ j₂ h₂ (x - (kStar : ℝ) * (2 * Real.pi))) *
        (D.edgeR i₁ j₁ h₁ y - D.edgeR i₂ j₂ h₂ (y - (kStar : ℝ) * (2 * Real.pi))) < 0) := by
  have hnot_lo : tStar - (kStar : ℝ) * (2 * Real.pi) ≠ D.θ j₂ := by
    intro heq
    have hr : D.edgeR i₁ j₁ h₁ tStar = D.r j₂ := by rw [hkStar_eq, heq, D.edgeR_start i₂ j₂ h₂]
    have hwt := (D.onEdge_iff_wrap h₁ (tStar, D.edgeR i₁ j₁ h₁ tStar)).mp
      ⟨0, by simpa using ⟨le_of_lt htStar_dom.1, le_of_lt htStar_dom.2⟩, by simp⟩
    have hwa : wrapAngle tStar = D.θ j₂ :=
      (wrapAngle_sub_int_mul tStar kStar).symm.trans
        (by rw [heq]; exact wrapAngle_eq_self ⟨le_of_lt (D.θ_pos j₂), D.θ_lt_two_pi j₂⟩)
    rw [hwa, hr] at hwt
    rcases lt_or_gt_of_ne hdisj_idx.2.1.symm with hlt | hgt
    · have hle : D.θ j₂ ≤ D.θ i₁ := le_of_lt (D.θ_strictMono hlt)
      simp only [PolarGTDrawing.radAt, hle, ↓reduceIte] at hwt
      exact (D.avoid_vertex i₁ j₁ h₁ j₂ hdisj_idx.2.1.symm hdisj_idx.2.2.2.symm).1 hlt hwt.2.symm
    · have hnot_le : ¬ D.θ j₂ ≤ D.θ i₁ := not_le.mpr (D.θ_strictMono hgt)
      have hj1_lt : j₁ < j₂ := by
        rcases hwt.1 with h | h
        · exact absurd h hnot_le
        · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne h (fun he => hdisj_idx.2.2.2 (D.θ_strictMono.injective he)))
      simp only [PolarGTDrawing.radAt, hnot_le, ↓reduceIte] at hwt
      exact (D.avoid_vertex i₁ j₁ h₁ j₂ hdisj_idx.2.1.symm hdisj_idx.2.2.2.symm).2 hj1_lt hwt.2.symm
  have hnot_hi : tStar - (kStar : ℝ) * (2 * Real.pi) ≠ D.θ i₂ + 2 * Real.pi := by
    intro heq
    have hr : D.edgeR i₁ j₁ h₁ tStar = D.r i₂ := by rw [hkStar_eq, heq, D.edgeR_end i₂ j₂ h₂]
    have hwt := (D.onEdge_iff_wrap h₁ (tStar, D.edgeR i₁ j₁ h₁ tStar)).mp
      ⟨0, by simpa using ⟨le_of_lt htStar_dom.1, le_of_lt htStar_dom.2⟩, by simp⟩
    have hwa : wrapAngle tStar = D.θ i₂ := by
      have h1 : tStar - ((kStar + 1 : ℤ) : ℝ) * (2 * Real.pi) = D.θ i₂ := by push_cast; linarith
      exact (wrapAngle_sub_int_mul tStar (kStar + 1)).symm.trans
        (by rw [h1]; exact wrapAngle_eq_self ⟨le_of_lt (D.θ_pos i₂), D.θ_lt_two_pi i₂⟩)
    rw [hwa, hr] at hwt
    rcases lt_or_gt_of_ne hdisj_idx.1.symm with hlt | hgt
    · have hle : D.θ i₂ ≤ D.θ i₁ := le_of_lt (D.θ_strictMono hlt)
      simp only [PolarGTDrawing.radAt, hle, ↓reduceIte] at hwt
      exact (D.avoid_vertex i₁ j₁ h₁ i₂ hdisj_idx.1.symm hdisj_idx.2.2.1.symm).1 hlt hwt.2.symm
    · have hnot_le : ¬ D.θ i₂ ≤ D.θ i₁ := not_le.mpr (D.θ_strictMono hgt)
      have hj1_lt : j₁ < i₂ := by
        rcases hwt.1 with h | h
        · exact absurd h hnot_le
        · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne h (fun he => hdisj_idx.2.2.1 (D.θ_strictMono.injective he)))
      simp only [PolarGTDrawing.radAt, hnot_le, ↓reduceIte] at hwt
      exact (D.avoid_vertex i₁ j₁ h₁ i₂ hdisj_idx.1.symm hdisj_idx.2.2.1.symm).2 hj1_lt hwt.2.symm
  have hlo_lt : D.θ j₂ < tStar - (kStar : ℝ) * (2 * Real.pi) := lt_of_le_of_ne hkStar_in.1 hnot_lo.symm
  have hhi_lt : tStar - (kStar : ℝ) * (2 * Real.pi) < D.θ i₂ + 2 * Real.pi := lt_of_le_of_ne hkStar_in.2 hnot_hi
  have hk_cases : kStar = 0 ∨ kStar = -1 ∨ kStar = 1 := by
    have ht1 : 0 < tStar := lt_trans (D.θ_pos j₁) htStar_dom.1
    have ht2 : tStar < 4 * Real.pi := by linarith [htStar_dom.2, D.θ_lt_two_pi i₁]
    have hs1 : 0 < tStar - (kStar : ℝ) * (2 * Real.pi) := lt_trans (D.θ_pos j₂) hlo_lt
    have hs2 : tStar - (kStar : ℝ) * (2 * Real.pi) < 4 * Real.pi := by linarith [hhi_lt, D.θ_lt_two_pi i₂]
    have hlo_k : (-2 : ℝ) < (kStar : ℝ) := by
      by_contra hle; push Not at hle
      have : (kStar : ℝ) * (2 * Real.pi) ≤ (-2 : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      linarith
    have hhi_k : (kStar : ℝ) < 2 := by
      by_contra hge; push Not at hge
      have : (2 : ℝ) * (2 * Real.pi) ≤ (kStar : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hge (by positivity)
      linarith
    have h1 : (-2 : ℤ) < kStar := by exact_mod_cast hlo_k
    have h2 : kStar < (2 : ℤ) := by exact_mod_cast hhi_k
    omega
  have hraw : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ Set.Ioo (tStar - ε₀) tStar, ∀ y ∈ Set.Ioo tStar (tStar + ε₀),
      (D.edgeR i₁ j₁ h₁ x - D.edgeR i₂ j₂ h₂ (x - (kStar : ℝ) * (2 * Real.pi))) *
      (D.edgeR i₁ j₁ h₁ y - D.edgeR i₂ j₂ h₂ (y - (kStar : ℝ) * (2 * Real.pi))) < 0 := by
    rcases hk_cases with rfl | rfl | rfl
    · simp only [Int.cast_zero, zero_mul, sub_zero] at hkStar_in hkStar_eq hlo_lt hhi_lt ⊢
      have hmin_le : tStar - 2 * Real.pi ≤ min (D.θ i₁) (D.θ i₂) :=
        le_min (by linarith [htStar_dom.2]) (by linarith [hkStar_in.2])
      exact (D.proper_crossing i₁ j₁ h₁ i₂ j₂ h₂
        hdisj_idx.1 hdisj_idx.2.1 hdisj_idx.2.2.1 hdisj_idx.2.2.2).1 tStar
        ⟨max_le (le_of_lt htStar_dom.1) hkStar_in.1, by linarith⟩ hkStar_eq
    · have hj1i2 : j₁ < i₂ := D.θ_strictMono.lt_iff_lt.mp (by push_cast at hhi_lt; linarith [htStar_dom.1])
      have hpc := (D.proper_crossing i₁ j₁ h₁ i₂ j₂ h₂
        hdisj_idx.1 hdisj_idx.2.1 hdisj_idx.2.2.1 hdisj_idx.2.2.2).2 hj1i2 tStar
        ⟨le_of_lt htStar_dom.1, by push_cast at hhi_lt; linarith⟩
        (by simpa [sub_neg_eq_add] using hkStar_eq)
      simpa [sub_neg_eq_add] using hpc
    · have hj2i1 : j₂ < i₁ := D.θ_strictMono.lt_iff_lt.mp (by
        simp only [Int.cast_one, one_mul] at hlo_lt; linarith [htStar_dom.2])
      have hpc := (D.proper_crossing i₂ j₂ h₂ i₁ j₁ h₁
        hdisj_idx.1.symm hdisj_idx.2.2.1.symm hdisj_idx.2.1.symm hdisj_idx.2.2.2.symm).2 hj2i1
        (tStar - 2 * Real.pi)
        ⟨by push_cast at hlo_lt; linarith, by linarith [htStar_dom.2]⟩
        (by simpa [sub_add_cancel] using hkStar_eq.symm)
      rcases hpc with ⟨ε₀, hε₀, hsign⟩
      refine ⟨ε₀, hε₀, fun x hx y hy => ?_⟩
      have h1 := hsign (x - 2 * Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (y - 2 * Real.pi) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hEq : (D.edgeR i₁ j₁ h₁ x - D.edgeR i₂ j₂ h₂ (x - (1 : ℤ) * (2 * Real.pi))) *
          (D.edgeR i₁ j₁ h₁ y - D.edgeR i₂ j₂ h₂ (y - (1 : ℤ) * (2 * Real.pi))) =
          (D.edgeR i₂ j₂ h₂ (x - 2 * Real.pi) - D.edgeR i₁ j₁ h₁ (x - 2 * Real.pi + 2 * Real.pi)) *
          (D.edgeR i₂ j₂ h₂ (y - 2 * Real.pi) - D.edgeR i₁ j₁ h₁ (y - 2 * Real.pi + 2 * Real.pi)) := by
        push_cast; simp only [one_mul, sub_add_cancel]; ring
      rw [hEq]; exact h1
  rcases hraw with ⟨ε₀, hε₀, hsign⟩
  let ε := min (min (ε₀ / 2) (min ((tStar - t_lo) / 2) ((t_hi - tStar) / 2)))
    (min ((tStar - (kStar : ℝ) * (2 * Real.pi) - D.θ j₂) / 2)
         ((D.θ i₂ + 2 * Real.pi - (tStar - (kStar : ℝ) * (2 * Real.pi))) / 2))
  refine ⟨ε, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ε, lt_min_iff]
    exact ⟨⟨half_pos hε₀, half_pos (sub_pos.mpr htStar_oo.1), half_pos (sub_pos.mpr htStar_oo.2)⟩,
      half_pos (sub_pos.mpr hlo_lt), half_pos (sub_pos.mpr hhi_lt)⟩
  · have : ε ≤ (tStar - t_lo) / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [htStar_oo.1]
  · have : ε ≤ (t_hi - tStar) / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith [htStar_oo.2]
  · intro x hx
    have h1 : ε ≤ (tStar - (kStar : ℝ) * (2 * Real.pi) - D.θ j₂) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : ε ≤ (D.θ i₂ + 2 * Real.pi - (tStar - (kStar : ℝ) * (2 * Real.pi))) / 2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx y hy
    have hε_le : ε ≤ ε₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    exact hsign x ⟨by linarith [hx.1], hx.2⟩ y ⟨hy.1, by linarith [hy.2]⟩

/-- A point `(tStar, yStar)` with `0 < tStar < 4π` avoiding `OnEdgeSet S` has a closed box avoiding `S`. -/
private lemma PolarGTDrawing.edge_box_avoid_set {n : ℕ} (D : PolarGTDrawing n)
    (S : Finset (Sym2 (Fin n))) {tStar yStar ε : ℝ}
    (ht1 : 0 < tStar) (ht2 : tStar < 4 * Real.pi) (hε : 0 < ε)
    (hnot : ¬ D.OnEdgeSet S (tStar, yStar)) :
    ∃ r_box : ℝ, 0 < r_box ∧ r_box < ε ∧
      ∀ p : ℝ × ℝ, |p.1 - tStar| ≤ r_box → |p.2 - yStar| ≤ r_box → ¬ D.OnEdgeSet S p := by
  classical
  have hclosed_edge : ∀ (p q : Fin n) (hpq : p < q),
      ¬ D.OnEdge p q hpq (tStar, yStar) →
      ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ × ℝ, |x.1 - tStar| ≤ r → |x.2 - yStar| ≤ r →
        ¬ D.OnEdge p q hpq x := by
    intro p q hpq hnot_pq
    have hk_range : ∀ (x : ℝ × ℝ) (k : ℤ), |x.1 - tStar| ≤ 1 →
        x.1 - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ q) (D.θ p + 2 * Real.pi) →
        k ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) := by
      intro x k hx hI
      have hlo : (-3 : ℝ) < (k : ℝ) := by
        by_contra hle; push Not at hle
        have h1 : (k : ℝ) * (2 * Real.pi) ≤ (-3 : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        linarith [(abs_le.mp hx).1, hI.2, D.θ_lt_two_pi p, Real.two_le_pi]
      have hhi : (k : ℝ) < 3 := by
        by_contra hge; push Not at hge
        have h1 : (3 : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
        linarith [(abs_le.mp hx).2, hI.1, D.θ_pos q, Real.two_le_pi]
      have h1 : (-3 : ℤ) < k := by exact_mod_cast hlo
      have h2 : k < (3 : ℤ) := by exact_mod_cast hhi
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hper_k : ∀ k : ℤ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        ∀ x : ℝ × ℝ, |x.1 - tStar| ≤ r → |x.2 - yStar| ≤ r →
          ¬ (x.1 - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ q) (D.θ p + 2 * Real.pi) ∧
             x.2 = D.edgeR p q hpq (x.1 - (k : ℝ) * (2 * Real.pi))) := by
      intro k
      let S_k : Set (ℝ × ℝ) := (fun s => (s + (k : ℝ) * (2 * Real.pi), D.edgeR p q hpq s)) ''
        Set.Icc (D.θ q) (D.θ p + 2 * Real.pi)
      have hcomp : IsCompact S_k :=
        isCompact_Icc.image_of_continuousOn
          (ContinuousOn.prodMk (continuousOn_id.add continuousOn_const) (D.edgeR_cont p q hpq))
      have hne : S_k.Nonempty := ⟨(D.θ q + (k : ℝ) * (2 * Real.pi), D.edgeR p q hpq (D.θ q)),
        D.θ q, ⟨le_rfl, by linarith [D.θ_pos p, D.θ_lt_two_pi q]⟩, rfl⟩
      have hnot_in : (tStar, yStar) ∉ S_k := by
        rintro ⟨s, hs, heq⟩
        have h1 : s = tStar - (k : ℝ) * (2 * Real.pi) := by linarith [(Prod.mk.inj heq).1]
        exact hnot_pq ⟨k, h1 ▸ hs, (Prod.mk.inj heq).2.symm.trans (by rw [h1])⟩
      obtain ⟨q₀, hq₀, hmin⟩ := hcomp.exists_isMinOn hne
        (continuous_id.dist continuous_const).continuousOn
      have hd_pos : 0 < dist q₀ (tStar, yStar) := dist_pos.mpr (fun h => hnot_in (h ▸ hq₀))
      let r := min 1 (dist q₀ (tStar, yStar) / 2)
      refine ⟨r, lt_min zero_lt_one (half_pos hd_pos), min_le_left _ _, fun x hx1 hx2 ⟨hI, heq⟩ => ?_⟩
      have hx_in : x ∈ S_k := ⟨x.1 - (k : ℝ) * (2 * Real.pi), hI, Prod.ext (by ring) heq.symm⟩
      have hle : dist q₀ (tStar, yStar) ≤ dist x (tStar, yStar) := hmin hx_in
      have hdx : dist x (tStar, yStar) ≤ r := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hx1 hx2
      linarith [min_le_right (1 : ℝ) (dist q₀ (tStar, yStar) / 2)]
    choose rf hrf using hper_k
    obtain ⟨r, hr, hrle⟩ := exists_pos_le_all ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) rf
      (fun k _ => (hrf k).1)
    refine ⟨min 1 r, lt_min zero_lt_one hr, fun x hx1 hx2 ⟨k, hI, heq⟩ => ?_⟩
    have hk_m := hk_range x k (le_trans hx1 (min_le_left _ _)) hI
    have hle' : min 1 r ≤ rf k := le_trans (min_le_right _ _) (hrle k hk_m)
    exact (hrf k).2.2 x (le_trans hx1 hle') (le_trans hx2 hle') ⟨hI, heq⟩
  have hper_e : ∀ ij : Fin n × Fin n, ∃ r : ℝ, 0 < r ∧
      ∀ (h : ij.1 < ij.2), s(ij.1, ij.2) ∈ S →
        ∀ x : ℝ × ℝ, |x.1 - tStar| ≤ r → |x.2 - yStar| ≤ r → ¬ D.OnEdge ij.1 ij.2 h x := by
    intro ⟨p, q⟩
    by_cases hm : ∃ h : p < q, s(p, q) ∈ S
    · rcases hm with ⟨hpq, hmem⟩
      obtain ⟨r, hr, hav⟩ := hclosed_edge p q hpq (fun hon => hnot ⟨p, q, hpq, hmem, hon⟩)
      exact ⟨r, hr, fun _ _ x h1 h2 => hav x h1 h2⟩
    · exact ⟨1, zero_lt_one, fun h hmem => absurd ⟨h, hmem⟩ hm⟩
  choose rf hrf using hper_e
  obtain ⟨r, hr, hrle⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n × Fin n)) rf
    (fun ij _ => (hrf ij).1)
  refine ⟨min (ε / 2) r, lt_min (half_pos hε) hr, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε),
    fun x hx1 hx2 ⟨p, q, hpq, hmem, hon⟩ => ?_⟩
  exact (hrf (p, q)).2 hpq hmem x (le_trans hx1 (le_trans (min_le_right _ _) (hrle (p, q) (Finset.mem_univ _))))
    (le_trans hx2 (le_trans (min_le_right _ _) (hrle (p, q) (Finset.mem_univ _)))) hon

/-- Local box parity flip across a transverse crossing of `e₁` with `e₂ = s(a, c)` inside
    triangle `T = {s(v, a), s(v, c), s(a, c)}`. -/
private lemma PolarGTDrawing.aboveParity_flip_crossing_box {n : ℕ} (D : PolarGTDrawing n)
    {v a c i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (he₂ : s(i₂, j₂) = s(a, c))
    (hT_euler : ∀ u : Fin n, Even (edgeDegree ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n))) u))
    {tStar r_box η : ℝ} {kStar : ℤ} (hr_box : 0 < r_box) (hη_pos : 0 < η) (hη_rbox : η < r_box / 2)
    (hdom2 : ∀ x ∈ Set.Icc (tStar - η) (tStar + η),
      x - (kStar : ℝ) * (2 * Real.pi) ∈ Set.Ioo (D.θ j₂) (D.θ i₂ + 2 * Real.pi))
    (hbox_avoid : ∀ p : ℝ × ℝ, |p.1 - tStar| ≤ r_box → |p.2 - D.edgeR i₁ j₁ h₁ tStar| ≤ r_box →
      ¬ D.OnEdgeSet ({s(v, a), s(v, c)} : Finset (Sym2 (Fin n))) p)
    (hwa_oo : wrapAngle (tStar - η) ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hwa_ne : ∀ u : Fin n, wrapAngle (tStar - η) ≠ D.θ u)
    (hsign_η : (D.edgeR i₁ j₁ h₁ (tStar - η) - D.edgeR i₂ j₂ h₂ (tStar - η - (kStar : ℝ) * (2 * Real.pi))) *
      (D.edgeR i₁ j₁ h₁ (tStar + η) - D.edgeR i₂ j₂ h₂ (tStar + η - (kStar : ℝ) * (2 * Real.pi))) < 0)
    (hnear1_L : |D.edgeR i₁ j₁ h₁ (tStar - η) - D.edgeR i₁ j₁ h₁ tStar| < r_box / 4)
    (hnear1_R : |D.edgeR i₁ j₁ h₁ (tStar + η) - D.edgeR i₁ j₁ h₁ tStar| < r_box / 4)
    (hnear2_all : ∀ t ∈ Set.Icc (tStar - η) (tStar + η),
      |D.edgeR i₂ j₂ h₂ (t - (kStar : ℝ) * (2 * Real.pi)) - D.edgeR i₁ j₁ h₁ tStar| < r_box / 4) :
    D.edgeSetAboveParity ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n)))
      (tStar - η, D.edgeR i₁ j₁ h₁ (tStar - η)) ≠
    D.edgeSetAboveParity ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n)))
      (tStar + η, D.edgeR i₁ j₁ h₁ (tStar + η)) := by
  let T : Finset (Sym2 (Fin n)) := {s(v, a), s(v, c), s(a, c)}
  let e2s : ℝ → ℝ := fun t => D.edgeR i₂ j₂ h₂ (t - (kStar : ℝ) * (2 * Real.pi))
  have hoff_path : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      D.edgeSetAboveParity T (tStar - η, e2s (tStar - η) + σ * (r_box / 2)) =
      D.edgeSetAboveParity T (tStar + η, e2s (tStar + η) + σ * (r_box / 2)) := by
    intro σ hσ
    let γO : ℝ → ℝ × ℝ := fun s =>
      let t := (1 - s) * (tStar - η) + s * (tStar + η)
      (t, e2s t + σ * (r_box / 2))
    have hlin : ContinuousOn (fun s : ℝ => (1 - s) * (tStar - η) + s * (tStar + η)) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hcontO : ContinuousOn γO (Set.Icc 0 1) := by
      have hce2 : ContinuousOn e2s (Set.Icc (tStar - η) (tStar + η)) :=
        (D.edgeR_cont i₂ j₂ h₂).comp (continuous_id.sub continuous_const).continuousOn
          (fun x hx => let h' := hdom2 x hx; ⟨le_of_lt h'.1, le_of_lt h'.2⟩)
      refine ContinuousOn.prodMk hlin ((hce2.comp hlin (fun s hs =>
        ⟨by nlinarith [hs.1, hs.2, hη_pos], by nlinarith [hs.1, hs.2, hη_pos]⟩)).add continuousOn_const)
    have havO : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γO s) := by
      intro s hs ⟨p, q, hpq, hmem, hon⟩
      let t := (1 - s) * (tStar - η) + s * (tStar + η)
      have ht_in : t ∈ Set.Icc (tStar - η) (tStar + η) :=
        ⟨by nlinarith [hs.1, hs.2, hη_pos], by nlinarith [hs.1, hs.2, hη_pos]⟩
      have hnear := hnear2_all t ht_in
      have hbox1 : |t - tStar| ≤ r_box := abs_le.mpr ⟨by linarith only [ht_in.1, hη_rbox, hr_box], by linarith only [ht_in.2, hη_rbox, hr_box]⟩
      have hbox2 : |e2s t + σ * (r_box / 2) - D.edgeR i₁ j₁ h₁ tStar| ≤ r_box := by
        rcases hσ with rfl | rfl <;> exact abs_le.mpr ⟨by linarith only [(abs_lt.mp hnear).1, hr_box], by linarith only [(abs_lt.mp hnear).2, hr_box]⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact hbox_avoid (γO s) hbox1 hbox2 ⟨p, q, hpq, by simp [h], hon⟩
      · exact hbox_avoid (γO s) hbox1 hbox2 ⟨p, q, hpq, by simp [h], hon⟩
      · rw [← he₂] at h
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h_e2 := (D.onEdge_iff_wrap h₂ (γO s)).mp hon
          have h_e2_base := (D.onEdge_iff_wrap h₂ (t, e2s t)).mp
            ⟨kStar, let h' := hdom2 t ht_in; ⟨le_of_lt h'.1, le_of_lt h'.2⟩, rfl⟩
          have heq_y : e2s t + σ * (r_box / 2) = e2s t := h_e2.2.trans h_e2_base.2.symm
          rcases hσ with rfl | rfl <;> linarith only [heq_y, hr_box]
        · exact absurd (lt_trans hpq h₂) (lt_irrefl _)
    have hres := D.eulerian_aboveParity_path_const T hT_euler hcontO havO 1 ⟨zero_le_one, le_rfl⟩
    simpa [γO] using hres.symm
  have hvert_same : ∀ (t : ℝ), t ∈ Set.Icc (tStar - η) (tStar + η) →
      ∀ (ρ₁ ρ₂ : ℝ), |ρ₁ - D.edgeR i₁ j₁ h₁ tStar| ≤ r_box → |ρ₂ - D.edgeR i₁ j₁ h₁ tStar| ≤ r_box →
      ((ρ₁ < e2s t ∧ ρ₂ < e2s t) ∨ (e2s t < ρ₁ ∧ e2s t < ρ₂)) →
      D.edgeSetAboveParity T (t, ρ₁) = D.edgeSetAboveParity T (t, ρ₂) := by
    intro t ht ρ₁ ρ₂ h1 h2 hsame
    let γV : ℝ → ℝ × ℝ := fun s => (t, (1 - s) * ρ₁ + s * ρ₂)
    have hcontV : ContinuousOn γV (Set.Icc 0 1) :=
      ContinuousOn.prodMk continuousOn_const
        (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const))
    have havV : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γV s) := by
      intro s hs ⟨p, q, hpq, hmem, hon⟩
      have hb1 : |t - tStar| ≤ r_box := abs_le.mpr ⟨by linarith only [ht.1, hη_rbox, hr_box], by linarith only [ht.2, hη_rbox, hr_box]⟩
      have hb2 : |(1 - s) * ρ₁ + s * ρ₂ - D.edgeR i₁ j₁ h₁ tStar| ≤ r_box :=
        convex_combo_abs_le hs.1 hs.2 h1 h2
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact hbox_avoid (γV s) hb1 hb2 ⟨p, q, hpq, by simp [h], hon⟩
      · exact hbox_avoid (γV s) hb1 hb2 ⟨p, q, hpq, by simp [h], hon⟩
      · rw [← he₂] at h
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h_e2 := (D.onEdge_iff_wrap h₂ (γV s)).mp hon
          have h_e2_base := (D.onEdge_iff_wrap h₂ (t, e2s t)).mp
            ⟨kStar, let h' := hdom2 t ht; ⟨le_of_lt h'.1, le_of_lt h'.2⟩, rfl⟩
          have heq_y : (1 - s) * ρ₁ + s * ρ₂ = e2s t := h_e2.2.trans h_e2_base.2.symm
          rcases hsame with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · have h_lt1 : (1 - s) * (ρ₁ - e2s t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) (by linarith only [a1])
            by_cases hs0 : s = 0
            · subst hs0; linarith only [heq_y, a1]
            · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              have h_s2 : s * (ρ₂ - e2s t) < 0 := mul_neg_of_pos_of_neg hs_pos (by linarith only [a2])
              linarith only [heq_y, h_lt1, h_s2]
          · have h_gt1 : 0 ≤ (1 - s) * (ρ₁ - e2s t) := mul_nonneg (sub_nonneg.mpr hs.2) (by linarith only [a1])
            by_cases hs0 : s = 0
            · subst hs0; linarith only [heq_y, a1]
            · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              have h_s2 : 0 < s * (ρ₂ - e2s t) := mul_pos hs_pos (by linarith only [a2])
              linarith only [heq_y, h_gt1, h_s2]
        · exact absurd (lt_trans hpq h₂) (lt_irrefl _)
    have hres := D.eulerian_aboveParity_path_const T hT_euler hcontV havV 1 ⟨zero_le_one, le_rfl⟩
    simpa [γV] using hres.symm
  have hflip_at_L :
      D.edgeSetAboveParity T (tStar - η, e2s (tStar - η) - r_box / 2) ≠
      D.edgeSetAboveParity T (tStar - η, e2s (tStar - η) + r_box / 2) := by
    have hwa_idem : wrapAngle (wrapAngle (tStar - η)) = wrapAngle (tStar - η) :=
      wrapAngle_eq_self (wrapAngle_mem_Ico (tStar - η))
    have hper_eq : ∀ ρ : ℝ, D.edgeSetAboveParity T (tStar - η, ρ) =
        D.edgeSetAboveParity T (wrapAngle (tStar - η), ρ) := fun ρ => by
      unfold PolarGTDrawing.edgeSetAboveParity PolarGTDrawing.edgeSetAboveCount
      rw [hwa_idem]
    rw [hper_eq, hper_eq]
    have h_e2_wrap := (D.onEdge_iff_wrap h₂ (tStar - η, e2s (tStar - η))).mp
      ⟨kStar, let h' := hdom2 (tStar - η) ⟨le_rfl, by linarith only [hη_pos]⟩; ⟨le_of_lt h'.1, le_of_lt h'.2⟩, rfl⟩
    have hact2 : D.edgeActiveHO i₂ j₂ (wrapAngle (tStar - η)) :=
      h_e2_wrap.1.imp (fun h => lt_of_le_of_ne h (hwa_ne i₂)) id
    apply D.aboveParity_flip_vertical T h₂ (by rw [he₂]; simp [T]) hwa_oo hact2
      (by rw [← h_e2_wrap.2]; linarith only [hr_box]) (by rw [← h_e2_wrap.2]; linarith only [hr_box])
    intro p q hpq hmem hne_pair hact
    have hvac_mem : s(p, q) ∈ ({s(v, a), s(v, c)} : Finset (Sym2 (Fin n))) := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [← he₂] at h
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_pair rfl
        · exact absurd (lt_trans hpq h₂) (lt_irrefl _)
    by_contra hnot_out
    push Not at hnot_out
    have hnearL := hnear2_all (tStar - η) ⟨le_rfl, by linarith only [hη_pos]⟩
    have hbox2 : |D.radAt p q hpq (wrapAngle (tStar - η)) - D.edgeR i₁ j₁ h₁ tStar| ≤ r_box :=
      abs_le.mpr ⟨by linarith only [hnot_out.1, (abs_lt.mp hnearL).1, hr_box],
        by linarith only [hnot_out.2, (abs_lt.mp hnearL).2, hr_box]⟩
    have hon : D.OnEdge p q hpq (tStar - η, D.radAt p q hpq (wrapAngle (tStar - η))) :=
      (D.onEdge_iff_wrap hpq _).mpr ⟨hact.imp le_of_lt id, rfl⟩
    exact hbox_avoid (tStar - η, D.radAt p q hpq (wrapAngle (tStar - η)))
      (by rw [show tStar - η - tStar = -η by ring, abs_neg, abs_of_pos hη_pos]; linarith only [hη_rbox, hr_box]) hbox2
      ⟨p, q, hpq, hvac_mem, hon⟩
  have hnearL := hnear2_all (tStar - η) ⟨le_rfl, by linarith only [hη_pos]⟩
  have hnearR := hnear2_all (tStar + η) ⟨by linarith only [hη_pos], le_rfl⟩
  have hcases : (D.edgeR i₁ j₁ h₁ (tStar - η) < e2s (tStar - η) ∧ e2s (tStar + η) < D.edgeR i₁ j₁ h₁ (tStar + η)) ∨
      (e2s (tStar - η) < D.edgeR i₁ j₁ h₁ (tStar - η) ∧ D.edgeR i₁ j₁ h₁ (tStar + η) < e2s (tStar + η)) := by
    by_cases hL : D.edgeR i₁ j₁ h₁ (tStar - η) < e2s (tStar - η)
    · left; refine ⟨hL, ?_⟩; by_contra hR; push Not at hR
      have : 0 ≤ (D.edgeR i₁ j₁ h₁ (tStar - η) - e2s (tStar - η)) * (D.edgeR i₁ j₁ h₁ (tStar + η) - e2s (tStar + η)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [hL]) (by linarith only [hR])
      linarith only [this, hsign_η]
    · right; push Not at hL
      have hL' : e2s (tStar - η) < D.edgeR i₁ j₁ h₁ (tStar - η) := by
        rcases eq_or_lt_of_le hL with heq | hlt
        · exfalso; have h0 : (D.edgeR i₁ j₁ h₁ (tStar - η) - e2s (tStar - η)) *
            (D.edgeR i₁ j₁ h₁ (tStar + η) - e2s (tStar + η)) = 0 := by rw [heq]; ring
          linarith only [h0, hsign_η]
        · exact hlt
      refine ⟨hL', ?_⟩; by_contra hR; push Not at hR
      have : 0 ≤ (D.edgeR i₁ j₁ h₁ (tStar - η) - e2s (tStar - η)) * (D.edgeR i₁ j₁ h₁ (tStar + η) - e2s (tStar + η)) :=
        mul_nonneg (by linarith only [hL']) (by linarith only [hR])
      linarith only [this, hsign_η]
  have h1L_box : |D.edgeR i₁ j₁ h₁ (tStar - η) - D.edgeR i₁ j₁ h₁ tStar| ≤ r_box := by linarith only [hnear1_L, hr_box]
  have h1R_box : |D.edgeR i₁ j₁ h₁ (tStar + η) - D.edgeR i₁ j₁ h₁ tStar| ≤ r_box := by linarith only [hnear1_R, hr_box]
  rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · have h1 := hvert_same (tStar - η) ⟨le_rfl, by linarith only [hη_pos]⟩ (D.edgeR i₁ j₁ h₁ (tStar - η))
      (e2s (tStar - η) - r_box / 2) h1L_box
      (abs_le.mpr ⟨by linarith only [(abs_lt.mp hnearL).1, hr_box], by linarith only [(abs_lt.mp hnearL).2, hr_box]⟩)
      (Or.inl ⟨hL, by linarith only [hr_box]⟩)
    have h2 := hoff_path 1 (Or.inl rfl)
    have h3 := hvert_same (tStar + η) ⟨by linarith only [hη_pos], le_rfl⟩ (e2s (tStar + η) + r_box / 2)
      (D.edgeR i₁ j₁ h₁ (tStar + η))
      (abs_le.mpr ⟨by linarith only [(abs_lt.mp hnearR).1, hr_box], by linarith only [(abs_lt.mp hnearR).2, hr_box]⟩)
      h1R_box (Or.inr ⟨by linarith only [hr_box], hR⟩)
    have h2' : D.edgeSetAboveParity T (tStar - η, e2s (tStar - η) + r_box / 2) =
        D.edgeSetAboveParity T (tStar + η, e2s (tStar + η) + r_box / 2) := by
      simpa using h2
    rw [h1, ← h3, ← h2']
    exact hflip_at_L
  · have h1 := hvert_same (tStar - η) ⟨le_rfl, by linarith only [hη_pos]⟩ (D.edgeR i₁ j₁ h₁ (tStar - η))
      (e2s (tStar - η) + r_box / 2) h1L_box
      (abs_le.mpr ⟨by linarith only [(abs_lt.mp hnearL).1, hr_box], by linarith only [(abs_lt.mp hnearL).2, hr_box]⟩)
      (Or.inr ⟨hL, by linarith only [hr_box]⟩)
    have h2 := hoff_path (-1) (Or.inr rfl)
    have h3 := hvert_same (tStar + η) ⟨by linarith only [hη_pos], le_rfl⟩ (e2s (tStar + η) - r_box / 2)
      (D.edgeR i₁ j₁ h₁ (tStar + η))
      (abs_le.mpr ⟨by linarith only [(abs_lt.mp hnearR).1, hr_box], by linarith only [(abs_lt.mp hnearR).2, hr_box]⟩)
      h1R_box (Or.inl ⟨by linarith only [hr_box], hR⟩)
    have h2' : D.edgeSetAboveParity T (tStar - η, e2s (tStar - η) - r_box / 2) =
        D.edgeSetAboveParity T (tStar + η, e2s (tStar + η) - r_box / 2) := by
      simpa [sub_eq_add_neg] using h2
    rw [h1, ← h3, ← h2']
    exact hflip_at_L.symm

/-- Crossing edge `e = (i₁, j₁)` transversely across `s(i₂, j₂)` inside a triangle
    `T = {s(i₂, j₂), e_a, e_c}` (where `e` is disjoint from `e_a, e_c` on `[t_lo, t_hi]`) flips
    `edgeSetAboveParity D T` between `t_lo` and `t_hi`. -/
lemma PolarGTDrawing.aboveParity_flip_along_crossing_edge {n : ℕ} (D : PolarGTDrawing n)
    {v a b c : Fin n} (hva : v ≠ a) (_hvb : v ≠ b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {i₁ j₁ : Fin n} (h₁ : i₁ < j₁) (he₁ : s(i₁, j₁) = s(v, b))
    {t_lo t_hi : ℝ} (hlo_lt_hi : t_lo < t_hi)
    (hsub_dom : Set.Icc t_lo t_hi ⊆ Set.Ioo (D.θ j₁) (D.θ i₁ + 2 * Real.pi))
    (hcr : D.crossSystem.crosses s(v, b) s(a, c))
    (hcross_in : ∃ tStar ∈ Set.Ioo t_lo t_hi,
      D.OnEdgeSet ({s(a, c)} : Finset (Sym2 (Fin n))) (tStar, D.edgeR i₁ j₁ h₁ tStar)) :
    D.edgeSetAboveParity ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n)))
      (t_lo, D.edgeR i₁ j₁ h₁ t_lo) ≠
    D.edgeSetAboveParity ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n)))
      (t_hi, D.edgeR i₁ j₁ h₁ t_hi) := by
  classical
  let T : Finset (Sym2 (Fin n)) := {s(v, a), s(v, c), s(a, c)}
  -- Order {a, c} as i₂ < j₂
  have hord2 : ∃ i₂ j₂ : Fin n, i₂ < j₂ ∧ s(i₂, j₂) = s(a, c) := by
    rcases lt_or_gt_of_ne hac with h | h
    · exact ⟨a, c, h, rfl⟩
    · exact ⟨c, a, h, Sym2.eq_swap⟩
  rcases hord2 with ⟨i₂, j₂, h₂, he₂⟩
  have hdisj_idx : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
    have hdisj := D.crossSystem.disjoint (he₁.symm ▸ he₂.symm ▸ hcr)
    exact ⟨fun h => hdisj i₁ ⟨by simp, by simp [h]⟩, fun h => hdisj i₁ ⟨by simp, by simp [h]⟩,
      fun h => hdisj j₁ ⟨by simp, by simp [h]⟩, fun h => hdisj j₁ ⟨by simp, by simp [h]⟩⟩
  rcases hcross_in with ⟨tStar, htStar_oo, hon_ac⟩
  have htStar_dom : tStar ∈ Set.Ioo (D.θ j₁) (D.θ i₁ + 2 * Real.pi) :=
    hsub_dom ⟨le_of_lt htStar_oo.1, le_of_lt htStar_oo.2⟩
  -- Unpack OnEdgeSet {s(a, c)} at (tStar, edgeR i₁ j₁ h₁ tStar)
  have hon_e2 : D.OnEdge i₂ j₂ h₂ (tStar, D.edgeR i₁ j₁ h₁ tStar) := by
    rcases hon_ac with ⟨p, q, hpq, hmem, hon⟩
    rw [Finset.mem_singleton, ← he₂] at hmem
    rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hon
    · exact absurd (lt_trans hpq h₂) (lt_irrefl _)
  -- On (D.θ j₁, D.θ i₁ + 2π), edge i₁ j₁ NEVER meets s(v, a) or s(v, c) (by adj_disjoint!)
  have havoid_va_vc : ∀ t ∈ Set.Icc t_lo t_hi,
      ¬ D.OnEdgeSet ({s(v, a), s(v, c)} : Finset (Sym2 (Fin n))) (t, D.edgeR i₁ j₁ h₁ t) := by
    intro t ht hon
    have ht_dom := hsub_dom ht
    rcases hon with ⟨p, q, hpq, hmem, hon_pq⟩
    have hwrap_t := D.onEdge_iff_wrap hpq (t, D.edgeR i₁ j₁ h₁ t) |>.mp hon_pq
    have hwrap_e1 := D.onEdge_iff_wrap h₁ (t, D.edgeR i₁ j₁ h₁ t) |>.mp
      ⟨0, by simpa using ⟨le_of_lt ht_dom.1, le_of_lt ht_dom.2⟩, by simp⟩
    have hne_pair : i₁ ≠ p ∨ j₁ ≠ q := by
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
      rw [he₁, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · rcases Sym2.eq_iff.mp h with ⟨_, hB⟩ | ⟨hA, _⟩
        · exact hab.symm hB
        · exact hva hA
      · rcases Sym2.eq_iff.mp h with ⟨_, hB⟩ | ⟨hA, _⟩
        · exact hbc hB
        · exact hvc hA
    have hadj_pair : i₁ = p ∨ i₁ = q ∨ j₁ = p ∨ j₁ = q := by
      have hv1 : v ∈ s(i₁, j₁) := by rw [he₁]; simp
      have hv2 : v ∈ s(p, q) := by
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rw [h] <;> simp
      rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with rfl | rfl <;> simp
    have hnot_end : ¬ ((wrapAngle t = D.θ i₁ ∨ wrapAngle t = D.θ j₁) ∧
        (wrapAngle t = D.θ p ∨ wrapAngle t = D.θ q)) := by
      rintro ⟨h_e1, _⟩
      have h1 : t = wrapAngle t + (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by simp [wrapAngle]
      rcases h_e1 with h_i | h_j
      · have hti_lt : t < D.θ i₁ + 2 * Real.pi := ht_dom.2
        have htj_gt : D.θ j₁ < t := ht_dom.1
        have h2p : 0 < 2 * Real.pi := by positivity
        have hk : (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = t - D.θ i₁ := by linarith
        have hk_lo : (0 : ℝ) < (⌊t / (2 * Real.pi)⌋ : ℝ) := by
          have : 0 < t - D.θ i₁ := by linarith [D.θ_strictMono h₁]
          nlinarith
        have hk_hi : (⌊t / (2 * Real.pi)⌋ : ℝ) < 1 := by
          have : t - D.θ i₁ < 2 * Real.pi := by linarith
          nlinarith
        have hk1 : (0 : ℤ) < ⌊t / (2 * Real.pi)⌋ := by exact_mod_cast hk_lo
        have hk2 : ⌊t / (2 * Real.pi)⌋ < (1 : ℤ) := by exact_mod_cast hk_hi
        omega
      · have hti_lt : t < D.θ i₁ + 2 * Real.pi := ht_dom.2
        have htj_gt : D.θ j₁ < t := ht_dom.1
        have h2p : 0 < 2 * Real.pi := by positivity
        have hk : (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = t - D.θ j₁ := by linarith
        have hk_lo : (0 : ℝ) < (⌊t / (2 * Real.pi)⌋ : ℝ) := by
          have : 0 < t - D.θ j₁ := by linarith
          nlinarith
        have hk_hi : (⌊t / (2 * Real.pi)⌋ : ℝ) < 1 := by
          have : t - D.θ j₁ < 2 * Real.pi := by linarith [D.θ_strictMono h₁]
          nlinarith
        have hk1 : (0 : ℤ) < ⌊t / (2 * Real.pi)⌋ := by exact_mod_cast hk_lo
        have hk2 : ⌊t / (2 * Real.pi)⌋ < (1 : ℤ) := by exact_mod_cast hk_hi
        omega
    exact D.adj_disjoint i₁ j₁ h₁ p q hpq hne_pair hadj_pair (wrapAngle t)
      (wrapAngle_mem_Ico t) hwrap_e1.1 hwrap_t.1 hnot_end (hwrap_e1.2.symm.trans hwrap_t.2)
  -- Also tStar is the UNIQUE point on [t_lo, t_hi] where e₁ meets e₂ (by disjoint_at_most_one!)
  have huniq_tStar : ∀ t ∈ Set.Icc t_lo t_hi,
      D.OnEdgeSet ({s(a, c)} : Finset (Sym2 (Fin n))) (t, D.edgeR i₁ j₁ h₁ t) → t = tStar := by
    intro t ht hon
    have ht_dom := hsub_dom ht
    have h_e2 : D.OnEdge i₂ j₂ h₂ (t, D.edgeR i₁ j₁ h₁ t) := by
      rcases hon with ⟨p, q, hpq, hmem, hon'⟩
      rw [Finset.mem_singleton, ← he₂] at hmem
      rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hon'
      · exact absurd (lt_trans hpq h₂) (lt_irrefl _)
    have hwt1 := (D.onEdge_iff_wrap h₁ (t, D.edgeR i₁ j₁ h₁ t)).mp
      ⟨0, by simpa using ⟨le_of_lt ht_dom.1, le_of_lt ht_dom.2⟩, by simp⟩
    have hwt2 := (D.onEdge_iff_wrap h₂ (t, D.edgeR i₁ j₁ h₁ t)).mp h_e2
    have hws1 := (D.onEdge_iff_wrap h₁ (tStar, D.edgeR i₁ j₁ h₁ tStar)).mp
      ⟨0, by simpa using ⟨le_of_lt htStar_dom.1, le_of_lt htStar_dom.2⟩, by simp⟩
    have hws2 := (D.onEdge_iff_wrap h₂ (tStar, D.edgeR i₁ j₁ h₁ tStar)).mp hon_e2
    have hsub := D.disjoint_at_most_one i₁ j₁ h₁ i₂ j₂ h₂
      hdisj_idx.1 hdisj_idx.2.1 hdisj_idx.2.2.1 hdisj_idx.2.2.2
    have hweq : wrapAngle t = wrapAngle tStar := hsub
      ⟨wrapAngle_mem_Ico t, hwt1.1, hwt2.1, hwt1.2.symm.trans hwt2.2⟩
      ⟨wrapAngle_mem_Ico tStar, hws1.1, hws2.1, hws1.2.symm.trans hws2.2⟩
    -- Since both t, tStar ∈ (D.θ j₁, D.θ i₁ + 2π) (an interval of length < 2π!), wrapAngle t = wrapAngle tStar => t = tStar!
    have hdiff : t - tStar = ((⌊t / (2 * Real.pi)⌋ - ⌊tStar / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; simp only [wrapAngle] at hweq; linarith
    have hlen : |t - tStar| < 2 * Real.pi := abs_lt.mpr
      ⟨by linarith [ht_dom.1, htStar_dom.2, D.θ_strictMono h₁],
       by linarith [ht_dom.2, htStar_dom.1, D.θ_strictMono h₁]⟩
    have h2p : 0 < 2 * Real.pi := by positivity
    have hk_eq : (⌊t / (2 * Real.pi)⌋ - ⌊tStar / (2 * Real.pi)⌋ : ℤ) = 0 := by
      have hlo : (-1 : ℝ) < ((⌊t / (2 * Real.pi)⌋ - ⌊tStar / (2 * Real.pi)⌋ : ℤ) : ℝ) := by
        have := (abs_lt.mp hlen).1; nlinarith
      have hhi : ((⌊t / (2 * Real.pi)⌋ - ⌊tStar / (2 * Real.pi)⌋ : ℤ) : ℝ) < 1 := by
        have := (abs_lt.mp hlen).2; nlinarith
      have h1 : (-1 : ℤ) < ⌊t / (2 * Real.pi)⌋ - ⌊tStar / (2 * Real.pi)⌋ := by exact_mod_cast hlo
      have h2 : ⌊t / (2 * Real.pi)⌋ - ⌊tStar / (2 * Real.pi)⌋ < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hk_eq] at hdiff; simp at hdiff; linarith
  -- Extract the exact integer shift kStar for OnEdge i₂ j₂ h₂ at tStar, and get proper_crossing sign change!
  rcases hon_e2 with ⟨kStar, hkStar_in, hkStar_eq⟩
  dsimp only at hkStar_in hkStar_eq
  have h2p : 0 < 2 * Real.pi := by positivity
  obtain ⟨ε, hε, hlo_lt, hhi_gt, hdom2, hsign⟩ :=
    D.crossing_edge_sign_change h₁ h₂ hdisj_idx htStar_oo htStar_dom hkStar_in hkStar_eq
  have hT_euler : ∀ u : Fin n, Even (edgeDegree T u) := triangle_eulerian_unordered hva hvc hac
  have hnot_vac : ¬ D.OnEdgeSet ({s(v, a), s(v, c)} : Finset (Sym2 (Fin n))) (tStar, D.edgeR i₁ j₁ h₁ tStar) :=
    havoid_va_vc tStar ⟨le_of_lt htStar_oo.1, le_of_lt htStar_oo.2⟩
  obtain ⟨r_box, hr_box, hr_lt_ε, hbox_avoid⟩ :=
    D.edge_box_avoid_set ({s(v, a), s(v, c)} : Finset (Sym2 (Fin n)))
      (lt_trans (D.θ_pos j₁) htStar_dom.1) (by linarith [htStar_dom.2, D.θ_lt_two_pi i₁]) hε hnot_vac
  -- Choose η ∈ (0, r_box) such that:
  -- (a) on [tStar - η, tStar + η], both e₁(t) and e₂(t - kStar·2π) stay within r_box / 2 of e₁(tStar),
  -- (b) wrapAngle (tStar - η) ∈ (0, 2π) and ≠ D.θ u for all u : Fin n!
  have hcont1 : ContinuousWithinAt (D.edgeR i₁ j₁ h₁) (Set.Icc (tStar - r_box) (tStar + r_box)) tStar :=
    ((D.edgeR_cont i₁ j₁ h₁).mono (fun x hx => ⟨le_of_lt (hsub_dom ⟨by linarith [hx.1], by linarith [hx.2]⟩).1,
      le_of_lt (hsub_dom ⟨by linarith [hx.1], by linarith [hx.2]⟩).2⟩)) tStar ⟨by linarith, by linarith⟩
  have hcont2 : ContinuousWithinAt (fun x => D.edgeR i₂ j₂ h₂ (x - (kStar : ℝ) * (2 * Real.pi)))
      (Set.Icc (tStar - r_box) (tStar + r_box)) tStar := by
    have hc : ContinuousOn (fun x => D.edgeR i₂ j₂ h₂ (x - (kStar : ℝ) * (2 * Real.pi)))
        (Set.Icc (tStar - r_box) (tStar + r_box)) :=
      (D.edgeR_cont i₂ j₂ h₂).comp (continuous_id.sub continuous_const).continuousOn
        (fun x hx => let h' := hdom2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩; ⟨le_of_lt h'.1, le_of_lt h'.2⟩)
    exact hc tStar ⟨by linarith, by linarith⟩
  rw [Metric.continuousWithinAt_iff] at hcont1 hcont2
  obtain ⟨δ₁, hδ₁, hn1⟩ := hcont1 (r_box / 4) (by linarith)
  obtain ⟨δ₂, hδ₂, hn2⟩ := hcont2 (r_box / 4) (by linarith)
  -- Pick a non-vertex, non-zero-wrap angle t_a = tStar - η with 0 < η < min (r_box / 2) (min δ₁ δ₂)!
  let bound_η := min (r_box / 2) (min δ₁ δ₂)
  have hbound_η : 0 < bound_η := lt_min (half_pos hr_box) (lt_min hδ₁ hδ₂)
  -- Any sufficiently small η > 0 avoids the finite set of bad angles {0} ∪ {θ u} mod 2π!
  have hex_η : ∃ η : ℝ, 0 < η ∧ η < bound_η ∧
      wrapAngle (tStar - η) ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧
      (∀ u : Fin n, wrapAngle (tStar - η) ≠ D.θ u) := by
    let badPts : Finset ℝ := insert (0 : ℝ) (Finset.univ.image D.θ)
    -- Only consider positive distances from wrapAngle tStar going LEFT (mod 2π):
    let gap : ℝ → ℝ := fun b =>
      if b < wrapAngle tStar then wrapAngle tStar - b else wrapAngle tStar + 2 * Real.pi - b
    have hgap_pos : ∀ b ∈ badPts, 0 < gap b := by
      intro b hb
      simp only [gap]; split_ifs with hlt
      · linarith
      · have hle : b < 2 * Real.pi := by
          simp only [badPts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hb
          rcases hb with rfl | ⟨u, rfl⟩
          · exact h2p
          · exact D.θ_lt_two_pi u
        linarith [(wrapAngle_mem_Ico tStar).1]
    obtain ⟨g0, hg0, hg0_le⟩ := exists_pos_le_all badPts gap hgap_pos
    let η := min (bound_η / 2) (min (g0 / 2) Real.pi)
    have hη_pos : 0 < η := lt_min (half_pos hbound_η) (lt_min (half_pos hg0) Real.pi_pos)
    have hη_lt : η < bound_η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hbound_η)
    have hη_g0 : η < g0 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hg0)
    have hη_2p : η < 2 * Real.pi := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith [Real.pi_pos])
    have hnot_bad : ∀ b ∈ badPts, wrapAngle (tStar - η) ≠ b := by
      intro b hb heq
      have hgb : g0 ≤ gap b := hg0_le b hb
      have hwb : wrapAngle (tStar - η) = if η ≤ wrapAngle tStar then wrapAngle tStar - η else wrapAngle tStar - η + 2 * Real.pi := by
        have h1 : tStar - η = (wrapAngle tStar - η) + (⌊tStar / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by simp [wrapAngle]; ring
        rw [h1, wrapAngle_add_int_mul]
        split_ifs with hle
        · exact wrapAngle_eq_self ⟨by linarith, by linarith [(wrapAngle_mem_Ico tStar).2]⟩
        · push Not at hle
          have h2 : wrapAngle tStar - η = (wrapAngle tStar - η + 2 * Real.pi) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          calc wrapAngle (wrapAngle tStar - η)
              = wrapAngle ((wrapAngle tStar - η + 2 * Real.pi) + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) := congrArg wrapAngle h2
            _ = wrapAngle (wrapAngle tStar - η + 2 * Real.pi) := wrapAngle_add_int_mul _ _
            _ = wrapAngle tStar - η + 2 * Real.pi :=
                wrapAngle_eq_self ⟨by linarith [(wrapAngle_mem_Ico tStar).1], by linarith⟩
      rw [hwb] at heq
      simp only [gap] at hgb
      split_ifs at heq hgb <;> linarith
    refine ⟨η, hη_pos, hη_lt,
      ⟨lt_of_le_of_ne (wrapAngle_mem_Ico _).1 (Ne.symm (hnot_bad 0 (Finset.mem_insert_self _ _))),
       (wrapAngle_mem_Ico _).2⟩,
      fun u => hnot_bad (D.θ u) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D.θ (Finset.mem_univ u)))⟩
  rcases hex_η with ⟨η, hη_pos, hη_lt, hwa_oo, hwa_ne⟩
  have hη_rbox : η < r_box / 2 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_d1 : η < δ₁ := lt_of_lt_of_le hη_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_d2 : η < δ₂ := lt_of_lt_of_le hη_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Step A: parity(t_lo) = parity(tStar - η) and parity(t_hi) = parity(tStar + η)!
  have hconst_left : D.edgeSetAboveParity T (tStar - η, D.edgeR i₁ j₁ h₁ (tStar - η)) =
      D.edgeSetAboveParity T (t_lo, D.edgeR i₁ j₁ h₁ t_lo) := by
    let γL : ℝ → ℝ × ℝ := fun s =>
      let t := (1 - s) * t_lo + s * (tStar - η)
      (t, D.edgeR i₁ j₁ h₁ t)
    have hcontL : ContinuousOn γL (Set.Icc 0 1) := by
      have hlin : ContinuousOn (fun s : ℝ => (1 - s) * t_lo + s * (tStar - η)) (Set.Icc 0 1) :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
      refine ContinuousOn.prodMk hlin ((D.edgeR_cont i₁ j₁ h₁).comp hlin ?_)
      intro s hs
      have ht_lo_le : t_lo ≤ (1 - s) * t_lo + s * (tStar - η) := by nlinarith [hs.1, hs.2, hlo_lt, hη_rbox, hr_lt_ε]
      have ht_hi_le : (1 - s) * t_lo + s * (tStar - η) ≤ t_hi := by nlinarith [hs.1, hs.2, hlo_lt, hhi_gt, hη_rbox, hr_lt_ε]
      have hd := hsub_dom ⟨ht_lo_le, ht_hi_le⟩
      exact ⟨le_of_lt hd.1, le_of_lt hd.2⟩
    have havL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γL s) := by
      intro s hs ⟨p, q, hpq, hmem, hon⟩
      let t := (1 - s) * t_lo + s * (tStar - η)
      have ht_in : t ∈ Set.Icc t_lo t_hi :=
        ⟨by nlinarith [hs.1, hs.2, hlo_lt, hη_rbox, hr_lt_ε],
         by nlinarith [hs.1, hs.2, hlo_lt, hhi_gt, hη_rbox, hr_lt_ε]⟩
      have ht_lt : t < tStar := by nlinarith [hs.1, hs.2, hlo_lt, hη_pos, hη_rbox, hr_lt_ε]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact havoid_va_vc t ht_in ⟨p, q, hpq, by simp [h], hon⟩
      · exact havoid_va_vc t ht_in ⟨p, q, hpq, by simp [h], hon⟩
      · exact ne_of_lt ht_lt (huniq_tStar t ht_in ⟨p, q, hpq, by simp [h], hon⟩)
    have hres := D.eulerian_aboveParity_path_const T hT_euler hcontL havL 1 ⟨zero_le_one, le_rfl⟩
    simpa [γL] using hres
  have hconst_right : D.edgeSetAboveParity T (t_hi, D.edgeR i₁ j₁ h₁ t_hi) =
      D.edgeSetAboveParity T (tStar + η, D.edgeR i₁ j₁ h₁ (tStar + η)) := by
    let γR : ℝ → ℝ × ℝ := fun s =>
      let t := (1 - s) * (tStar + η) + s * t_hi
      (t, D.edgeR i₁ j₁ h₁ t)
    have hcontR : ContinuousOn γR (Set.Icc 0 1) := by
      have hlin : ContinuousOn (fun s : ℝ => (1 - s) * (tStar + η) + s * t_hi) (Set.Icc 0 1) :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
      refine ContinuousOn.prodMk hlin ((D.edgeR_cont i₁ j₁ h₁).comp hlin ?_)
      intro s hs
      have ht_lo_le : t_lo ≤ (1 - s) * (tStar + η) + s * t_hi := by nlinarith [hs.1, hs.2, hlo_lt, hhi_gt, hη_rbox, hr_lt_ε]
      have ht_hi_le : (1 - s) * (tStar + η) + s * t_hi ≤ t_hi := by nlinarith [hs.1, hs.2, hhi_gt, hη_rbox, hr_lt_ε]
      have hd := hsub_dom ⟨ht_lo_le, ht_hi_le⟩
      exact ⟨le_of_lt hd.1, le_of_lt hd.2⟩
    have havR : ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γR s) := by
      intro s hs ⟨p, q, hpq, hmem, hon⟩
      let t := (1 - s) * (tStar + η) + s * t_hi
      have ht_in : t ∈ Set.Icc t_lo t_hi :=
        ⟨by nlinarith [hs.1, hs.2, hlo_lt, hhi_gt, hη_rbox, hr_lt_ε],
         by nlinarith [hs.1, hs.2, hhi_gt, hη_rbox, hr_lt_ε]⟩
      have ht_gt : tStar < t := by nlinarith [hs.1, hs.2, hhi_gt, hη_pos, hη_rbox, hr_lt_ε]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact havoid_va_vc t ht_in ⟨p, q, hpq, by simp [h], hon⟩
      · exact havoid_va_vc t ht_in ⟨p, q, hpq, by simp [h], hon⟩
      · exact ne_of_gt ht_gt (huniq_tStar t ht_in ⟨p, q, hpq, by simp [h], hon⟩)
    have hres := D.eulerian_aboveParity_path_const T hT_euler hcontR havR 1 ⟨zero_le_one, le_rfl⟩
    simpa [γR] using hres
  rw [← hconst_left, hconst_right]
  -- Step B: Apply local crossing-box parity flip!
  have hsign_η := hsign (tStar - η) ⟨by linarith, by linarith⟩ (tStar + η) ⟨by linarith, by linarith⟩
  have hnear1_L : |D.edgeR i₁ j₁ h₁ (tStar - η) - D.edgeR i₁ j₁ h₁ tStar| < r_box / 4 := by
    have := hn1 (x := tStar - η) ⟨by linarith [hη_pos, hη_rbox, hr_box], by linarith [hη_pos, hη_rbox, hr_box]⟩
      (by rw [Real.dist_eq, show tStar - η - tStar = -η by ring, abs_neg, abs_of_pos hη_pos]; exact hη_d1)
    simpa [Real.dist_eq] using this
  have hnear1_R : |D.edgeR i₁ j₁ h₁ (tStar + η) - D.edgeR i₁ j₁ h₁ tStar| < r_box / 4 := by
    have := hn1 (x := tStar + η) ⟨by linarith [hη_pos, hη_rbox, hr_box], by linarith [hη_pos, hη_rbox, hr_box]⟩
      (by rw [Real.dist_eq, show tStar + η - tStar = η by ring, abs_of_pos hη_pos]; exact hη_d1)
    simpa [Real.dist_eq] using this
  have hnear2_all : ∀ t ∈ Set.Icc (tStar - η) (tStar + η),
      |D.edgeR i₂ j₂ h₂ (t - (kStar : ℝ) * (2 * Real.pi)) - D.edgeR i₁ j₁ h₁ tStar| < r_box / 4 := by
    intro t ht
    have hd : dist t tStar < δ₂ := by
      rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hn2 (x := t) ⟨by linarith [ht.1, hη_rbox, hr_box], by linarith [ht.2, hη_rbox, hr_box]⟩ hd
    rw [Real.dist_eq, ← hkStar_eq] at this
    exact this
  exact D.aboveParity_flip_crossing_box h₁ h₂ he₂ hT_euler hr_box hη_pos hη_rbox
    (fun x hx => hdom2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    hbox_avoid hwa_oo hwa_ne hsign_η hnear1_L hnear1_R hnear2_all

/-! ## 3. Five-Vertex CCW Rotation Consistency and `polar_cut_is_valid_neighbor_cut` -/

private def bitOfC (m : Fin 1024) (k : ℕ) : Bool := (m.1 / (2 ^ k)) % 2 == 1

private def triBit5 (m : Fin 1024) (a b c : Fin 5) : Bool :=
  match (a.1, b.1, c.1) with
  | (0, 1, 2) => bitOfC m 0
  | (0, 1, 3) => bitOfC m 1
  | (0, 1, 4) => bitOfC m 2
  | (0, 2, 3) => bitOfC m 3
  | (0, 2, 4) => bitOfC m 4
  | (0, 3, 4) => bitOfC m 5
  | (1, 2, 3) => bitOfC m 6
  | (1, 2, 4) => bitOfC m 7
  | (1, 3, 4) => bitOfC m 8
  | (2, 3, 4) => bitOfC m 9
  | _ => false

private def maskQuadValidC (m : Fin 1024) : Bool :=
  let b := bitOfC m
  quadValid (b 0) (b 1) (b 3) (b 6) &&
  quadValid (b 0) (b 2) (b 4) (b 7) &&
  quadValid (b 1) (b 2) (b 5) (b 8) &&
  quadValid (b 3) (b 4) (b 5) (b 9) &&
  quadValid (b 6) (b 7) (b 8) (b 9)

private def maskNotForbiddenC (m : Fin 1024) : Bool :=
  let b := bitOfC m
  !(b 0 == false && b 1 == true && b 8 == true && b 9 == false) &&
  !(b 0 == true && b 1 == false && b 8 == false && b 9 == true)

private def maskCrossPairC (m : Fin 1024) (a b c d : Fin 5) : Sym2 (Sym2 (Fin 5)) :=
  let b0 := bitOfC m
  let (s1, s4) :=
    match (a.1, b.1, c.1, d.1) with
    | (0, 1, 2, 3) => (b0 0, b0 6)
    | (0, 1, 2, 4) => (b0 0, b0 7)
    | (0, 1, 3, 4) => (b0 1, b0 8)
    | (0, 2, 3, 4) => (b0 3, b0 9)
    | _ => (b0 6, b0 9)
  if s1 == s4 then s(s(a, d), s(b, c)) else s(s(a, b), s(c, d))

private def maskPairs5C (m : Fin 1024) : List (Sym2 (Sym2 (Fin 5))) :=
  [ maskCrossPairC m 0 1 2 3, maskCrossPairC m 0 1 2 4, maskCrossPairC m 0 1 3 4,
    maskCrossPairC m 0 2 3 4, maskCrossPairC m 1 2 3 4 ]

private def ccwBeforeC (m : Fin 1024) (v x y : Fin 5) : Bool :=
  if x < v && y < v then
    if x < y then triBit5 m x y v else !triBit5 m y x v
  else if v < x && v < y then
    if x < y then !triBit5 m v x y else triBit5 m v y x
  else
    x < v && v < y

private def insertSortedBy (lt : Fin 5 → Fin 5 → Bool) (x : Fin 5) : List (Fin 5) → List (Fin 5)
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertSortedBy lt x ys

private def sortBy5 (lt : Fin 5 → Fin 5 → Bool) : List (Fin 5) → List (Fin 5)
  | [] => []
  | x :: xs => insertSortedBy lt x (sortBy5 lt xs)

private def ccwRotMask (m : Fin 1024) (v : Fin 5) : List (Fin 5) :=
  sortBy5 (ccwBeforeC m v) ((List.finRange 5).erase v)

private def perms4C {α : Type*} : List α → List (List α)
  | [a, b, c, d] =>
    [ [a, b, c, d], [a, b, d, c], [a, c, b, d], [a, c, d, b], [a, d, b, c], [a, d, c, b],
      [b, a, c, d], [b, a, d, c], [b, c, a, d], [b, c, d, a], [b, d, a, c], [b, d, c, a],
      [c, a, b, d], [c, a, d, b], [c, b, a, d], [c, b, d, a], [c, d, a, b], [c, d, b, a],
      [d, a, b, c], [d, a, c, b], [d, b, a, c], [d, b, c, a], [d, c, a, b], [d, c, b, a] ]
  | _ => []

private def perms5C {α : Type*} : List α → List (List α)
  | [a, b, c, d, e] =>
    (perms4C [b, c, d, e]).map (a :: ·) ++
    (perms4C [a, c, d, e]).map (b :: ·) ++
    (perms4C [a, b, d, e]).map (c :: ·) ++
    (perms4C [a, b, c, e]).map (d :: ·) ++
    (perms4C [a, b, c, d]).map (e :: ·)
  | _ => []

private def twistedPairs5C : List (Fin 5) → List (Sym2 (Sym2 (Fin 5)))
  | [v0, v1, v2, v3, v4] =>
    [ s(s(v0, v3), s(v1, v2)), s(s(v0, v4), s(v1, v2)), s(s(v0, v4), s(v1, v3)),
      s(s(v0, v4), s(v2, v3)), s(s(v1, v4), s(v2, v3)) ]
  | _ => []

private def isShift3C (sub rim : List (Fin 5)) : Bool :=
  sub == rim || sub == rim.drop 1 ++ rim.take 1 || sub == rim.drop 2 ++ rim.take 2

private def quadForOmitC (u : Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  match u with
  | ⟨0, _⟩ => (1, 2, 3, 4) | ⟨1, _⟩ => (0, 2, 3, 4) | ⟨2, _⟩ => (0, 1, 3, 4)
  | ⟨3, _⟩ => (0, 1, 2, 4) | ⟨4, _⟩ => (0, 1, 2, 3)

private def idxFin5 (p : List (Fin 5)) (x : Fin 5) : Fin 5 :=
  ⟨p.idxOf x % 5, Nat.mod_lt _ (by decide)⟩

private def mappedRotConsistent (m : Fin 1024) (p : List (Fin 5)) (rev : Bool) : Bool :=
  let rot (i : Fin 5) : List (Fin 5) :=
    match p[i.1]? with
    | some vi => (ccwRotMask m vi).map (idxFin5 p)
    | none => []
  (List.finRange 5).all fun u =>
    (List.finRange 5).all fun v =>
      if u = v then true
      else
        let (a, b, c, d) := quadForOmitC u
        isShift3C ((rot v).filter (fun x => x != u))
          (cyclicAfter (t5RimOrder a b c d rev) v)

/-- Every valid non-forbidden 5-vertex orientation mask admits a `T_5` permutation `p` under which
    the CCW rotation system `ccwRotMask` is a consistent `T_5` rotation system (either all-`false`
    or all-`true`) and strictly preserves the pairwise order `ccwBeforeC`. -/
private def maskCCWConsistent (m : Fin 1024) : Bool :=
  (perms5C [0, 1, 2, 3, 4]).any fun p =>
    (twistedPairs5C p).all (fun pr => pr ∈ maskPairs5C m) &&
    (mappedRotConsistent m p false || mappedRotConsistent m p true)

private def ccwRotRespectsOrder (m : Fin 1024) : Bool :=
  (List.finRange 5).all fun v =>
    let l := ccwRotMask m v
    l.length == 4 && l.Nodup && l.all (fun x => x != v) &&
    (List.finRange 4).all fun i =>
      (List.finRange 4).all fun j =>
        if i < j then
          match l[i.1]?, l[j.1]? with
          | some x, some y => ccwBeforeC m v x y
          | _, _ => false
        else true

private lemma all_valid_masks_ccw_consistent_grid :
    ∀ a b : Fin 32,
      let m : Fin 1024 := ⟨a.1 * 32 + b.1, by omega⟩
      maskQuadValidC m = true → maskNotForbiddenC m = true →
      maskCCWConsistent m = true ∧ ccwRotRespectsOrder m = true := by
  decide

private lemma all_valid_masks_ccw_consistent :
    ∀ m : Fin 1024, maskQuadValidC m = true → maskNotForbiddenC m = true →
      maskCCWConsistent m = true ∧ ccwRotRespectsOrder m = true := by
  intro m hq hn
  have h := all_valid_masks_ccw_consistent_grid ⟨m.1 / 32, by omega⟩ ⟨m.1 % 32, by omega⟩
  have hm : (⟨(m.1 / 32) * 32 + m.1 % 32, by omega⟩ : Fin 1024) = m :=
    Fin.ext (by dsimp only; omega)
  rw [hm] at h
  exact h hq hn

private def bools10MaskC (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Fin 1024 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
   (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
   (if b9 then 512 else 0), by
     cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
     cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> cases b9 <;> decide⟩

private lemma bitOfC_bools10 :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
      let m := bools10MaskC b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
      bitOfC m 0 = b0 ∧ bitOfC m 1 = b1 ∧ bitOfC m 2 = b2 ∧ bitOfC m 3 = b3 ∧ bitOfC m 4 = b4 ∧
      bitOfC m 5 = b5 ∧ bitOfC m 6 = b6 ∧ bitOfC m 7 = b7 ∧ bitOfC m 8 = b8 ∧ bitOfC m 9 = b9 := by
  decide

private lemma perms4C_props (a b c d : Fin 5) (hnd : [a, b, c, d].Nodup) :
    ∀ p ∈ perms4C [a, b, c, d], p.length = 4 ∧ p.Nodup ∧ (∀ x, x ∈ p ↔ x ∈ [a, b, c, d]) := by
  intro p hp
  simp only [perms4C, List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, _⟩
  have hba : b ≠ a := Ne.symm hab; have hca : c ≠ a := Ne.symm hac; have hda : d ≠ a := Ne.symm had
  have hcb : c ≠ b := Ne.symm hbc; have hdb : d ≠ b := Ne.symm hbd; have hdc : d ≠ c := Ne.symm hcd
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨rfl, by simp [List.nodup_cons, hab, hac, had, hbc, hbd, hcd, hba, hca, hda, hcb, hdb, hdc],
    fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; try tauto⟩

private lemma perms5C_props :
    ∀ p ∈ perms5C ([0, 1, 2, 3, 4] : List (Fin 5)),
      p.length = 5 ∧ p.Nodup ∧ (∀ x : Fin 5, x ∈ p) := by
  have hstep : ∀ (a b c d e : Fin 5), [a, b, c, d, e].Nodup → (∀ x : Fin 5, x ∈ [a, b, c, d, e]) →
      ∀ p ∈ (perms4C [b, c, d, e]).map (a :: ·),
        p.length = 5 ∧ p.Nodup ∧ (∀ x : Fin 5, x ∈ p) := by
    intro a b c d e hnd hall p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hnd4 : [b, c, d, e].Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ [b, c, d, e] := (List.nodup_cons.mp hnd).1
    obtain ⟨hqlen, hqnd, hqmem⟩ := perms4C_props b c d e hnd4 q hq
    refine ⟨by simp [hqlen], List.nodup_cons.mpr ⟨fun ha => hna ((hqmem a).mp ha), hqnd⟩, fun x => ?_⟩
    rcases List.mem_cons.mp (hall x) with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a ((hqmem x).mpr hx)
  intro p hp
  simp only [perms5C, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h) | h
  · exact hstep 0 1 2 3 4 (by decide) (by decide) p h
  · exact hstep 1 0 2 3 4 (by decide) (by decide) p h
  · exact hstep 2 0 1 3 4 (by decide) (by decide) p h
  · exact hstep 3 0 1 2 4 (by decide) (by decide) p h
  · exact hstep 4 0 1 2 3 (by decide) (by decide) p h

/-- Uniqueness of the crossing matching on any 4-element subset embedded via `w : Fin 5 → Fin n`. -/
private lemma PolarGTDrawing.four_subset_crossing_unique {n : ℕ} (D : PolarGTDrawing n)
    {w : Fin 5 → Fin n} (hw_mono : StrictMono w)
    {u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ : Fin 5}
    (hs : ({u₁, u₂, v₁, v₂} : Finset (Fin 5)) = {p₁, p₂, q₁, q₂})
    (hc1 : D.crossSystem.crosses s(w u₁, w u₂) s(w v₁, w v₂))
    (hc2 : D.crossSystem.crosses s(w p₁, w p₂) s(w q₁, w q₂)) :
    s(s(u₁, u₂), s(v₁, v₂)) = s(s(p₁, p₂), s(q₁, q₂)) := by
  have hd1 := D.crossSystem.disjoint hc1; have hn1 := D.crossSystem.nondeg hc1
  have hcard_u : ({u₁, u₂, v₁, v₂} : Finset (Fin 5)).card = 4 := by
    have : u₁ ≠ u₂ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧ v₁ ≠ v₂ :=
      ⟨fun h => hn1.1 (Sym2.mk_isDiag_iff.mpr (congr_arg w h)),
       fun h => hd1 (w u₁) ⟨by simp, by simp [h]⟩, fun h => hd1 (w u₁) ⟨by simp, by simp [h]⟩,
       fun h => hd1 (w u₂) ⟨by simp, by simp [h]⟩, fun h => hd1 (w u₂) ⟨by simp, by simp [h]⟩,
       fun h => hn1.2 (Sym2.mk_isDiag_iff.mpr (congr_arg w h))⟩
    simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  let g4 : Fin 4 ↪o Fin 5 := ({u₁, u₂, v₁, v₂} : Finset (Fin 5)).orderEmbOfFin hcard_u
  have h4 := D.four_vertex_class (hw_mono (g4.strictMono (by decide : (0 : Fin 4) < 1)))
    (hw_mono (g4.strictMono (by decide : (1 : Fin 4) < 2)))
    (hw_mono (g4.strictMono (by decide : (2 : Fin 4) < 3)))
  have hmatch_g : ∀ {r1 r2 s1 s2 : Fin 5},
      ({r1, r2, s1, s2} : Finset (Fin 5)) = {u₁, u₂, v₁, v₂} →
      D.crossSystem.crosses s(w r1, w r2) s(w s1, w s2) →
      s(s(r1, r2), s(s1, s2)) =
        if D.triOrient (w (g4 0)) (w (g4 1)) (w (g4 2)) (hw_mono (g4.strictMono (by decide))) (hw_mono (g4.strictMono (by decide))) =
           D.triOrient (w (g4 1)) (w (g4 2)) (w (g4 3)) (hw_mono (g4.strictMono (by decide))) (hw_mono (g4.strictMono (by decide)))
        then s(s(g4 0, g4 3), s(g4 1, g4 2)) else s(s(g4 0, g4 1), s(g4 2, g4 3)) := by
    intro r1 r2 s1 s2 hsr hcr_r
    have hdr := D.crossSystem.disjoint hcr_r; have hnr := D.crossSystem.nondeg hcr_r
    have hdistinct : r1 ≠ r2 ∧ r1 ≠ s1 ∧ r1 ≠ s2 ∧ r2 ≠ s1 ∧ r2 ≠ s2 ∧ s1 ≠ s2 :=
      ⟨fun h => hnr.1 (Sym2.mk_isDiag_iff.mpr (congr_arg w h)),
       fun h => hdr (w r1) ⟨by simp, by simp [h]⟩, fun h => hdr (w r1) ⟨by simp, by simp [h]⟩,
       fun h => hdr (w r2) ⟨by simp, by simp [h]⟩, fun h => hdr (w r2) ⟨by simp, by simp [h]⟩,
       fun h => hnr.2 (Sym2.mk_isDiag_iff.mpr (congr_arg w h))⟩
    have hmem_g : ∀ z : Fin 5, z ∈ ({r1, r2, s1, s2} : Finset (Fin 5)) →
        z = g4 0 ∨ z = g4 1 ∨ z = g4 2 ∨ z = g4 3 := by
      intro z hz; rw [hsr] at hz
      have him : Finset.univ.image g4 = {u₁, u₂, v₁, v₂} := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq; rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem _ hcard_u i
        · rw [Finset.card_image_of_injective _ g4.injective, Finset.card_univ, Fintype.card_fin, hcard_u]
      rw [← him] at hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; fin_cases i <;> simp
    have h3m : ∀ (i0 i1 i2 i3 x1 x2 y1 y2 : Fin 5),
        (x1 = i0 ∨ x1 = i1 ∨ x1 = i2 ∨ x1 = i3) → (x2 = i0 ∨ x2 = i1 ∨ x2 = i2 ∨ x2 = i3) →
        (y1 = i0 ∨ y1 = i1 ∨ y1 = i2 ∨ y1 = i3) → (y2 = i0 ∨ y2 = i1 ∨ y2 = i2 ∨ y2 = i3) →
        x1 ≠ x2 → x1 ≠ y1 → x1 ≠ y2 → x2 ≠ y1 → x2 ≠ y2 → y1 ≠ y2 →
        s(s(x1, x2), s(y1, y2)) = s(s(i0, i3), s(i1, i2)) ∨
        s(s(x1, x2), s(y1, y2)) = s(s(i0, i1), s(i2, i3)) ∨
        s(s(x1, x2), s(y1, y2)) = s(s(i0, i2), s(i1, i3)) := by
      intro i0 i1 i2 i3 x1 x2 y1 y2 hx1 hx2 hy1 hy2 h1 h2 h3 h4' h5 h6
      have htwo : ∀ {p q r t : Fin 5}, p ≠ q → (p = r ∨ p = t) → (q = r ∨ q = t) → s(p, q) = s(r, t) := by
        intro p q r t hpq hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl hpq
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hpq
      have hi0 : x1 = i0 ∨ x2 = i0 ∨ y1 = i0 ∨ y2 = i0 := by
        by_contra hn; push Not at hn
        have hsub : ({x1, x2, y1, y2} : Finset (Fin 5)) ⊆ {i1, i2, i3} := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl | rfl | rfl
          · exact hx1.resolve_left hn.1
          · exact hx2.resolve_left hn.2.1
          · exact hy1.resolve_left hn.2.2.1
          · exact hy2.resolve_left hn.2.2.2
        have hc4 : ({x1, x2, y1, y2} : Finset (Fin 5)).card = 4 := by simp [h1, h2, h3, h4', h5, h6]
        have hc3 : ({i1, i2, i3} : Finset (Fin 5)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
        have := Finset.card_le_card hsub; omega
      have hfirst : ∀ {z1 z2 z3 : Fin 5},
          (z1 = i1 ∨ z1 = i2 ∨ z1 = i3) → (z2 = i1 ∨ z2 = i2 ∨ z2 = i3) → (z3 = i1 ∨ z3 = i2 ∨ z3 = i3) →
          z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
          s(s(i0, z1), s(z2, z3)) = s(s(i0, i3), s(i1, i2)) ∨
          s(s(i0, z1), s(z2, z3)) = s(s(i0, i1), s(i2, i3)) ∨
          s(s(i0, z1), s(z2, z3)) = s(s(i0, i2), s(i1, i3)) := by
        intro z1 z2 z3 hz1 hz2 hz3 h12 h13 h23
        rcases hz1 with rfl | rfl | rfl
        · right; left; rw [htwo h23 (hz2.resolve_left h12.symm) (hz3.resolve_left h13.symm)]
        · right; right
          have hz2' : z2 = i1 ∨ z2 = i3 := by rcases hz2 with h | h | h; exact Or.inl h; exact absurd h h12.symm; exact Or.inr h
          have hz3' : z3 = i1 ∨ z3 = i3 := by rcases hz3 with h | h | h; exact Or.inl h; exact absurd h h13.symm; exact Or.inr h
          rw [htwo h23 hz2' hz3']
        · left
          have hz2' : z2 = i1 ∨ z2 = i2 := by rcases hz2 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h h12.symm
          have hz3' : z3 = i1 ∨ z3 = i2 := by rcases hz3 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h h13.symm
          rw [htwo h23 hz2' hz3']
      rcases hi0 with rfl | rfl | rfl | rfl
      · exact hfirst (hx2.resolve_left h1.symm) (hy1.resolve_left h2.symm) (hy2.resolve_left h3.symm) h4' h5 h6
      · rw [Sym2.eq_swap (a := x1)]; exact hfirst (hx1.resolve_left h1) (hy1.resolve_left h4'.symm) (hy2.resolve_left h5.symm) h2 h3 h6
      · rw [Sym2.eq_swap (a := s(x1, x2))]; exact hfirst (hy2.resolve_left h6.symm) (hx1.resolve_left h2) (hx2.resolve_left h4') h3.symm h5.symm h1
      · rw [Sym2.eq_swap (a := s(x1, x2)), Sym2.eq_swap (a := y1)]; exact hfirst (hy1.resolve_left h6) (hx1.resolve_left h3) (hx2.resolve_left h5) h2.symm h4'.symm h1
    have hm := h3m (g4 0) (g4 1) (g4 2) (g4 3) r1 r2 s1 s2 (hmem_g r1 (by simp)) (hmem_g r2 (by simp))
      (hmem_g s1 (by simp)) (hmem_g s2 (by simp)) hdistinct.1 hdistinct.2.1 hdistinct.2.2.1
      hdistinct.2.2.2.1 hdistinct.2.2.2.2.1 hdistinct.2.2.2.2.2
    have hnot_eq : ∀ {a1 a2 b1 b2 : Fin 5}, ¬ D.crossSystem.crosses s(w a1, w a2) s(w b1, w b2) →
        s(s(r1, r2), s(s1, s2)) ≠ s(s(a1, a2), s(b1, b2)) := by
      intro a1 a2 b1 b2 hnc heq
      rcases Sym2.eq_iff.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hA' : s(w r1, w r2) = s(w a1, w a2) := by simpa using congr_arg (Sym2.map w) hA
        have hB' : s(w s1, w s2) = s(w b1, w b2) := by simpa using congr_arg (Sym2.map w) hB
        rw [hA', hB'] at hcr_r; exact hnc hcr_r
      · have hA' : s(w r1, w r2) = s(w b1, w b2) := by simpa using congr_arg (Sym2.map w) hA
        have hB' : s(w s1, w s2) = s(w a1, w a2) := by simpa using congr_arg (Sym2.map w) hB
        rw [hA', hB'] at hcr_r; exact hnc (D.crossSystem.symm hcr_r)
    have hm' : s(s(r1, r2), s(s1, s2)) = s(s(g4 0, g4 3), s(g4 1, g4 2)) ∨
        s(s(r1, r2), s(s1, s2)) = s(s(g4 0, g4 1), s(g4 2, g4 3)) :=
      hm.imp id (fun h => h.resolve_right (hnot_eq h4.2.2.2))
    split_ifs with heq_o
    · exact hm'.resolve_right (hnot_eq (mt h4.2.2.1.mp (not_not.mpr heq_o)))
    · exact hm'.resolve_left (hnot_eq (mt h4.2.1.mp heq_o))
  exact (hmatch_g rfl hc1).trans (hmatch_g hs.symm hc2).symm

/-- Two strictly increasing 4-tuples with the same underlying 4-element set are equal. -/
private lemma list4_eq_of_strict_pos {α : Type*} [DecidableEq α] (f : α → ℝ)
    {a b c d q0 q1 q2 q3 : α}
    (hsq : ({a, b, c, d} : Finset α) = {q0, q1, q2, q3})
    (hab : f a < f b) (hbc : f b < f c) (hcd : f c < f d)
    (h01 : f q0 < f q1) (h12 : f q1 < f q2) (h23 : f q2 < f q3) :
    [a, b, c, d] = [q0, q1, q2, q3] := by
  have hmem_l : ∀ z ∈ ({a, b, c, d} : Finset α), z = q0 ∨ z = q1 ∨ z = q2 ∨ z = q3 := by
    intro z hz; rw [hsq] at hz; simpa using hz
  have hmem_r : ∀ z ∈ ({q0, q1, q2, q3} : Finset α), z = a ∨ z = b ∨ z = c ∨ z = d := by
    intro z hz; rw [← hsq] at hz; simpa using hz
  have hmin_r : ∀ z, (z = q0 ∨ z = q1 ∨ z = q2 ∨ z = q3) → f q0 ≤ f z := by
    rintro z (rfl | rfl | rfl | rfl) <;> linarith
  have hmin_l : ∀ z, (z = a ∨ z = b ∨ z = c ∨ z = d) → f a ≤ f z := by
    rintro z (rfl | rfl | rfl | rfl) <;> linarith
  have ha_eq : a = q0 := by
    have h1 := hmin_l q0 (hmem_r q0 (by simp))
    rcases hmem_l a (by simp) with h | h | h | h
    · exact h
    · rw [h] at h1; linarith
    · rw [h] at h1; linarith
    · rw [h] at h1; linarith
  have hb_eq : b = q1 := by
    have hnb : b ≠ q0 := fun h => by rw [ha_eq, h] at hab; linarith
    have hnq1 : q1 ≠ a := fun h => by rw [h, ha_eq] at h01; linarith
    have h2 : f b ≤ f q1 := by
      rcases hmem_r q1 (by simp) with h | rfl | rfl | rfl
      · exact absurd h hnq1
      · exact le_rfl
      · linarith
      · linarith
    rcases hmem_l b (by simp) with h | h | h | h
    · exact absurd h hnb
    · exact h
    · rw [h] at h2; linarith
    · rw [h] at h2; linarith
  have hc_eq : c = q2 := by
    have hnc0 : c ≠ q0 := fun h => by rw [ha_eq] at hab; rw [h] at hbc; linarith
    have hnc1 : c ≠ q1 := fun h => by rw [hb_eq, h] at hbc; linarith
    have hnq2a : q2 ≠ a := fun h => by rw [← ha_eq] at h01; rw [h] at h12; linarith
    have hnq2b : q2 ≠ b := fun h => by rw [h, hb_eq] at h12; linarith
    have h2 : f c ≤ f q2 := by
      rcases hmem_r q2 (by simp) with h | h | rfl | rfl
      · exact absurd h hnq2a
      · exact absurd h hnq2b
      · exact le_rfl
      · linarith
    rcases hmem_l c (by simp) with h | h | h | h
    · exact absurd h hnc0
    · exact absurd h hnc1
    · exact h
    · rw [h] at h2; linarith
  have hd_eq : d = q3 := by
    have hnd0 : d ≠ q0 := fun h => by rw [ha_eq] at hab; rw [h] at hcd; linarith
    have hnd1 : d ≠ q1 := fun h => by rw [hb_eq] at hbc; rw [h] at hcd; linarith
    have hnd2 : d ≠ q2 := fun h => by rw [hc_eq, h] at hcd; linarith
    rcases hmem_l d (by simp) with h | h | h | h
    · exact absurd h hnd0
    · exact absurd h hnd1
    · exact absurd h hnd2
    · exact h
  rw [ha_eq, hb_eq, hc_eq, hd_eq]

/-- Extract the `T_5` crossing equivalence and consistent rotation system from any strictly
    increasing 5-vertex embedding `w : Fin 5 → Fin n` in `D`. -/
private lemma PolarGTDrawing.five_emb_t5_data {n : ℕ} (D : PolarGTDrawing n)
    {w : Fin 5 → Fin n} (hw_mono : StrictMono w) :
    ∃ (m : Fin 1024) (pEq : Fin 5 ≃ Fin 5),
      (∀ (x y z : Fin 5) (hxy : x < y) (hyz : y < z),
        triBit5 m x y z = D.triOrient (w x) (w y) (w z) (hw_mono hxy) (hw_mono hyz)) ∧
      (ccwRotRespectsOrder m = true) ∧
      (∀ x y z t : Fin 5,
        standardT5Crosses s(x, y) s(z, t) ↔
          D.crossSystem.crosses s(w (pEq x), w (pEq y)) s(w (pEq z), w (pEq t))) ∧
      (IsConsistentT5Rotation (fun _ => false) (fun i => (ccwRotMask m (pEq i)).map pEq.symm) ∨
       IsConsistentT5Rotation (fun _ => true) (fun i => (ccwRotMask m (pEq i)).map pEq.symm)) := by
  let b0 := D.triOrient (w 0) (w 1) (w 2) (hw_mono (by decide)) (hw_mono (by decide))
  let b1 := D.triOrient (w 0) (w 1) (w 3) (hw_mono (by decide)) (hw_mono (by decide))
  let b2 := D.triOrient (w 0) (w 1) (w 4) (hw_mono (by decide)) (hw_mono (by decide))
  let b3 := D.triOrient (w 0) (w 2) (w 3) (hw_mono (by decide)) (hw_mono (by decide))
  let b4 := D.triOrient (w 0) (w 2) (w 4) (hw_mono (by decide)) (hw_mono (by decide))
  let b5 := D.triOrient (w 0) (w 3) (w 4) (hw_mono (by decide)) (hw_mono (by decide))
  let b6 := D.triOrient (w 1) (w 2) (w 3) (hw_mono (by decide)) (hw_mono (by decide))
  let b7 := D.triOrient (w 1) (w 2) (w 4) (hw_mono (by decide)) (hw_mono (by decide))
  let b8 := D.triOrient (w 1) (w 3) (w 4) (hw_mono (by decide)) (hw_mono (by decide))
  let b9 := D.triOrient (w 2) (w 3) (w 4) (hw_mono (by decide)) (hw_mono (by decide))
  let m := bools10MaskC b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ :=
    bitOfC_bools10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  have htri_eq : ∀ (x y z : Fin 5) (hxy : x < y) (hyz : y < z),
      triBit5 m x y z = D.triOrient (w x) (w y) (w z) (hw_mono hxy) (hw_mono hyz) := by
    intro x y z hxy hyz
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first | (exfalso; revert hxy hyz; decide) |
        simp [triBit5, m, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  have hqv : maskQuadValidC m = true := by
    simp only [maskQuadValidC, m, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, Bool.and_eq_true]
    exact ⟨⟨⟨⟨(D.four_vertex_class (hw_mono (by decide)) (hw_mono (by decide)) (hw_mono (by decide))).1,
      (D.four_vertex_class (hw_mono (by decide)) (hw_mono (by decide)) (hw_mono (by decide))).1⟩,
      (D.four_vertex_class (hw_mono (by decide)) (hw_mono (by decide)) (hw_mono (by decide))).1⟩,
      (D.four_vertex_class (hw_mono (by decide)) (hw_mono (by decide)) (hw_mono (by decide))).1⟩,
      (D.four_vertex_class (hw_mono (by decide)) (hw_mono (by decide)) (hw_mono (by decide))).1⟩
  have hnf : maskNotForbiddenC m = true := by
    simp only [maskNotForbiddenC, m, hb0, hb1, hb8, hb9, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq]
    refine ⟨?_, ?_⟩
    · intro h
      simp only [beq_iff_eq] at h
      exact D.no_forbidden_five_false (hw_mono (by decide)) (hw_mono (by decide))
        (hw_mono (by decide)) (hw_mono (by decide)) h.1.1.1 h.1.1.2 h.1.2 h.2
    · intro h
      simp only [beq_iff_eq] at h
      exact D.no_forbidden_five_true (hw_mono (by decide)) (hw_mono (by decide))
        (hw_mono (by decide)) (hw_mono (by decide)) h.1.1.1 h.1.1.2 h.1.2 h.2
  obtain ⟨hcons_m, hord_m⟩ := all_valid_masks_ccw_consistent m hqv hnf
  simp only [maskCCWConsistent, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hcons_m
  rcases hcons_m with ⟨p, hp_mem, hp_tw, hp_rot⟩
  obtain ⟨hp_len, hp_nd, hp_all⟩ := perms5C_props p hp_mem
  rcases p with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;> simp at hp_len
  let pFn : Fin 5 → Fin 5 := fun i =>
    match i with | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => p3 | ⟨4, _⟩ => p4
  have hpFn_eq : ∀ i : Fin 5, [p0, p1, p2, p3, p4][i.1]'(by simp) = pFn i := fun i => by fin_cases i <;> rfl
  have hpFn_inj : Function.Injective pFn := by
    intro i j hij
    rw [← hpFn_eq i, ← hpFn_eq j] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp_nd).mp hij)
  let pEq : Fin 5 ≃ Fin 5 := Equiv.ofBijective pFn (Finite.injective_iff_bijective.mp hpFn_inj)
  have hidx_eq : ∀ x : Fin 5, idxFin5 [p0, p1, p2, p3, p4] x = pEq.symm x := by
    intro x
    have hx_in : x ∈ [p0, p1, p2, p3, p4] := hp_all x
    have hlt : [p0, p1, p2, p3, p4].idxOf x < 5 := by
      have := List.idxOf_lt_length_of_mem hx_in; simpa using this
    apply pEq.injective
    rw [pEq.apply_symm_apply]
    change pFn ⟨[p0, p1, p2, p3, p4].idxOf x % 5, _⟩ = x
    rw [← hpFn_eq]
    simp [Nat.mod_eq_of_lt hlt, List.getElem_idxOf]
  have hcross_iff : ∀ x y z t : Fin 5,
      standardT5Crosses s(x, y) s(z, t) ↔
        D.crossSystem.crosses s(w (pEq x), w (pEq y)) s(w (pEq z), w (pEq t)) := by
    have hmp_cr : ∀ e₁ e₂ : Sym2 (Fin 5), s(e₁, e₂) ∈ maskPairs5C m →
        D.crossSystem.crosses (e₁.map w) (e₂.map w) := by
      have hfq : ∀ {i j k l : Fin 5} (hij : i < j) (hjk : j < k) (hkl : k < l),
          ∀ e₁ e₂ : Sym2 (Fin 5),
          s(e₁, e₂) = (if D.triOrient (w i) (w j) (w k) (hw_mono hij) (hw_mono hjk) ==
              D.triOrient (w j) (w k) (w l) (hw_mono hjk) (hw_mono hkl)
            then s(s(i, l), s(j, k)) else s(s(i, j), s(k, l))) →
          D.crossSystem.crosses (e₁.map w) (e₂.map w) := by
        intro i j k l hij hjk hkl e₁ e₂ heq
        have h4 := D.four_vertex_class (hw_mono hij) (hw_mono hjk) (hw_mono hkl)
        split_ifs at heq with hbeq
        · have hcr := h4.2.1.mpr (beq_iff_eq.mp hbeq)
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcr
          · exact D.crossSystem.symm hcr
        · have hcr := h4.2.2.1.mpr (by simpa [beq_iff_eq] using hbeq)
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcr
          · exact D.crossSystem.symm hcr
      intro e₁ e₂ hmem
      simp only [maskPairs5C, maskCrossPairC, m, hb0, hb1, hb3, hb6, hb7, hb8, hb9,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h
      · exact hfq (by decide) (by decide) (by decide) e₁ e₂ h
      · exact hfq (by decide) (by decide) (by decide) e₁ e₂ h
      · exact hfq (by decide) (by decide) (by decide) e₁ e₂ h
      · exact hfq (by decide) (by decide) (by decide) e₁ e₂ h
      · exact hfq (by decide) (by decide) (by decide) e₁ e₂ h
    have hT5_fwd : ∀ x y z t : Fin 5, standardT5Crosses s(x, y) s(z, t) →
        D.crossSystem.crosses s(w (pEq x), w (pEq y)) s(w (pEq z), w (pEq t)) := by
      rintro x y z t ⟨a', b', c', d', hab', hbc', hcd', hcase⟩
      have h5 : (a' = 0 ∧ b' = 1 ∧ c' = 2 ∧ d' = 3) ∨ (a' = 0 ∧ b' = 1 ∧ c' = 2 ∧ d' = 4) ∨
          (a' = 0 ∧ b' = 1 ∧ c' = 3 ∧ d' = 4) ∨ (a' = 0 ∧ b' = 2 ∧ c' = 3 ∧ d' = 4) ∨
          (a' = 1 ∧ b' = 2 ∧ c' = 3 ∧ d' = 4) := by
        have h1 : a'.1 < b'.1 := hab'; have h2 : b'.1 < c'.1 := hbc'; have h3 : c'.1 < d'.1 := hcd'
        have ha' := a'.2; have hb' := b'.2; have hc' := c'.2; have hd' := d'.2
        have hc0 : (a'.1 = 0 ∧ b'.1 = 1 ∧ c'.1 = 2 ∧ d'.1 = 3) ∨
            (a'.1 = 0 ∧ b'.1 = 1 ∧ c'.1 = 2 ∧ d'.1 = 4) ∨
            (a'.1 = 0 ∧ b'.1 = 1 ∧ c'.1 = 3 ∧ d'.1 = 4) ∨
            (a'.1 = 0 ∧ b'.1 = 2 ∧ c'.1 = 3 ∧ d'.1 = 4) ∨
            (a'.1 = 1 ∧ b'.1 = 2 ∧ c'.1 = 3 ∧ d'.1 = 4) := by omega
        rcases hc0 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
            ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · exact Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩
        · exact Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩)))
      have hin : s(s(pEq a', pEq d'), s(pEq b', pEq c')) ∈ maskPairs5C m := by
        apply hp_tw
        rcases h5 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [twistedPairs5C, pEq, pFn]
      have hcr := hmp_cr _ _ hin
      have hmap : ∀ {u1 u2 v1 v2 : Fin 5}, s(u1, u2) = s(v1, v2) →
          s(w (pEq u1), w (pEq u2)) = s(w (pEq v1), w (pEq v2)) :=
        fun h => congr_arg (Sym2.map (w ∘ pEq)) h
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hmap h1, hmap h2]; exact hcr
      · rw [hmap h1, hmap h2]; exact D.crossSystem.symm hcr
    intro x y z t
    refine ⟨hT5_fwd x y z t, fun hcr => ?_⟩
    have hdisj := D.crossSystem.disjoint hcr
    have hnd := D.crossSystem.nondeg hcr
    have hxy : x ≠ y := fun h => hnd.1 (Sym2.mk_isDiag_iff.mpr (congr_arg (fun u => w (pEq u)) h))
    have hzt : z ≠ t := fun h => hnd.2 (Sym2.mk_isDiag_iff.mpr (congr_arg (fun u => w (pEq u)) h))
    have hxz : x ≠ z := fun h => hdisj (w (pEq x)) ⟨by simp, by simp [h]⟩
    have hxt : x ≠ t := fun h => hdisj (w (pEq x)) ⟨by simp, by simp [h]⟩
    have hyz : y ≠ z := fun h => hdisj (w (pEq y)) ⟨by simp, by simp [h]⟩
    have hyt : y ≠ t := fun h => hdisj (w (pEq y)) ⟨by simp, by simp [h]⟩
    have hcard4 : ({x, y, z, t} : Finset (Fin 5)).card = 4 := by simp [hxy, hxz, hxt, hyz, hyt, hzt]
    let e4 : Fin 4 ↪o Fin 5 := ({x, y, z, t} : Finset (Fin 5)).orderEmbOfFin hcard4
    let a' := e4 0; let b' := e4 1; let c' := e4 2; let d' := e4 3
    have hab' : a' < b' := e4.strictMono (by decide)
    have hbc' : b' < c' := e4.strictMono (by decide)
    have hcd' : c' < d' := e4.strictMono (by decide)
    have hcr_ad : D.crossSystem.crosses s(w (pEq a'), w (pEq d')) s(w (pEq b'), w (pEq c')) :=
      hT5_fwd a' d' b' c' ⟨a', b', c', d', hab', hbc', hcd', Or.inl ⟨rfl, rfl⟩⟩
    have hset_eq : ({x, y, z, t} : Finset (Fin 5)) = {a', b', c', d'} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem _ hcard4 _
      · simp [ne_of_lt hab', ne_of_lt (lt_trans hab' hbc'), ne_of_lt (lt_trans (lt_trans hab' hbc') hcd'),
          ne_of_lt hbc', ne_of_lt (lt_trans hbc' hcd'), ne_of_lt hcd', hcard4]
    have hset_p : ({pEq x, pEq y, pEq z, pEq t} : Finset (Fin 5)) = {pEq a', pEq d', pEq b', pEq c'} := by
      have h1 : ({pEq x, pEq y, pEq z, pEq t} : Finset (Fin 5)) = ({x, y, z, t} : Finset (Fin 5)).image pEq := by simp
      have h2 : ({pEq a', pEq d', pEq b', pEq c'} : Finset (Fin 5)) = ({a', b', c', d'} : Finset (Fin 5)).image pEq := by
        ext u; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> [exact ⟨a', Or.inl rfl, rfl⟩; exact ⟨d', Or.inr (Or.inr (Or.inr rfl)), rfl⟩;
            exact ⟨b', Or.inr (Or.inl rfl), rfl⟩; exact ⟨c', Or.inr (Or.inr (Or.inl rfl)), rfl⟩],
          by rintro ⟨q, (rfl | rfl | rfl | rfl), rfl⟩ <;> simp⟩
      rw [h1, h2, hset_eq]
    have hpair_eq := D.four_subset_crossing_unique hw_mono hset_p hcr hcr_ad
    have hmap_symm : s(s(x, y), s(z, t)) = s(s(a', d'), s(b', c')) := by
      have h := congr_arg (Sym2.map (Sym2.map pEq.symm)) hpair_eq
      simpa using h
    exact ⟨a', b', c', d', hab', hbc', hcd', Sym2.eq_iff.mp hmap_symm⟩
  let rot : Fin 5 → List (Fin 5) := fun i => (ccwRotMask m (pEq i)).map pEq.symm
  have hrot_cons : IsConsistentT5Rotation (fun _ => false) rot ∨ IsConsistentT5Rotation (fun _ => true) rot := by
    have hfrom_bool : ∀ rev : Bool, mappedRotConsistent m [p0, p1, p2, p3, p4] rev = true →
        IsConsistentT5Rotation (fun _ => rev) rot := by
      intro rev hrev
      constructor
      · intro i
        have hord_v := (List.all_eq_true.mp hord_m (pEq i) (List.mem_finRange _))
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hord_v
        rcases hord_v with ⟨⟨⟨hlen, hnd⟩, hne_v⟩, _⟩
        rw [List.perm_ext_iff_of_nodup (hnd.map pEq.symm.injective) ((List.nodup_finRange 5).erase i)]
        intro x
        rw [List.mem_map, List.Nodup.mem_erase_iff (List.nodup_finRange 5)]
        simp only [List.mem_finRange, and_true]
        constructor
        · rintro ⟨y, hy, rfl⟩
          intro heq
          exact hne_v y hy (by rw [← pEq.apply_symm_apply y, heq])
        · intro hne
          refine ⟨pEq x, ?_, pEq.symm_apply_apply x⟩
          have hsub : (ccwRotMask m (pEq i)).toFinset ⊆ Finset.univ.erase (pEq i) := by
            intro y hy; rw [List.mem_toFinset] at hy; exact Finset.mem_erase.mpr ⟨hne_v y hy, Finset.mem_univ _⟩
          have hcard : (ccwRotMask m (pEq i)).toFinset.card = (Finset.univ.erase (pEq i)).card := by
            rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
          have heq_fs := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          rw [← List.mem_toFinset, heq_fs]
          exact Finset.mem_erase.mpr ⟨fun h => hne (pEq.injective h), Finset.mem_univ _⟩
      · intro u j huj a' b' c' d' h1 h2 h3 hu1 hu2 hu3 hu4
        simp only [mappedRotConsistent, List.all_eq_true] at hrev
        have hstep := hrev u (List.mem_finRange u) j (List.mem_finRange j)
        simp only [huj, ↓reduceIte] at hstep
        have hpj : [p0, p1, p2, p3, p4][j.1]? = some (pEq j) := by
          rw [List.getElem?_eq_getElem (by simp)]; exact congr_arg some (hpFn_eq j)
        rw [hpj] at hstep
        dsimp only at hstep
        have hrot_eq : (ccwRotMask m (pEq j)).map (idxFin5 [p0, p1, p2, p3, p4]) = rot j := by
          apply List.map_congr_left; intro x _; exact hidx_eq x
        rw [hrot_eq] at hstep
        have hq : (a', b', c', d') = quadForOmitC u := by
          have ha' := a'.2; have hb' := b'.2; have hc' := c'.2; have hd' := d'.2
          have h1' : a'.1 < b'.1 := h1; have h2' : b'.1 < c'.1 := h2; have h3' : c'.1 < d'.1 := h3
          rcases u with ⟨u, hu⟩
          have hn1 : u ≠ a'.1 := fun h => hu1 (Fin.ext h)
          have hn2 : u ≠ b'.1 := fun h => hu2 (Fin.ext h)
          have hn3 : u ≠ c'.1 := fun h => hu3 (Fin.ext h)
          have hn4 : u ≠ d'.1 := fun h => hu4 (Fin.ext h)
          have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
          rcases hu' with rfl | rfl | rfl | rfl | rfl <;>
            (simp only [quadForOmitC, Prod.mk.injEq, Fin.ext_iff];
             change _ ∧ _ ∧ _ ∧ _; omega)
        rw [← hq] at hstep
        simp only [isShift3C, Bool.or_eq_true, beq_iff_eq] at hstep
        have hfil : List.filter (fun x => decide (x ≠ u)) (rot j) = List.filter (fun x => x != u) (rot j) := by
          apply List.filter_congr; intro x _; by_cases hxu : x = u <;> simp [hxu]
        rw [hfil]
        rcases hstep with (he | he) | he
        · exact ⟨0, by decide, by simpa using he⟩
        · exact ⟨1, by decide, he⟩
        · exact ⟨2, by decide, he⟩
    rcases hp_rot with hF | hT
    · exact Or.inl (hfrom_bool false hF)
    · exact Or.inr (hfrom_bool true hT)
  exact ⟨m, pEq, htri_eq, hord_m, hcross_iff, hrot_cons⟩

/-- Purely combinatorial 4-neighbor cut-row transfer: if `a, b, c, d` are 4 distinct neighbors of
    `v` in `D` whose linear order `[a, b, c, d]` is a cyclic shift of the CCW order at `v` (induced
    by `triOrient`) and has no middle crossing spoke, then `(a, b, c, d)` satisfies all 4 cut-row
    laws of `IsValidNeighborCut`. -/
lemma PolarGTDrawing.cut_laws_of_ccw_shift {n : ℕ} (D : PolarGTDrawing n)
    {v a b c d : Fin n}
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hccw : ∃ s : Fin n → ℝ,
      (∀ x y : Fin n, x ≠ v → y ≠ v → x ≠ y → s x ≠ s y) ∧
      (∀ x y : Fin n, x ≠ v → y ≠ v → (hxv : x < v) → (hyv : y < v) → (hxy : x < y) →
        (s x < s y ↔ D.triOrient x y v hxy hyv = true)) ∧
      (∀ x y : Fin n, x ≠ v → y ≠ v → (hvx : v < x) → (hvy : v < y) → (hxy : x < y) →
        (s x < s y ↔ D.triOrient v x y hvx hxy = false)) ∧
      (∀ x y : Fin n, x < v → v < y → s x < s y) ∧
      ∃ s₀ : ℝ, s₀ ≠ s a ∧ s₀ ≠ s b ∧ s₀ ≠ s c ∧ s₀ ≠ s d ∧
        let pos (u : Fin n) : ℝ := if s₀ < s u then s u - s₀ else s u - s₀ + 4
        pos a < pos b ∧ pos b < pos c ∧ pos c < pos d ∧
        ∀ u ∈ ({a, b, c, d} : Finset (Fin n)), 0 < s u ∧ s u < 4 ∧ 0 ≤ s₀ ∧ s₀ < 4)
    (hnomid1 : ¬ D.crossSystem.crosses s(v, b) s(a, c))
    (hnomid2 : ¬ D.crossSystem.crosses s(v, b) s(a, d))
    (hnomid3 : ¬ D.crossSystem.crosses s(v, c) s(a, d))
    (hnomid4 : ¬ D.crossSystem.crosses s(v, c) s(b, d)) :
    (D.crossSystem.crosses s(v, a) s(b, d) ↔ D.crossSystem.crosses s(v, a) s(c, d)) ∧
    ((D.crossSystem.crosses s(v, a) s(b, c) ↔ D.crossSystem.crosses s(v, b) s(c, d)) →
      (D.crossSystem.crosses s(v, a) s(b, d) ↔ D.crossSystem.crosses s(v, a) s(b, c))) ∧
    ((D.crossSystem.crosses s(v, a) s(b, c) ↔ D.crossSystem.crosses s(v, b) s(c, d)) →
      D.crossSystem.crosses s(a, d) s(b, c)) ∧
    (¬ (D.crossSystem.crosses s(v, a) s(b, c) ↔ D.crossSystem.crosses s(v, b) s(c, d)) →
      D.crossSystem.crosses s(a, b) s(c, d)) := by
  let S : Finset (Fin n) := {v, a, b, c, d}
  have hScard : S.card = 5 := by simp [S, hva, hvb, hvc, hvd, hab, hac, had, hbc, hbd, hcd]
  let emb : Fin 5 ↪o Fin n := S.orderEmbOfFin hScard
  let w : Fin 5 → Fin n := emb
  have hw_mono : StrictMono w := emb.strictMono
  have hsurj : ∀ z ∈ S, ∃ i : Fin 5, w i = z := by
    intro z hz
    have him : Finset.univ.image emb = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem S hScard i
      · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin, hScard]
    rw [← him] at hz; rcases Finset.mem_image.mp hz with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  obtain ⟨iv, hiv⟩ := hsurj v (by simp [S])
  obtain ⟨ia, hia⟩ := hsurj a (by simp [S])
  obtain ⟨ib, hib⟩ := hsurj b (by simp [S])
  obtain ⟨ic, hic⟩ := hsurj c (by simp [S])
  obtain ⟨id_, hid⟩ := hsurj d (by simp [S])
  obtain ⟨m, pEq, htri_eq, hord_m, hcross_iff, hrot_cons⟩ := D.five_emb_t5_data hw_mono
  let rot : Fin 5 → List (Fin 5) := fun i => (ccwRotMask m (pEq i)).map pEq.symm
  -- Show [pEq.symm ia, pEq.symm ib, pEq.symm ic, pEq.symm id_] is a cyclic shift of rot (pEq.symm iv)!
  rcases hccw with ⟨s, hsInj, hsR, hsL, hsRL, s₀, hs₀a, hs₀b, hs₀c, hs₀d, hpos_ab, hpos_bc, hpos_cd, hrange⟩
  -- For any x, y ∈ {ia, ib, ic, id_}, s (w x) < s (w y) ↔ ccwBeforeC m iv x y = true!
  have hs_iff_ccw : ∀ x y : Fin 5, x ≠ iv → y ≠ iv → x ≠ y →
      (s (w x) < s (w y) ↔ ccwBeforeC m iv x y = true) := by
    intro x y hxv hyv hxy
    have hwxv : w x ≠ v := fun h => hxv (hw_mono.injective (h.trans hiv.symm))
    have hwyv : w y ≠ v := fun h => hyv (hw_mono.injective (h.trans hiv.symm))
    have hne_s : s (w x) ≠ s (w y) := hsInj (w x) (w y) hwxv hwyv (fun h => hxy (hw_mono.injective h))
    simp only [ccwBeforeC]
    by_cases hx : x < iv <;> by_cases hy : y < iv
    · have hwx : w x < v := hiv ▸ hw_mono hx
      have hwy : w y < v := hiv ▸ hw_mono hy
      simp only [hx, hy, decide_true, Bool.and_self, ↓reduceIte]
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · simp only [hlt, ↓reduceIte, htri_eq x y iv hlt hy]
        have h := hsR (w x) (w y) hwxv hwyv hwx hwy (hw_mono hlt)
        simpa [hiv] using h
      · have hn : ¬ x < y := not_lt.mpr (le_of_lt hgt)
        simp only [hn, ↓reduceIte, htri_eq y x iv hgt hx]
        have h := hsR (w y) (w x) hwyv hwxv hwy hwx (hw_mono hgt)
        cases ho : D.triOrient (w y) (w x) (w iv) (hw_mono hgt) (hw_mono hx)
        · simp only [Bool.not_false, iff_true]
          have ho' : D.triOrient (w y) (w x) v (hw_mono hgt) hwx = false := by simpa [hiv] using ho
          exact lt_of_le_of_ne (not_lt.mp (fun h' => Bool.false_ne_true (ho'.symm.trans (h.mp h')))) hne_s
        · simp only [Bool.not_true, Bool.false_eq_true, iff_false, not_lt]
          have ho' : D.triOrient (w y) (w x) v (hw_mono hgt) hwx = true := by simpa [hiv] using ho
          exact le_of_lt (h.mpr ho')
    · have hygt : iv < y := lt_of_le_of_ne (not_lt.mp hy) hyv.symm
      have hwx : w x < v := hiv ▸ hw_mono hx
      have hwy : v < w y := hiv ▸ hw_mono hygt
      have hnx : ¬ iv < x := not_lt.mpr (le_of_lt hx)
      simp [hx, hy, hygt, hnx, hsRL (w x) (w y) hwx hwy]
    · have hxgt : iv < x := lt_of_le_of_ne (not_lt.mp hx) hxv.symm
      have hwx : v < w x := hiv ▸ hw_mono hxgt
      have hwy : w y < v := hiv ▸ hw_mono hy
      have hny : ¬ iv < y := not_lt.mpr (le_of_lt hy)
      simp [hx, hy, hxgt, hny, not_lt.mpr (le_of_lt (hsRL (w y) (w x) hwy hwx))]
    · have hxgt : iv < x := lt_of_le_of_ne (not_lt.mp hx) hxv.symm
      have hygt : iv < y := lt_of_le_of_ne (not_lt.mp hy) hyv.symm
      have hwx : v < w x := hiv ▸ hw_mono hxgt
      have hwy : v < w y := hiv ▸ hw_mono hygt
      simp only [hx, hy, hxgt, hygt, decide_false, decide_true, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · simp only [hlt, ↓reduceIte, htri_eq iv x y hxgt hlt]
        have h := hsL (w x) (w y) hwxv hwyv hwx hwy (hw_mono hlt)
        cases ho : D.triOrient (w iv) (w x) (w y) (hw_mono hxgt) (hw_mono hlt)
        · simp only [Bool.not_false, iff_true]; exact h.mpr (by simpa [hiv] using ho)
        · simp only [Bool.not_true, Bool.false_eq_true, iff_false]
          intro hs'; exact (by decide : true ≠ false) ((by simpa [hiv] using ho : D.triOrient v (w x) (w y) hwx (hw_mono hlt) = true).symm.trans (h.mp hs'))
      · have hn : ¬ x < y := not_lt.mpr (le_of_lt hgt)
        simp only [hn, ↓reduceIte, htri_eq iv y x hygt hgt]
        have h := hsL (w y) (w x) hwyv hwxv hwy hwx (hw_mono hgt)
        cases ho : D.triOrient (w iv) (w y) (w x) (hw_mono hygt) (hw_mono hgt)
        · simp only [Bool.false_eq_true, iff_false, not_lt]
          exact le_of_lt (h.mpr (by simpa [hiv] using ho))
        · simp only [iff_true]
          exact lt_of_le_of_ne (not_lt.mp (fun h' => (by decide : true ≠ false) ((by simpa [hiv] using ho : D.triOrient v (w y) (w x) hwy (hw_mono hgt) = true).symm.trans (h.mp h')))) hne_s
  -- Unpack ccwRotMask m iv = [u0, u1, u2, u3] and show [ia, ib, ic, id_] is a cyclic shift of it!
  unfold ccwRotRespectsOrder at hord_m
  have hord_iv := List.all_eq_true.mp hord_m iv (List.mem_finRange iv)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hord_iv
  rcases hord_iv with ⟨⟨⟨hlen_iv, hnd_iv⟩, hne_iv⟩, hord_pairs⟩
  rcases hl : ccwRotMask m iv with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩ <;>
    simp [hl] at hlen_iv
  rw [hl] at hnd_iv hne_iv hord_pairs
  have hu_ne : u0 ≠ iv ∧ u1 ≠ iv ∧ u2 ≠ iv ∧ u3 ≠ iv :=
    ⟨hne_iv u0 (by simp), hne_iv u1 (by simp), hne_iv u2 (by simp), hne_iv u3 (by simp)⟩
  have hu_pair : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_iv
    exact ⟨hnd_iv.1.1, hnd_iv.1.2.1, hnd_iv.1.2.2, hnd_iv.2.1.1, hnd_iv.2.1.2, hnd_iv.2.2.1⟩
  have hccw01 : ccwBeforeC m iv u0 u1 = true := by
    have h := hord_pairs 0 (List.mem_finRange _) 1 (List.mem_finRange _); simpa using h
  have hccw12 : ccwBeforeC m iv u1 u2 = true := by
    have h := hord_pairs 1 (List.mem_finRange _) 2 (List.mem_finRange _); simpa using h
  have hccw23 : ccwBeforeC m iv u2 u3 = true := by
    have h := hord_pairs 2 (List.mem_finRange _) 3 (List.mem_finRange _); simpa using h
  have hs01 : s (w u0) < s (w u1) := (hs_iff_ccw u0 u1 hu_ne.1 hu_ne.2.1 hu_pair.1).mpr hccw01
  have hs12 : s (w u1) < s (w u2) := (hs_iff_ccw u1 u2 hu_ne.2.1 hu_ne.2.2.1 hu_pair.2.2.2.1).mpr hccw12
  have hs23 : s (w u2) < s (w u3) := (hs_iff_ccw u2 u3 hu_ne.2.2.1 hu_ne.2.2.2 hu_pair.2.2.2.2.2).mpr hccw23
  -- Both {ia, ib, ic, id_} and {u0, u1, u2, u3} equal Finset.univ.erase iv!
  have hia_ne : ia ≠ iv := fun h => hva (hiv.symm.trans (by rw [← h, hia]))
  have hib_ne : ib ≠ iv := fun h => hvb (hiv.symm.trans (by rw [← h, hib]))
  have hic_ne : ic ≠ iv := fun h => hvc (hiv.symm.trans (by rw [← h, hic]))
  have hid_ne : id_ ≠ iv := fun h => hvd (hiv.symm.trans (by rw [← h, hid]))
  have hset_abcd : ({ia, ib, ic, id_} : Finset (Fin 5)) = Finset.univ.erase iv := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
    · have hne1 : ia ≠ ib := fun h => hab (hia.symm.trans (by rw [h, hib]))
      have hne2 : ia ≠ ic := fun h => hac (hia.symm.trans (by rw [h, hic]))
      have hne3 : ia ≠ id_ := fun h => had (hia.symm.trans (by rw [h, hid]))
      have hne4 : ib ≠ ic := fun h => hbc (hib.symm.trans (by rw [h, hic]))
      have hne5 : ib ≠ id_ := fun h => hbd (hib.symm.trans (by rw [h, hid]))
      have hne6 : ic ≠ id_ := fun h => hcd (hic.symm.trans (by rw [h, hid]))
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp [hne1, hne2, hne3, hne4, hne5, hne6]
  have hset_u : ({u0, u1, u2, u3} : Finset (Fin 5)) = Finset.univ.erase iv := by
    rcases hu_ne with ⟨hu0, hu1, hu2, hu3⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp [hu_pair.1, hu_pair.2.1, hu_pair.2.2.1, hu_pair.2.2.2.1, hu_pair.2.2.2.2.1, hu_pair.2.2.2.2.2]
  have hset_eq : ({ia, ib, ic, id_} : Finset (Fin 5)) = {u0, u1, u2, u3} := hset_abcd.trans hset_u.symm
  -- Helper: strictly increasing `pos` on equal 4-element sets determines the 4-tuple uniquely!
  let pos5 (x : Fin 5) : ℝ := if s₀ < s (w x) then s (w x) - s₀ else s (w x) - s₀ + 4
  have hpos_abcd : pos5 ia < pos5 ib ∧ pos5 ib < pos5 ic ∧ pos5 ic < pos5 id_ := by
    simpa [pos5, hia, hib, hic, hid] using And.intro hpos_ab (And.intro hpos_bc hpos_cd)
  have hu_range : ∀ x ∈ ({u0, u1, u2, u3} : Finset (Fin 5)),
      0 < s (w x) ∧ s (w x) < 4 ∧ 0 ≤ s₀ ∧ s₀ < 4 ∧ s₀ ≠ s (w x) := by
    intro x hx; rw [← hset_eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hr := hrange a (by simp); rw [hia]; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hs₀a⟩
    · have hr := hrange b (by simp); rw [hib]; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hs₀b⟩
    · have hr := hrange c (by simp); rw [hic]; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hs₀c⟩
    · have hr := hrange d (by simp); rw [hid]; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hs₀d⟩
  have hr0 := hu_range u0 (by simp)
  have hr1 := hu_range u1 (by simp)
  have hr2 := hu_range u2 (by simp)
  have hr3 := hu_range u3 (by simp)
  have hset_rot1 : ({u0, u1, u2, u3} : Finset (Fin 5)) = {u1, u2, u3, u0} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  have hset_rot2 : ({u0, u1, u2, u3} : Finset (Fin 5)) = {u2, u3, u0, u1} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  have hset_rot3 : ({u0, u1, u2, u3} : Finset (Fin 5)) = {u3, u0, u1, u2} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  -- Case split on where s₀ lies relative to s(w u0) < s(w u1) < s(w u2) < s(w u3)!
  have hshift : ∃ k : ℕ, k < 4 ∧
      [ia, ib, ic, id_] = [u0, u1, u2, u3].drop k ++ [u0, u1, u2, u3].take k := by
    by_cases h0 : s₀ < s (w u0)
    · refine ⟨0, by decide, ?_⟩
      apply list4_eq_of_strict_pos pos5 hset_eq hpos_abcd.1 hpos_abcd.2.1 hpos_abcd.2.2 <;>
        simp only [pos5, h0, lt_trans h0 hs01, lt_trans h0 (lt_trans hs01 hs12),
          lt_trans h0 (lt_trans hs01 (lt_trans hs12 hs23)), ↓reduceIte] <;> linarith
    · have h0' : s (w u0) < s₀ := lt_of_le_of_ne (not_lt.mp h0) hr0.2.2.2.2.symm
      by_cases h1 : s₀ < s (w u1)
      · refine ⟨1, by decide, ?_⟩
        apply list4_eq_of_strict_pos pos5 (hset_eq.trans hset_rot1) hpos_abcd.1 hpos_abcd.2.1 hpos_abcd.2.2 <;>
          simp only [pos5, h0, h1, lt_trans h1 hs12, lt_trans h1 (lt_trans hs12 hs23), ↓reduceIte] <;>
          linarith [hr0.1, hr3.2.1]
      · have h1' : s (w u1) < s₀ := lt_of_le_of_ne (not_lt.mp h1) hr1.2.2.2.2.symm
        by_cases h2 : s₀ < s (w u2)
        · refine ⟨2, by decide, ?_⟩
          apply list4_eq_of_strict_pos pos5 (hset_eq.trans hset_rot2) hpos_abcd.1 hpos_abcd.2.1 hpos_abcd.2.2 <;>
            simp only [pos5, h0, h1, h2, lt_trans h2 hs23, ↓reduceIte] <;>
            linarith [hr0.1, hr3.2.1]
        · have h2' : s (w u2) < s₀ := lt_of_le_of_ne (not_lt.mp h2) hr2.2.2.2.2.symm
          by_cases h3 : s₀ < s (w u3)
          · refine ⟨3, by decide, ?_⟩
            apply list4_eq_of_strict_pos pos5 (hset_eq.trans hset_rot3) hpos_abcd.1 hpos_abcd.2.1 hpos_abcd.2.2 <;>
              simp only [pos5, h0, h1, h2, h3, ↓reduceIte] <;>
              linarith [hr0.1, hr3.2.1]
          · refine ⟨0, by decide, ?_⟩
            apply list4_eq_of_strict_pos pos5 hset_eq hpos_abcd.1 hpos_abcd.2.1 hpos_abcd.2.2 <;>
              simp only [pos5, h0, h1, h2, h3, ↓reduceIte] <;> linarith
  -- Map the cyclic shift to Fin 5 via pEq.symm and apply t5_rotations_unique_and_cut_rows!
  rcases hshift with ⟨k, hk4, hshift_eq⟩
  let vi := pEq.symm iv
  let ai := pEq.symm ia; let bi := pEq.symm ib; let ci := pEq.symm ic; let di := pEq.symm id_
  have hrot_shift : [ai, bi, ci, di] = (rot vi).drop k ++ (rot vi).take k := by
    have hmap := congr_arg (List.map pEq.symm) hshift_eq
    simpa [rot, vi, ai, bi, ci, di, hl, List.map_append, List.map_drop, List.map_take] using hmap
  have hcr_at : ∀ (x y z t : Fin 5),
      standardT5Crosses s(x, y) s(z, t) ↔
        D.crossSystem.crosses s(w (pEq x), w (pEq y)) s(w (pEq z), w (pEq t)) := hcross_iff
  have hcr_va_bd : standardT5Crosses s(vi, ai) s(bi, di) ↔ D.crossSystem.crosses s(v, a) s(b, d) := by
    simpa [vi, ai, bi, di, hiv, hia, hib, hid] using hcr_at vi ai bi di
  have hcr_va_cd : standardT5Crosses s(vi, ai) s(ci, di) ↔ D.crossSystem.crosses s(v, a) s(c, d) := by
    simpa [vi, ai, ci, di, hiv, hia, hic, hid] using hcr_at vi ai ci di
  have hcr_va_bc : standardT5Crosses s(vi, ai) s(bi, ci) ↔ D.crossSystem.crosses s(v, a) s(b, c) := by
    simpa [vi, ai, bi, ci, hiv, hia, hib, hic] using hcr_at vi ai bi ci
  have hcr_vb_cd : standardT5Crosses s(vi, bi) s(ci, di) ↔ D.crossSystem.crosses s(v, b) s(c, d) := by
    simpa [vi, bi, ci, di, hiv, hib, hic, hid] using hcr_at vi bi ci di
  have hcr_ad_bc : standardT5Crosses s(ai, di) s(bi, ci) ↔ D.crossSystem.crosses s(a, d) s(b, c) := by
    simpa [ai, bi, ci, di, hia, hib, hic, hid] using hcr_at ai di bi ci
  have hcr_ab_cd : standardT5Crosses s(ai, bi) s(ci, di) ↔ D.crossSystem.crosses s(a, b) s(c, d) := by
    simpa [ai, bi, ci, di, hia, hib, hic, hid] using hcr_at ai bi ci di
  have hsurv : IsT5SurvivingCut vi [ai, bi, ci, di] := by
    refine ⟨?_, ?_⟩
    · rcases hrot_cons with hF | hT
      · exact ⟨fun _ => false, rot, k, hF, hk4, hrot_shift⟩
      · exact ⟨fun _ => true, rot, k, hT, hk4, hrot_shift⟩
    · intro i j k' hi hj hk'
      simp only [List.length_cons, List.length_nil] at hk'
      have hcases : (i = 0 ∧ j = 1 ∧ k' = 2) ∨ (i = 0 ∧ j = 1 ∧ k' = 3) ∨
          (i = 0 ∧ j = 2 ∧ k' = 3) ∨ (i = 1 ∧ j = 2 ∧ k' = 3) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · intro h; exact hnomid1 (by simpa [vi, ai, bi, ci, hiv, hia, hib, hic] using (hcr_at vi bi ai ci).mp h)
      · intro h; exact hnomid2 (by simpa [vi, ai, bi, di, hiv, hia, hib, hid] using (hcr_at vi bi ai di).mp h)
      · intro h; exact hnomid3 (by simpa [vi, ai, ci, di, hiv, hia, hic, hid] using (hcr_at vi ci ai di).mp h)
      · intro h; exact hnomid4 (by simpa [vi, bi, ci, di, hiv, hib, hic, hid] using (hcr_at vi ci bi di).mp h)
  obtain ⟨rows, _, hrows_iff, hrows_laws⟩ := t5_rotations_unique_and_cut_rows.2.2.2
  have hlaws := hrows_laws vi ai bi ci di ((hrows_iff (vi, [ai, bi, ci, di])).mpr hsurv)
  rw [hcr_va_bd, hcr_va_cd, hcr_va_bc, hcr_vb_cd, hcr_ad_bc, hcr_ab_cd] at hlaws
  exact hlaws


/-! ## 4. Vertex Box, CCW Boundary Parametrization, and `polar_cut_is_valid_neighbor_cut` -/

/-- On any four pairwise distinct vertices of `D`, exactly one of the three matchings crosses. -/
lemma PolarGTDrawing.four_distinct_exact_one_crossing {n : ℕ} (D : PolarGTDrawing n)
    {v a b c : Fin n}
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (D.crossSystem.crosses s(v, a) s(b, c) ∨
     D.crossSystem.crosses s(v, b) s(a, c) ∨
     D.crossSystem.crosses s(v, c) s(a, b)) ∧
    ¬ (D.crossSystem.crosses s(v, a) s(b, c) ∧ D.crossSystem.crosses s(v, b) s(a, c)) ∧
    ¬ (D.crossSystem.crosses s(v, a) s(b, c) ∧ D.crossSystem.crosses s(v, c) s(a, b)) ∧
    ¬ (D.crossSystem.crosses s(v, b) s(a, c) ∧ D.crossSystem.crosses s(v, c) s(a, b)) := by
  let S : Finset (Fin n) := {v, a, b, c}
  have hScard : S.card = 4 := by simp [S, hva, hvb, hvc, hab, hac, hbc]
  let emb : Fin 4 ↪o Fin n := S.orderEmbOfFin hScard
  let x0 := emb 0; let x1 := emb 1; let x2 := emb 2; let x3 := emb 3
  have h01 : x0 < x1 := emb.strictMono (by decide)
  have h12 : x1 < x2 := emb.strictMono (by decide)
  have h23 : x2 < x3 := emb.strictMono (by decide)
  have h4 := D.four_vertex_class h01 h12 h23
  -- Map crossings on {x0, x1, x2, x3} to the 3 unordered matchings of {v, a, b, c}
  have hsurj : ∀ z ∈ S, z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 := by
    intro z hz
    have him : Finset.univ.image emb = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem S hScard i
      · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin, hScard]
    rw [← him] at hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; fin_cases i <;> simp [x0, x1, x2, x3]
  have hmem_v := hsurj v (by simp [S])
  have hmem_a := hsurj a (by simp [S])
  have hmem_b := hsurj b (by simp [S])
  have hmem_c := hsurj c (by simp [S])
  -- The 3 matchings of {v, a, b, c} form the same 3-element set as the 3 matchings of {x0, x1, x2, x3}!
  have htwo : ∀ {p q r t : Fin n}, p ≠ q → (p = r ∨ p = t) → (q = r ∨ q = t) → s(p, q) = s(r, t) := by
    intro p q r t hpq hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hpq
  have hmatch_eq : ∀ {p1 p2 p3 p4 : Fin n},
      (p1 = x0 ∨ p1 = x1 ∨ p1 = x2 ∨ p1 = x3) → (p2 = x0 ∨ p2 = x1 ∨ p2 = x2 ∨ p2 = x3) →
      (p3 = x0 ∨ p3 = x1 ∨ p3 = x2 ∨ p3 = x3) → (p4 = x0 ∨ p4 = x1 ∨ p4 = x2 ∨ p4 = x3) →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      s(s(p1, p2), s(p3, p4)) = s(s(x0, x3), s(x1, x2)) ∨
      s(s(p1, p2), s(p3, p4)) = s(s(x0, x1), s(x2, x3)) ∨
      s(s(p1, p2), s(p3, p4)) = s(s(x0, x2), s(x1, x3)) := by
    intro p1 p2 p3 p4 h1 h2 h3 h4' n12 n13 n14 n23 n24 n34
    have hx0 : p1 = x0 ∨ p2 = x0 ∨ p3 = x0 ∨ p4 = x0 := by
      by_contra hn; push Not at hn
      have hsub : ({p1, p2, p3, p4} : Finset (Fin n)) ⊆ {x1, x2, x3} := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl | rfl | rfl
        · exact h1.resolve_left hn.1
        · exact h2.resolve_left hn.2.1
        · exact h3.resolve_left hn.2.2.1
        · exact h4'.resolve_left hn.2.2.2
      have hc4 : ({p1, p2, p3, p4} : Finset (Fin n)).card = 4 := by simp [n12, n13, n14, n23, n24, n34]
      have hc3 : ({x1, x2, x3} : Finset (Fin n)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
      have := Finset.card_le_card hsub; omega
    have hfirst : ∀ {z1 z2 z3 : Fin n},
        (z1 = x1 ∨ z1 = x2 ∨ z1 = x3) → (z2 = x1 ∨ z2 = x2 ∨ z2 = x3) → (z3 = x1 ∨ z3 = x2 ∨ z3 = x3) →
        z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
        s(s(x0, z1), s(z2, z3)) = s(s(x0, x3), s(x1, x2)) ∨
        s(s(x0, z1), s(z2, z3)) = s(s(x0, x1), s(x2, x3)) ∨
        s(s(x0, z1), s(z2, z3)) = s(s(x0, x2), s(x1, x3)) := by
      intro z1 z2 z3 hz1 hz2 hz3 m12 m13 m23
      rcases hz1 with rfl | rfl | rfl
      · right; left; rw [htwo m23 (hz2.resolve_left m12.symm) (hz3.resolve_left m13.symm)]
      · right; right
        have hz2' : z2 = x1 ∨ z2 = x3 := by rcases hz2 with h | h | h; exact Or.inl h; exact absurd h m12.symm; exact Or.inr h
        have hz3' : z3 = x1 ∨ z3 = x3 := by rcases hz3 with h | h | h; exact Or.inl h; exact absurd h m13.symm; exact Or.inr h
        rw [htwo m23 hz2' hz3']
      · left
        have hz2' : z2 = x1 ∨ z2 = x2 := by rcases hz2 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h m12.symm
        have hz3' : z3 = x1 ∨ z3 = x2 := by rcases hz3 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h m13.symm
        rw [htwo m23 hz2' hz3']
    rcases hx0 with rfl | rfl | rfl | rfl
    · exact hfirst (h2.resolve_left n12.symm) (h3.resolve_left n13.symm) (h4'.resolve_left n14.symm) n23 n24 n34
    · rw [Sym2.eq_swap (a := p1)]; exact hfirst (h1.resolve_left n12) (h3.resolve_left n23.symm) (h4'.resolve_left n24.symm) n13 n14 n34
    · rw [Sym2.eq_swap (a := s(p1, p2))]; exact hfirst (h4'.resolve_left n34.symm) (h1.resolve_left n13) (h2.resolve_left n23) n14.symm n24.symm n12
    · rw [Sym2.eq_swap (a := s(p1, p2)), Sym2.eq_swap (a := p3)]; exact hfirst (h3.resolve_left n34) (h1.resolve_left n14) (h2.resolve_left n24) n13.symm n23.symm n12
  let m1 := s(s(v, a), s(b, c))
  let m2 := s(s(v, b), s(a, c))
  let m3 := s(s(v, c), s(a, b))
  let t1 := s(s(x0, x3), s(x1, x2))
  let t2 := s(s(x0, x1), s(x2, x3))
  let t3 := s(s(x0, x2), s(x1, x3))
  have hm1 := hmatch_eq hmem_v hmem_a hmem_b hmem_c hva hvb hvc hab hac hbc
  have hm2 := hmatch_eq hmem_v hmem_b hmem_a hmem_c hvb hva hvc hab.symm hbc hac
  have hm3 := hmatch_eq hmem_v hmem_c hmem_a hmem_b hvc hva hvb hac.symm hbc.symm hab
  have hne12 : m1 ≠ m2 := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
      rcases Sym2.eq_iff.mp hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact hab h2 | exact hvb h1 | exact hac h2 | exact hvc h1
  have hne13 : m1 ≠ m3 := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
      rcases Sym2.eq_iff.mp hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact hac h2 | exact hvc h1 | exact hab h2 | exact hvb h1
  have hne23 : m2 ≠ m3 := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
      rcases Sym2.eq_iff.mp hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact hbc h2 | exact hvc h1 | exact hvb h1 | exact hva h1
  have hcr_iff : ∀ {e₁ e₂ f₁ f₂ : Sym2 (Fin n)}, s(e₁, e₂) = s(f₁, f₂) →
      (D.crossSystem.crosses e₁ e₂ ↔ D.crossSystem.crosses f₁ f₂) := by
    intro e₁ e₂ f₁ f₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact ⟨D.crossSystem.symm, D.crossSystem.symm⟩
  -- Exactly one of t1, t2 crosses, and t3 never crosses!
  have ht_exact : (D.crossSystem.crosses s(x0, x3) s(x1, x2) ∧ ¬ D.crossSystem.crosses s(x0, x1) s(x2, x3) ∧ ¬ D.crossSystem.crosses s(x0, x2) s(x1, x3)) ∨
      (¬ D.crossSystem.crosses s(x0, x3) s(x1, x2) ∧ D.crossSystem.crosses s(x0, x1) s(x2, x3) ∧ ¬ D.crossSystem.crosses s(x0, x2) s(x1, x3)) := by
    by_cases heq : D.triOrient x0 x1 x2 h01 h12 = D.triOrient x1 x2 x3 h12 h23
    · exact Or.inl ⟨h4.2.1.mpr heq, fun hc => h4.2.2.1.mp hc heq, h4.2.2.2⟩
    · exact Or.inr ⟨fun hc => heq (h4.2.1.mp hc), h4.2.2.1.mpr heq, h4.2.2.2⟩
  -- Since {m1, m2, m3} ⊆ {t1, t2, t3} and m1, m2, m3 are pairwise distinct, {m1, m2, m3} is a bijection with {t1, t2, t3}!
  have hbij : ∀ p q r : Sym2 (Sym2 (Fin n)), p ≠ q → p ≠ r → q ≠ r →
      (p = t1 ∨ p = t2 ∨ p = t3) → (q = t1 ∨ q = t2 ∨ q = t3) → (r = t1 ∨ r = t2 ∨ r = t3) →
      (t1 = p ∨ t1 = q ∨ t1 = r) ∧ (t2 = p ∨ t2 = q ∨ t2 = r) := by
    intro p q r hpq hpr hqr hp hq hr
    rcases hp with rfl | rfl | rfl <;> rcases hq with hq | hq | hq <;> rcases hr with hr | hr | hr <;>
      first | exact absurd hq.symm hpq | exact absurd hr.symm hpr | exact absurd (hq.trans hr.symm) hqr |
        (subst hq; subst hr; exact ⟨by simp, by simp⟩)
  obtain ⟨ht1_in, ht2_in⟩ := hbij m1 m2 m3 hne12 hne13 hne23 hm1 hm2 hm3
  have hcr_m_of_t : ∀ {p : Sym2 (Fin n) × Sym2 (Fin n)},
      s(p.1, p.2) = t1 ∨ s(p.1, p.2) = t2 ∨ s(p.1, p.2) = t3 →
      D.crossSystem.crosses p.1 p.2 →
      ((D.crossSystem.crosses s(x0, x3) s(x1, x2) → s(p.1, p.2) = t1) ∧
       (D.crossSystem.crosses s(x0, x1) s(x2, x3) → s(p.1, p.2) = t2)) := by
    intro ⟨e1, e2⟩ hm hcr
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · rcases ht_exact with ⟨_, hn2, hn3⟩ | ⟨hn1, _, _⟩
      · rcases hm with h | h | h
        · exact h
        · exact absurd ((hcr_iff h).mp hcr) hn2
        · exact absurd ((hcr_iff h).mp hcr) hn3
      · exact absurd h1 hn1
    · rcases ht_exact with ⟨_, hn2, _⟩ | ⟨hn1, _, hn3⟩
      · exact absurd h2 hn2
      · rcases hm with h | h | h
        · exact absurd ((hcr_iff h).mp hcr) hn1
        · exact h
        · exact absurd ((hcr_iff h).mp hcr) hn3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ht_exact with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
    · rcases ht1_in with h | h | h
      · exact Or.inl ((hcr_iff h.symm).mpr h1)
      · exact Or.inr (Or.inl ((hcr_iff h.symm).mpr h1))
      · exact Or.inr (Or.inr ((hcr_iff h.symm).mpr h1))
    · rcases ht2_in with h | h | h
      · exact Or.inl ((hcr_iff h.symm).mpr h2)
      · exact Or.inr (Or.inl ((hcr_iff h.symm).mpr h2))
      · exact Or.inr (Or.inr ((hcr_iff h.symm).mpr h2))
  · rintro ⟨hc1, hc2⟩
    rcases ht_exact with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
    · exact hne12 (((hcr_m_of_t (p := (s(v, a), s(b, c))) hm1 hc1).1 h1).trans
        ((hcr_m_of_t (p := (s(v, b), s(a, c))) hm2 hc2).1 h1).symm)
    · exact hne12 (((hcr_m_of_t (p := (s(v, a), s(b, c))) hm1 hc1).2 h2).trans
        ((hcr_m_of_t (p := (s(v, b), s(a, c))) hm2 hc2).2 h2).symm)
  · rintro ⟨hc1, hc3⟩
    rcases ht_exact with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
    · exact hne13 (((hcr_m_of_t (p := (s(v, a), s(b, c))) hm1 hc1).1 h1).trans
        ((hcr_m_of_t (p := (s(v, c), s(a, b))) hm3 hc3).1 h1).symm)
    · exact hne13 (((hcr_m_of_t (p := (s(v, a), s(b, c))) hm1 hc1).2 h2).trans
        ((hcr_m_of_t (p := (s(v, c), s(a, b))) hm3 hc3).2 h2).symm)
  · rintro ⟨hc2, hc3⟩
    rcases ht_exact with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
    · exact hne23 (((hcr_m_of_t (p := (s(v, b), s(a, c))) hm2 hc2).1 h1).trans
        ((hcr_m_of_t (p := (s(v, c), s(a, b))) hm3 hc3).1 h1).symm)
    · exact hne23 (((hcr_m_of_t (p := (s(v, b), s(a, c))) hm2 hc2).2 h2).trans
        ((hcr_m_of_t (p := (s(v, c), s(a, b))) hm3 hc3).2 h2).symm)

/-- A small rectangular box around `(D.θ v, D.r v)` avoiding all non-incident edges and vertices,
    through whose right wall (`u < v`) and left wall (`v < u`) every incident edge exits strictly. -/
lemma PolarGTDrawing.exists_vertex_box {n : ℕ} (D : PolarGTDrawing n) (v : Fin n)
    (ρ_lo : ℝ) (hρ_lo : ρ_lo < D.r v) :
    ∃ δ_x δ_y : ℝ, 0 < δ_x ∧ 0 < δ_y ∧
      δ_x < D.θ v ∧ δ_x < 2 * Real.pi - D.θ v ∧
      (∀ u : Fin n, u ≠ v → δ_x < |D.θ u - D.θ v|) ∧
      δ_y < D.r v / 2 ∧ ρ_lo < D.r v - δ_y ∧
      (∀ (i j : Fin n) (h : i < j), i ≠ v → j ≠ v →
        ∀ p : ℝ × ℝ, |p.1 - D.θ v| ≤ δ_x → |p.2 - D.r v| ≤ δ_y → ¬ D.OnEdge i j h p) ∧
      (∀ (u : Fin n) (h : u < v) (α : ℝ), α ∈ Set.Icc (D.θ v) (D.θ v + δ_x) →
        |D.edgeR u v h α - D.r v| < δ_y) ∧
      (∀ (u : Fin n) (h : v < u) (α : ℝ), α ∈ Set.Icc (D.θ v - δ_x) (D.θ v) →
        |D.edgeR v u h (α + 2 * Real.pi) - D.r v| < δ_y) := by
  classical
  -- Step 1: Angular separation from 0, 2π, and every D.θ u (u ≠ v)
  obtain ⟨δ_ang0, hδ_ang0, hδ_ang0_le⟩ := exists_pos_le_all (Finset.univ.erase v)
    (fun u => |D.θ u - D.θ v|)
    (fun u hu => abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hu).1 (D.θ_strictMono.injective h))))
  let δ_ang := min (min (D.θ v / 2) ((2 * Real.pi - D.θ v) / 2)) (δ_ang0 / 2)
  have hδ_ang : 0 < δ_ang :=
    lt_min (lt_min (half_pos (D.θ_pos v)) (half_pos (sub_pos.mpr (D.θ_lt_two_pi v)))) (half_pos hδ_ang0)
  -- Step 2: Compactness distance from (D.θ v, D.r v) to every non-incident edge (i, j)
  have hnot_v : ∀ (i j : Fin n) (h : i < j), i ≠ v → j ≠ v → ¬ D.OnEdge i j h (D.θ v, D.r v) := by
    intro i j h hiv hjv hon
    rw [D.onEdge_iff_wrap h, wrapAngle_eq_self ⟨le_of_lt (D.θ_pos v), D.θ_lt_two_pi v⟩] at hon
    rcases hon with ⟨hact, hrad⟩
    rcases lt_or_gt_of_ne hiv.symm with hvi | hiv'
    · have hle : D.θ v ≤ D.θ i := le_of_lt (D.θ_strictMono hvi)
      simp only [PolarGTDrawing.radAt, hle, ↓reduceIte] at hrad
      exact (D.avoid_vertex i j h v hiv.symm hjv.symm).1 hvi hrad.symm
    · have hnot_le : ¬ D.θ v ≤ D.θ i := not_le.mpr (D.θ_strictMono hiv')
      have hjv_lt : j < v := by
        rcases hact with h' | h'
        · exact absurd h' hnot_le
        · exact D.θ_strictMono.lt_iff_lt.mp (lt_of_le_of_ne h' (fun he => hjv (D.θ_strictMono.injective he)))
      simp only [PolarGTDrawing.radAt, hnot_le, ↓reduceIte] at hrad
      exact (D.avoid_vertex i j h v hiv.symm hjv.symm).2 hjv_lt hrad.symm
  have hclosed_non : ∀ ij : Fin n × Fin n, ∃ r : ℝ, 0 < r ∧
      ∀ (h : ij.1 < ij.2), ij.1 ≠ v → ij.2 ≠ v →
        ∀ p : ℝ × ℝ, |p.1 - D.θ v| ≤ r → |p.2 - D.r v| ≤ r → ¬ D.OnEdge ij.1 ij.2 h p := by
    intro ⟨i, j⟩
    by_cases hcond : ∃ h : i < j, i ≠ v ∧ j ≠ v
    · rcases hcond with ⟨hij, hiv, hjv⟩
      have hnot := hnot_v i j hij hiv hjv
      have hk_range : ∀ (p : ℝ × ℝ) (k : ℤ), |p.1 - D.θ v| ≤ 1 →
          p.1 - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi) →
          k ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) := by
        intro p k hp hI
        have hlo : (-3 : ℝ) < (k : ℝ) := by
          by_contra hle; push Not at hle
          have h1 : (k : ℝ) * (2 * Real.pi) ≤ (-3 : ℝ) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          linarith [(abs_le.mp hp).1, D.θ_pos v, hI.2, D.θ_lt_two_pi i, Real.two_le_pi]
        have hhi : (k : ℝ) < 3 := by
          by_contra hge; push Not at hge
          have h1 : (3 : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hge (by positivity)
          linarith [(abs_le.mp hp).2, D.θ_lt_two_pi v, hI.1, D.θ_pos j, Real.two_le_pi]
        have h1 : (-3 : ℤ) < k := by exact_mod_cast hlo
        have h2 : k < (3 : ℤ) := by exact_mod_cast hhi
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hper_k : ∀ k : ℤ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
          ∀ p : ℝ × ℝ, |p.1 - D.θ v| ≤ r → |p.2 - D.r v| ≤ r →
            ¬ (p.1 - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi) ∧
               p.2 = D.edgeR i j hij (p.1 - (k : ℝ) * (2 * Real.pi))) := by
        intro k
        let S_k : Set (ℝ × ℝ) := (fun s => (s + (k : ℝ) * (2 * Real.pi), D.edgeR i j hij s)) ''
          Set.Icc (D.θ j) (D.θ i + 2 * Real.pi)
        have hcomp : IsCompact S_k :=
          isCompact_Icc.image_of_continuousOn
            (ContinuousOn.prodMk (continuousOn_id.add continuousOn_const) (D.edgeR_cont i j hij))
        have hne : S_k.Nonempty := ⟨(D.θ j + (k : ℝ) * (2 * Real.pi), D.edgeR i j hij (D.θ j)),
          D.θ j, ⟨le_rfl, by linarith [D.θ_pos i, D.θ_lt_two_pi j]⟩, rfl⟩
        have hnot_in : (D.θ v, D.r v) ∉ S_k := by
          rintro ⟨s, hs, heq⟩
          have h1 : s = D.θ v - (k : ℝ) * (2 * Real.pi) := by linarith [(Prod.mk.inj heq).1]
          exact hnot ⟨k, h1 ▸ hs, (Prod.mk.inj heq).2.symm.trans (by rw [h1])⟩
        obtain ⟨q₀, hq₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
        have hd_pos : 0 < dist q₀ (D.θ v, D.r v) := dist_pos.mpr (fun h => hnot_in (h ▸ hq₀))
        let r := min 1 (dist q₀ (D.θ v, D.r v) / 2)
        refine ⟨r, lt_min zero_lt_one (half_pos hd_pos), min_le_left _ _, fun p hp1 hp2 ⟨hI, heq⟩ => ?_⟩
        have hp_in : p ∈ S_k := ⟨p.1 - (k : ℝ) * (2 * Real.pi), hI, Prod.ext (by ring) heq.symm⟩
        have hle : dist q₀ (D.θ v, D.r v) ≤ dist p (D.θ v, D.r v) := hmin hp_in
        have hdp : dist p (D.θ v, D.r v) ≤ r := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hp1 hp2
        linarith [min_le_right (1 : ℝ) (dist q₀ (D.θ v, D.r v) / 2)]
      choose rf hrf using hper_k
      obtain ⟨r, hr, hrle⟩ := exists_pos_le_all ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) rf (fun k _ => (hrf k).1)
      refine ⟨min 1 r, lt_min zero_lt_one hr, fun _ _ _ p hp1 hp2 ⟨k, hI, heq⟩ => ?_⟩
      have hkm := hk_range p k (le_trans hp1 (min_le_left _ _)) hI
      have hle' : min 1 r ≤ rf k := le_trans (min_le_right _ _) (hrle k hkm)
      exact (hrf k).2.2 p (le_trans hp1 hle') (le_trans hp2 hle') ⟨hI, heq⟩
    · exact ⟨1, zero_lt_one, fun h hiv hjv => absurd ⟨h, hiv, hjv⟩ hcond⟩
  choose rNon hrNon using hclosed_non
  obtain ⟨r₀, hr₀, hr₀_le⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n × Fin n)) rNon
    (fun ij _ => (hrNon ij).1)
  let δ_y := min (min (D.r v / 4) ((D.r v - ρ_lo) / 2)) (min δ_ang r₀)
  have hδ_y : 0 < δ_y :=
    lt_min (lt_min (by linarith [D.r_pos v]) (half_pos (sub_pos.mpr hρ_lo))) (lt_min hδ_ang hr₀)
  -- Step 3: Continuity of incident edges to pick δ_x ≤ δ_y
  have hR : ∀ u : Fin n, ∃ δ : ℝ, 0 < δ ∧
      ∀ (h : u < v) (α : ℝ), α ∈ Set.Icc (D.θ v) (D.θ v + δ) → |D.edgeR u v h α - D.r v| < δ_y := by
    intro u
    by_cases h : u < v
    · have hca := D.edgeR_cont u v h (D.θ v) ⟨le_rfl, by linarith [D.θ_pos u, D.θ_lt_two_pi v]⟩
      rw [Metric.continuousWithinAt_iff, D.edgeR_start u v h] at hca
      obtain ⟨δ, hδ, hnear⟩ := hca δ_y hδ_y
      let δ' := min (δ / 2) (2 * Real.pi - D.θ v)
      refine ⟨δ', lt_min (half_pos hδ) (sub_pos.mpr (D.θ_lt_two_pi v)), fun _ α hα => ?_⟩
      have hα_in : α ∈ Set.Icc (D.θ v) (D.θ u + 2 * Real.pi) :=
        ⟨hα.1, by linarith [hα.2, min_le_right (δ / 2) (2 * Real.pi - D.θ v), D.θ_pos u]⟩
      have hdist : dist α (D.θ v) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hα.1)]
        linarith [hα.2, min_le_left (δ / 2) (2 * Real.pi - D.θ v)]
      simpa [Real.dist_eq] using hnear hα_in hdist
    · exact ⟨1, zero_lt_one, fun h' => absurd h' h⟩
  have hL : ∀ u : Fin n, ∃ δ : ℝ, 0 < δ ∧
      ∀ (h : v < u) (α : ℝ), α ∈ Set.Icc (D.θ v - δ) (D.θ v) → |D.edgeR v u h (α + 2 * Real.pi) - D.r v| < δ_y := by
    intro u
    by_cases h : v < u
    · have hca := D.edgeR_cont v u h (D.θ v + 2 * Real.pi) ⟨by linarith [D.θ_pos v, D.θ_lt_two_pi u], le_rfl⟩
      rw [Metric.continuousWithinAt_iff, D.edgeR_end v u h] at hca
      obtain ⟨δ, hδ, hnear⟩ := hca δ_y hδ_y
      let δ' := min (δ / 2) (D.θ v)
      refine ⟨δ', lt_min (half_pos hδ) (D.θ_pos v), fun _ α hα => ?_⟩
      have hα_in : α + 2 * Real.pi ∈ Set.Icc (D.θ u) (D.θ v + 2 * Real.pi) :=
        ⟨by linarith [hα.1, min_le_right (δ / 2) (D.θ v), D.θ_lt_two_pi u], by linarith [hα.2]⟩
      have hdist : dist (α + 2 * Real.pi) (D.θ v + 2 * Real.pi) < δ := by
        rw [Real.dist_eq, show α + 2 * Real.pi - (D.θ v + 2 * Real.pi) = α - D.θ v by ring,
          abs_of_nonpos (sub_nonpos.mpr hα.2)]
        linarith [hα.1, min_le_left (δ / 2) (D.θ v)]
      simpa [Real.dist_eq] using hnear hα_in hdist
    · exact ⟨1, zero_lt_one, fun h' => absurd h' h⟩
  choose δR hδR using hR
  choose δL hδL using hL
  obtain ⟨dR, hdR, hdR_le⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n)) δR (fun u _ => (hδR u).1)
  obtain ⟨dL, hdL, hdL_le⟩ := exists_pos_le_all (Finset.univ : Finset (Fin n)) δL (fun u _ => (hδL u).1)
  let δ_x := min δ_y (min dR dL)
  have hδ_x : 0 < δ_x := lt_min hδ_y (lt_min hdR hdL)
  have hδ_x_le_ang : δ_x ≤ δ_ang := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_x_le_r0 : δ_x ≤ r₀ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ_y_le_r0 : δ_y ≤ r₀ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ_x, δ_y, hδ_x, hδ_y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_trans hδ_x_le_ang (le_trans (min_le_left _ _) (min_le_left _ _)))
      (half_lt_self (D.θ_pos v))
  · exact lt_of_le_of_lt (le_trans hδ_x_le_ang (le_trans (min_le_left _ _) (min_le_right _ _)))
      (half_lt_self (sub_pos.mpr (D.θ_lt_two_pi v)))
  · intro u huv
    exact lt_of_le_of_lt (le_trans hδ_x_le_ang (min_le_right _ _))
      (lt_of_lt_of_le (half_lt_self hδ_ang0) (hδ_ang0_le u (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩)))
  · exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith [D.r_pos v])
  · have : δ_y ≤ (D.r v - ρ_lo) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  · intro i j h hiv hjv p hp1 hp2
    exact (hrNon (i, j)).2 h hiv hjv p
      (le_trans hp1 (le_trans hδ_x_le_r0 (hr₀_le (i, j) (Finset.mem_univ _))))
      (le_trans hp2 (le_trans hδ_y_le_r0 (hr₀_le (i, j) (Finset.mem_univ _))))
  · intro u h α hα
    have hle' : δ_x ≤ δR u := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (hdR_le u (Finset.mem_univ _)))
    exact (hδR u).2 h α ⟨hα.1, by linarith [hα.2]⟩
  · intro u h α hα
    have hle' : δ_x ≤ δL u := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hdL_le u (Finset.mem_univ _)))
    exact (hδL u).2 h α ⟨by linarith [hα.1], hα.2⟩

/-- CCW unit-speed parametrization of one period `[0, 4]` of the rectangle boundary
    `∂([x₀ - dx, x₀ + dx] × [y₀ - dy, y₀ + dy])`, starting at `(x₀ + dx, y₀ - dy)`. -/
private noncomputable def boxParam0 (x₀ y₀ dx dy t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (x₀ + dx, (y₀ - dy) + t * (2 * dy))
  else if t ≤ 2 then ((x₀ + dx) - (t - 1) * (2 * dx), y₀ + dy)
  else if t ≤ 3 then (x₀ - dx, (y₀ + dy) - (t - 2) * (2 * dy))
  else ((x₀ - dx) + (t - 3) * (2 * dx), y₀ - dy)

/-- Two-period CCW parametrization on `[0, 8]` of the rectangle boundary. -/
private noncomputable def boxParam (x₀ y₀ dx dy t : ℝ) : ℝ × ℝ :=
  if t ≤ 4 then boxParam0 x₀ y₀ dx dy t else boxParam0 x₀ y₀ dx dy (t - 4)

private lemma boxParam0_continuousOn (x₀ y₀ dx dy : ℝ) :
    ContinuousOn (boxParam0 x₀ y₀ dx dy) (Set.Icc 0 4) := by
  have h1 : ContinuousOn (boxParam0 x₀ y₀ dx dy) (Set.Icc 0 1) := by
    refine ContinuousOn.congr (f := fun t => (x₀ + dx, (y₀ - dy) + t * (2 * dy))) ?_ ?_
    · exact ContinuousOn.prodMk continuousOn_const
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    · intro t ht; simp [boxParam0, ht.2]
  have h2 : ContinuousOn (boxParam0 x₀ y₀ dx dy) (Set.Icc 1 2) := by
    refine ContinuousOn.congr (f := fun t => ((x₀ + dx) - (t - 1) * (2 * dx), y₀ + dy)) ?_ ?_
    · exact ContinuousOn.prodMk
        (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
        continuousOn_const
    · intro t ht
      by_cases h : t ≤ 1
      · have he : t = 1 := le_antisymm h ht.1; subst he; simp only [boxParam0, le_rfl, ↓reduceIte]; ext <;> ring
      · simp [boxParam0, h, ht.2]
  have h3 : ContinuousOn (boxParam0 x₀ y₀ dx dy) (Set.Icc 2 3) := by
    refine ContinuousOn.congr (f := fun t => (x₀ - dx, (y₀ + dy) - (t - 2) * (2 * dy))) ?_ ?_
    · exact ContinuousOn.prodMk continuousOn_const
        (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
    · intro t ht
      have h1' : ¬ t ≤ 1 := by linarith [ht.1]
      by_cases h2' : t ≤ 2
      · have he : t = 2 := le_antisymm h2' ht.1; subst he; simp only [boxParam0, h1', le_rfl, ↓reduceIte]; ext <;> ring
      · simp [boxParam0, h1', h2', ht.2]
  have h4 : ContinuousOn (boxParam0 x₀ y₀ dx dy) (Set.Icc 3 4) := by
    refine ContinuousOn.congr (f := fun t => ((x₀ - dx) + (t - 3) * (2 * dx), y₀ - dy)) ?_ ?_
    · exact ContinuousOn.prodMk
        (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
        continuousOn_const
    · intro t ht
      have h1' : ¬ t ≤ 1 := by linarith [ht.1]
      have h2' : ¬ t ≤ 2 := by linarith [ht.1]
      by_cases h3' : t ≤ 3
      · have he : t = 3 := le_antisymm h3' ht.1; subst he; simp only [boxParam0, h1', h2', le_rfl, ↓reduceIte]; ext <;> ring
      · simp [boxParam0, h1', h2', h3']
  have h12 : ContinuousOn (boxParam0 x₀ y₀ dx dy) (Set.Icc 0 2) := by
    have hu : Set.Icc (0 : ℝ) 2 = Set.Icc 0 1 ∪ Set.Icc 1 2 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hu]; exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have h34 : ContinuousOn (boxParam0 x₀ y₀ dx dy) (Set.Icc 2 4) := by
    have hu : Set.Icc (2 : ℝ) 4 = Set.Icc 2 3 ∪ Set.Icc 3 4 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hu]; exact h3.union_of_isClosed h4 isClosed_Icc isClosed_Icc
  have hu : Set.Icc (0 : ℝ) 4 = Set.Icc 0 2 ∪ Set.Icc 2 4 :=
    (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hu]; exact h12.union_of_isClosed h34 isClosed_Icc isClosed_Icc

private lemma boxParam_continuousOn (x₀ y₀ dx dy : ℝ) :
    ContinuousOn (boxParam x₀ y₀ dx dy) (Set.Icc 0 8) := by
  have hA : ContinuousOn (boxParam x₀ y₀ dx dy) (Set.Icc 0 4) :=
    (boxParam0_continuousOn x₀ y₀ dx dy).congr (fun t ht => by simp [boxParam, ht.2])
  have hB : ContinuousOn (boxParam x₀ y₀ dx dy) (Set.Icc 4 8) := by
    refine ContinuousOn.congr (f := fun t => boxParam0 x₀ y₀ dx dy (t - 4)) ?_ ?_
    · exact (boxParam0_continuousOn x₀ y₀ dx dy).comp (continuousOn_id.sub continuousOn_const)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · intro t ht
      by_cases h4 : t ≤ 4
      · have he : t = 4 := le_antisymm h4 ht.1; subst he
        have h41 : ¬ (4 : ℝ) ≤ 1 := by norm_num
        have h42 : ¬ (4 : ℝ) ≤ 2 := by norm_num
        have h43 : ¬ (4 : ℝ) ≤ 3 := by norm_num
        simp only [boxParam, le_rfl, ↓reduceIte, sub_self, boxParam0, h41, h42, h43, zero_le_one]
        exact Prod.ext (by ring) (by ring)
      · simp [boxParam, h4]
  have hu : Set.Icc (0 : ℝ) 8 = Set.Icc 0 4 ∪ Set.Icc 4 8 :=
    (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hu]; exact hA.union_of_isClosed hB isClosed_Icc isClosed_Icc

private lemma boxParam_periodic (x₀ y₀ dx dy : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) :
    boxParam x₀ y₀ dx dy (t + 4) = boxParam x₀ y₀ dx dy t := by
  by_cases h0 : t = 0
  · subst h0
    have h04 : (0 : ℝ) ≤ 4 := by norm_num
    have h41 : ¬ (4 : ℝ) ≤ 1 := by norm_num
    have h42 : ¬ (4 : ℝ) ≤ 2 := by norm_num
    have h43 : ¬ (4 : ℝ) ≤ 3 := by norm_num
    simp only [boxParam, zero_add, le_rfl, h04, ↓reduceIte, boxParam0, h41, h42, h43, zero_le_one]
    exact Prod.ext (by ring) (by ring)
  · have hgt : 4 < t + 4 := by linarith [lt_of_le_of_ne ht.1 (Ne.symm h0)]
    simp [boxParam, ht.2, not_le.mpr hgt]

private lemma boxParam_mem_box {x₀ y₀ dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 8) :
    |(boxParam x₀ y₀ dx dy t).1 - x₀| ≤ dx ∧ |(boxParam x₀ y₀ dx dy t).2 - y₀| ≤ dy := by
  have h0 : ∀ u ∈ Set.Icc (0 : ℝ) 4,
      |(boxParam0 x₀ y₀ dx dy u).1 - x₀| ≤ dx ∧ |(boxParam0 x₀ y₀ dx dy u).2 - y₀| ≤ dy := by
    intro u hu
    unfold boxParam0
    split_ifs with h1 h2 h3
    · exact ⟨by simp [abs_of_pos hdx], abs_le.mpr ⟨by nlinarith [hu.1], by nlinarith [h1]⟩⟩
    · exact ⟨abs_le.mpr ⟨by nlinarith [h2], by nlinarith [not_le.mp h1]⟩, by simp [abs_of_pos hdy]⟩
    · exact ⟨by simp [abs_of_pos hdx], abs_le.mpr ⟨by nlinarith [h3], by nlinarith [not_le.mp h2]⟩⟩
    · exact ⟨abs_le.mpr ⟨by nlinarith [not_le.mp h3], by nlinarith [hu.2]⟩, by simp [abs_of_pos hdy]⟩
  unfold boxParam
  split_ifs with h4
  · exact h0 t ⟨ht.1, h4⟩
  · exact h0 (t - 4) ⟨by linarith [not_le.mp h4], by linarith [ht.2]⟩

private lemma boxParam_surj_bdry {x₀ y₀ dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {p : ℝ × ℝ} (hx : |p.1 - x₀| ≤ dx) (hy : |p.2 - y₀| ≤ dy)
    (hbd : |p.1 - x₀| = dx ∨ |p.2 - y₀| = dy) :
    ∃ s₀ ∈ Set.Ico (0 : ℝ) 4, boxParam x₀ y₀ dx dy s₀ = p := by
  have hx1 := (abs_le.mp hx).1; have hx2 := (abs_le.mp hx).2
  have hy1 := (abs_le.mp hy).1; have hy2 := (abs_le.mp hy).2
  by_cases hR : p.1 = x₀ + dx
  · let s := (p.2 - (y₀ - dy)) / (2 * dy)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
    have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    refine ⟨s, ⟨hs0, by linarith⟩, ?_⟩
    simp only [boxParam, show s ≤ 4 by linarith, ↓reduceIte, boxParam0, hs1]
    exact Prod.ext hR.symm (by dsimp only [s]; field_simp [ne_of_gt hdy]; ring)
  · by_cases hT : p.2 = y₀ + dy
    · let s := 1 + ((x₀ + dx) - p.1) / (2 * dx)
      have hgt1 : 1 < s := by
        have hpos : 0 < (x₀ + dx) - p.1 := by
          have : p.1 < x₀ + dx := lt_of_le_of_ne (by linarith) hR; linarith
        have := div_pos hpos (show 0 < 2 * dx by positivity); linarith
      have hle2 : s ≤ 2 := by
        have := (div_le_one (show 0 < 2 * dx by positivity)).mpr (show (x₀ + dx) - p.1 ≤ 2 * dx by linarith)
        linarith
      refine ⟨s, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [boxParam, show s ≤ 4 by linarith, ↓reduceIte, boxParam0, not_le.mpr hgt1, hle2]
      exact Prod.ext (by dsimp only [s]; field_simp [ne_of_gt hdx]; ring) hT.symm
    · by_cases hL : p.1 = x₀ - dx
      · let s := 2 + ((y₀ + dy) - p.2) / (2 * dy)
        have hgt2 : 2 < s := by
          have hpos : 0 < (y₀ + dy) - p.2 := by
            have : p.2 < y₀ + dy := lt_of_le_of_ne (by linarith) hT; linarith
          have := div_pos hpos (show 0 < 2 * dy by positivity); linarith
        have hle3 : s ≤ 3 := by
          have := (div_le_one (show 0 < 2 * dy by positivity)).mpr (show (y₀ + dy) - p.2 ≤ 2 * dy by linarith)
          linarith
        refine ⟨s, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [boxParam, show s ≤ 4 by linarith, ↓reduceIte, boxParam0,
          show ¬ s ≤ 1 by linarith, not_le.mpr hgt2, hle3]
        exact Prod.ext hL.symm (by dsimp only [s]; field_simp [ne_of_gt hdy]; ring)
      · have hB : p.2 = y₀ - dy := by
          rcases hbd with h | h
          · rcases eq_or_eq_neg_of_abs_eq h with h1 | h1
            · exact absurd (by linarith) hR
            · exact absurd (by linarith) hL
          · rcases eq_or_eq_neg_of_abs_eq h with h1 | h1
            · exact absurd (by linarith) hT
            · linarith
        let s := 3 + (p.1 - (x₀ - dx)) / (2 * dx)
        have hgt3 : 3 < s := by
          have hpos : 0 < p.1 - (x₀ - dx) := by
            have : x₀ - dx < p.1 := lt_of_le_of_ne (by linarith) (Ne.symm hL); linarith
          have := div_pos hpos (show 0 < 2 * dx by positivity); linarith
        have hlt4 : s < 4 := by
          have hlt : p.1 - (x₀ - dx) < 2 * dx := by
            have : p.1 < x₀ + dx := lt_of_le_of_ne (by linarith) hR; linarith
          have := (div_lt_one (show 0 < 2 * dx by positivity)).mpr hlt
          linarith
        refine ⟨s, ⟨by linarith, hlt4⟩, ?_⟩
        simp only [boxParam, show s ≤ 4 by linarith, ↓reduceIte, boxParam0,
          show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith, not_le.mpr hgt3]
        exact Prod.ext (by dsimp only [s]; field_simp [ne_of_gt hdx]; ring) hB.symm

/-- Step C of middle-spoke exclusion: walking CCW along the box boundary from `s₀` to `s₀ + pos b`
    crosses `s(v, a)` once and avoids `s(v, c)` and `s(a, c)`, flipping `edgeSetAboveParity` on
    `T = {s(v, a), s(v, c), s(a, c)}` from `true` to `false`. -/
private lemma PolarGTDrawing.bp_parity_flip_across_spoke {n : ℕ} (D : PolarGTDrawing n)
    {v a b c : Fin n} (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hac : a ≠ c)
    {δ_x δ_y : ℝ} (hδ_x : 0 < δ_x) (hδ_y : 0 < δ_y)
    (hδx_lo : δ_x < D.θ v) (hδx_hi : δ_x < 2 * Real.pi - D.θ v)
    (hbox_non : ∀ (i j : Fin n) (h : i < j), i ≠ v → j ≠ v →
      ∀ p : ℝ × ℝ, |p.1 - D.θ v| ≤ δ_x → |p.2 - D.r v| ≤ δ_y → ¬ D.OnEdge i j h p)
    {s₀ : ℝ} (hs₀_in : s₀ ∈ Set.Ico (0 : ℝ) 4)
    {s : Fin n → ℝ}
    (hs_lt : ∀ (u : Fin n) (h : u < v), s u ∈ Set.Ioo (0 : ℝ) 1 ∧
      boxParam (D.θ v) (D.r v) δ_x δ_y (s u) = (D.θ v + δ_x, D.edgeR u v h (D.θ v + δ_x)))
    (hs_gt : ∀ (u : Fin n) (h : v < u), s u ∈ Set.Ioo (2 : ℝ) 3 ∧
      boxParam (D.θ v) (D.r v) δ_x δ_y (s u) = (D.θ v - δ_x, D.edgeR v u h (D.θ v - δ_x + 2 * Real.pi)))
    (hs_range : ∀ u : Fin n, u ≠ v → 0 < s u ∧ s u < 4)
    (hbp_on_inc : ∀ (u : Fin n), u ≠ v → ∀ t ∈ Set.Icc (0 : ℝ) 8,
      D.OnEdgeSet ({s(v, u)} : Finset (Sym2 (Fin n))) (boxParam (D.θ v) (D.r v) δ_x δ_y t) →
        t = s u ∨ t = s u + 4)
    (hs₀_ne : ∀ u : Fin n, u ≠ v → s₀ ≠ s u)
    (hpos_ab : (if s₀ < s a then s a - s₀ else s a - s₀ + 4) <
               (if s₀ < s b then s b - s₀ else s b - s₀ + 4))
    (hpos_bc : (if s₀ < s b then s b - s₀ else s b - s₀ + 4) <
               (if s₀ < s c then s c - s₀ else s c - s₀ + 4))
    (hpar_s0 : D.edgeSetAboveParity ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n)))
      (boxParam (D.θ v) (D.r v) δ_x δ_y s₀) = true) :
    D.edgeSetAboveParity ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n)))
      (boxParam (D.θ v) (D.r v) δ_x δ_y (s b)) = false := by
  let x₀ := D.θ v; let y₀ := D.r v
  let bp : ℝ → ℝ × ℝ := boxParam x₀ y₀ δ_x δ_y
  let pos : Fin n → ℝ := fun u => if s₀ < s u then s u - s₀ else s u - s₀ + 4
  let T : Finset (Sym2 (Fin n)) := {s(v, a), s(v, c), s(a, c)}
  have hT_euler : ∀ u : Fin n, Even (edgeDegree T u) := triangle_eulerian_unordered hva hvc hac
  have hpos_range : ∀ u : Fin n, u ≠ v → 0 < pos u ∧ pos u < 4 := by
    intro u huv
    obtain ⟨hs_lo, hs_hi⟩ := hs_range u huv
    have hne := hs₀_ne u huv
    dsimp only [pos]; split_ifs with hlt
    · exact ⟨by linarith, by linarith [hs₀_in.1]⟩
    · have hgt : s u < s₀ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      exact ⟨by linarith [hs₀_in.2], by linarith⟩
  have hbp_pos : ∀ u : Fin n, u ≠ v → bp (s₀ + pos u) = bp (s u) := by
    intro u huv
    dsimp only [pos]; split_ifs with hlt
    · have h1 : s₀ + (s u - s₀) = s u := by ring
      rw [h1]
    · have h1 : s₀ + (s u - s₀ + 4) = s u + 4 := by ring
      rw [h1]; exact boxParam_periodic x₀ y₀ δ_x δ_y ⟨le_of_lt (hs_range u huv).1, le_of_lt (hs_range u huv).2⟩
  obtain ⟨hpa_lo, _⟩ := hpos_range a hva.symm
  obtain ⟨_, hpb_hi⟩ := hpos_range b hvb.symm
  have hbp_av_T : ∀ t ∈ Set.Icc s₀ (s₀ + pos b), t ≠ s₀ + pos a → ¬ D.OnEdgeSet T (bp t) := by
    intro t ht hne_a ⟨i, j, hij, hmem, hon⟩
    have ht8 : t ∈ Set.Icc (0 : ℝ) 8 := ⟨by linarith [ht.1, hs₀_in.1], by linarith [ht.2, hs₀_in.2]⟩
    have hbox := boxParam_mem_box (x₀ := x₀) (y₀ := y₀) hδ_x hδ_y ht8
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hhit := hbp_on_inc a hva.symm t ht8 ⟨i, j, hij, by simp [h], hon⟩
      have ht1 := ht.1; have ht2 := ht.2
      dsimp only [pos] at hne_a
      rcases hhit with rfl | rfl
      · split_ifs at hne_a
        · exact hne_a (by ring)
        · exact hs₀_ne a hva.symm (by linarith)
      · split_ifs at hne_a
        · linarith [hpb_hi]
        · exact hne_a (by ring)
    · have hhit := hbp_on_inc c hvc.symm t ht8 ⟨i, j, hij, by simp [h], hon⟩
      have ht1 := ht.1; have ht2 := ht.2
      have htc : t < s₀ + pos c := by linarith
      dsimp only [pos] at htc
      rcases hhit with rfl | rfl
      · split_ifs at htc
        · linarith
        · exact hs₀_ne c hvc.symm (by linarith)
      · split_ifs at htc
        · linarith [hpb_hi]
        · linarith
    · have hni : i ≠ v := by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hva.symm; exact hvc.symm]
      have hnj : j ≠ v := by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvc.symm; exact hva.symm]
      exact hbox_non i j hij hni hnj (bp t) hbox.1 hbox.2 hon
  have hwall_gap : ∃ d_w : ℝ, 0 < d_w ∧
      ((a < v ∧ s a - d_w ∈ Set.Ioo (0 : ℝ) 1 ∧ s a + d_w ∈ Set.Ioo (0 : ℝ) 1) ∨
       (v < a ∧ s a - d_w ∈ Set.Ioo (2 : ℝ) 3 ∧ s a + d_w ∈ Set.Ioo (2 : ℝ) 3)) := by
    rcases lt_or_gt_of_ne hva.symm with hlt | hgt
    · obtain ⟨h1, h2⟩ := (hs_lt a hlt).1
      let d := min (s a / 2) ((1 - s a) / 2)
      have hd_pos : 0 < d := lt_min (half_pos h1) (half_pos (sub_pos.mpr h2))
      have hd1 : d ≤ s a / 2 := min_le_left _ _
      have hd2 : d ≤ (1 - s a) / 2 := min_le_right _ _
      exact ⟨d, hd_pos, Or.inl ⟨hlt, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    · obtain ⟨h1, h2⟩ := (hs_gt a hgt).1
      let d := min ((s a - 2) / 2) ((3 - s a) / 2)
      have hd_pos : 0 < d := lt_min (half_pos (sub_pos.mpr h1)) (half_pos (sub_pos.mpr h2))
      have hd1 : d ≤ (s a - 2) / 2 := min_le_left _ _
      have hd2 : d ≤ (3 - s a) / 2 := min_le_right _ _
      exact ⟨d, hd_pos, Or.inr ⟨hgt, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  rcases hwall_gap with ⟨d_w, hd_w, hwall⟩
  let ε_a := min (min (d_w / 2) (pos a / 2)) ((pos b - pos a) / 2)
  have hε_a : 0 < ε_a := lt_min (lt_min (half_pos hd_w) (half_pos hpa_lo)) (half_pos (sub_pos.mpr hpos_ab))
  have hε_dw : ε_a < d_w := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hd_w)
  have hε_pa : ε_a < pos a := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hpa_lo)
  have hε_pab : ε_a < pos b - pos a := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hpos_ab))
  have hc1 : D.edgeSetAboveParity T (bp (s₀ + pos a - ε_a)) = D.edgeSetAboveParity T (bp s₀) := by
    let η₁ : ℝ → ℝ × ℝ := fun u => bp ((1 - u) * s₀ + u * (s₀ + pos a - ε_a))
    have hlin : ContinuousOn (fun u : ℝ => (1 - u) * s₀ + u * (s₀ + pos a - ε_a)) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hres := D.eulerian_aboveParity_path_const T hT_euler
      ((boxParam_continuousOn x₀ y₀ δ_x δ_y).comp hlin (fun u hu =>
        ⟨by nlinarith [hu.1, hu.2, hs₀_in.1], by nlinarith [hu.1, hu.2, hs₀_in.2, hpb_hi]⟩))
      (fun u hu => hbp_av_T _ ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
        (ne_of_lt (by nlinarith [hu.1, hu.2])))
      1 ⟨zero_le_one, le_rfl⟩
    simpa [η₁] using hres
  have hc2 : D.edgeSetAboveParity T (bp (s₀ + pos b)) = D.edgeSetAboveParity T (bp (s₀ + pos a + ε_a)) := by
    let η₂ : ℝ → ℝ × ℝ := fun u => bp ((1 - u) * (s₀ + pos a + ε_a) + u * (s₀ + pos b))
    have hlin : ContinuousOn (fun u : ℝ => (1 - u) * (s₀ + pos a + ε_a) + u * (s₀ + pos b)) (Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
    have hres := D.eulerian_aboveParity_path_const T hT_euler
      ((boxParam_continuousOn x₀ y₀ δ_x δ_y).comp hlin (fun u hu =>
        ⟨by nlinarith [hu.1, hu.2, hs₀_in.1], by nlinarith [hu.1, hu.2, hs₀_in.2, hpb_hi]⟩))
      (fun u hu => hbp_av_T _ ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
        (ne_of_gt (by nlinarith [hu.1, hu.2])))
      1 ⟨zero_le_one, le_rfl⟩
    simpa [η₂] using hres
  have hflip : D.edgeSetAboveParity T (bp (s₀ + pos a - ε_a)) ≠
      D.edgeSetAboveParity T (bp (s₀ + pos a + ε_a)) := by
    have hshift_eq : ∀ δ' : ℝ, |δ'| ≤ ε_a → bp (s₀ + pos a + δ') = bp (s a + δ') := by
      intro δ' hδ'
      have h1 := (abs_le.mp hδ').1; have h2 := (abs_le.mp hδ').2
      have hsa_in : s a + δ' ∈ Set.Icc (0 : ℝ) 4 := by
        rcases hwall with ⟨_, ⟨l1, l2⟩, ⟨r1, r2⟩⟩ | ⟨_, ⟨l1, l2⟩, ⟨r1, r2⟩⟩ <;>
          exact ⟨by linarith, by linarith⟩
      dsimp only [pos]; split_ifs with hlt
      · have h3 : s₀ + (s a - s₀) + δ' = s a + δ' := by ring
        rw [h3]
      · have h3 : s₀ + (s a - s₀ + 4) + δ' = (s a + δ') + 4 := by ring
        rw [h3]; exact boxParam_periodic x₀ y₀ δ_x δ_y hsa_in
    rw [show s₀ + pos a - ε_a = s₀ + pos a + (-ε_a) by ring,
      hshift_eq (-ε_a) (by rw [abs_neg, abs_of_pos hε_a]),
      hshift_eq ε_a (by rw [abs_of_pos hε_a])]
    rcases hwall with ⟨hav, ⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩ | ⟨hva', ⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩
    · have hbp_m : bp (s a + (-ε_a)) = (x₀ + δ_x, (y₀ - δ_y) + (s a - ε_a) * (2 * δ_y)) := by
        simp only [bp, boxParam, show s a + (-ε_a) ≤ 4 by linarith, ↓reduceIte, boxParam0,
          show s a + (-ε_a) ≤ 1 by linarith]; ring_nf
      have hbp_p : bp (s a + ε_a) = (x₀ + δ_x, (y₀ - δ_y) + (s a + ε_a) * (2 * δ_y)) := by
        simp only [bp, boxParam, show s a + ε_a ≤ 4 by linarith, ↓reduceIte, boxParam0,
          show s a + ε_a ≤ 1 by linarith]
      rw [hbp_m, hbp_p]
      have hval_a : (y₀ - δ_y) + s a * (2 * δ_y) = D.edgeR a v hav (x₀ + δ_x) := by
        have h4 : s a ≤ 4 := by linarith [(hs_lt a hav).1.2]
        have h1 : s a ≤ 1 := le_of_lt (hs_lt a hav).1.2
        have h2 := congrArg Prod.snd (hs_lt a hav).2
        simp only [boxParam, h4, ↓reduceIte, boxParam0, h1] at h2
        exact h2
      have hnot_a : ¬ x₀ + δ_x ≤ D.θ a := not_le.mpr (by linarith [D.θ_strictMono hav])
      have hrad_a : D.radAt a v hav (x₀ + δ_x) = D.edgeR a v hav (x₀ + δ_x) := by
        simp [PolarGTDrawing.radAt, hnot_a]
      apply D.aboveParity_flip_vertical T hav (by rw [Sym2.eq_swap]; simp [T])
        ⟨by linarith [D.θ_pos v], by linarith⟩ (Or.inr (by linarith))
        (by rw [hrad_a, ← hval_a]; nlinarith) (by rw [hrad_a, ← hval_a]; nlinarith)
      intro p q hpq hmem hne_pair hact
      by_contra hnot_out; push Not at hnot_out
      let ρ_hit := D.radAt p q hpq (x₀ + δ_x)
      let δ' := (ρ_hit - D.edgeR a v hav (x₀ + δ_x)) / (2 * δ_y)
      have hδ'_le : |δ'| ≤ ε_a := by
        rw [abs_le]; constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith [hnot_out.1, hval_a]
        · rw [div_le_iff₀ (by positivity)]; nlinarith [hnot_out.2, hval_a]
      have hbp_hit : bp (s₀ + pos a + δ') = (x₀ + δ_x, ρ_hit) := by
        rw [hshift_eq δ' hδ'_le]
        simp only [bp, boxParam, show s a + δ' ≤ 4 by linarith [(abs_le.mp hδ'_le).2], ↓reduceIte,
          boxParam0, show s a + δ' ≤ 1 by linarith [(abs_le.mp hδ'_le).2]]
        refine Prod.ext rfl ?_
        have : (y₀ - δ_y) + (s a + δ') * (2 * δ_y) = ((y₀ - δ_y) + s a * (2 * δ_y)) + δ' * (2 * δ_y) := by ring
        rw [this, hval_a]; dsimp [δ']; field_simp [ne_of_gt hδ_y]; ring
      have hon_hit : D.OnEdge p q hpq (bp (s₀ + pos a + δ')) := by
        rw [hbp_hit, D.onEdge_iff_wrap hpq, wrapAngle_eq_self ⟨by linarith [D.θ_pos v], by linarith⟩]
        exact ⟨hact.imp le_of_lt id, rfl⟩
      by_cases hδ0 : δ' = 0
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (lt_trans hpq hav) (lt_irrefl _)
          · exact hne_pair rfl
        · have hhit := hbp_on_inc c hvc.symm (s₀ + pos a) ⟨by linarith [hs₀_in.1], by linarith [hs₀_in.2, hpb_hi]⟩
            ⟨p, q, hpq, by simp [h], by simpa [hδ0] using hon_hit⟩
          have hne_ac : s₀ + pos a ≠ s c ∧ s₀ + pos a ≠ s c + 4 := by
            have hlt_c : pos a < pos c := lt_trans hpos_ab hpos_bc
            dsimp only [pos] at hlt_c ⊢
            constructor
            · split_ifs at hlt_c ⊢ <;> linarith [hs₀_in.1, hs₀_in.2, (hs_range c hvc.symm).1, (hs_range c hvc.symm).2, (hs_range a hva.symm).1, (hs_range a hva.symm).2]
            · split_ifs at hlt_c ⊢ <;> linarith [hs₀_in.1, hs₀_in.2, (hs_range c hvc.symm).1, (hs_range c hvc.symm).2, (hs_range a hva.symm).1, (hs_range a hva.symm).2]
          rcases hhit with h' | h' <;> [exact hne_ac.1 h'; exact hne_ac.2 h']
        · have hni : p ≠ v := by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hva.symm; exact hvc.symm]
          have hnj : q ≠ v := by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvc.symm; exact hva.symm]
          have hbx := boxParam_mem_box (x₀ := x₀) (y₀ := y₀) hδ_x hδ_y (show s₀ + pos a + δ' ∈ Set.Icc (0 : ℝ) 8 from
            ⟨by linarith [hs₀_in.1, (abs_le.mp hδ'_le).1, hε_pa], by linarith [hs₀_in.2, hpb_hi, (abs_le.mp hδ'_le).2, hε_pab]⟩)
          exact hbox_non p q hpq hni hnj _ hbx.1 hbx.2 hon_hit
      · exact hbp_av_T (s₀ + pos a + δ')
          ⟨by linarith [(abs_le.mp hδ'_le).1, hε_pa], by linarith [(abs_le.mp hδ'_le).2, hε_pab]⟩
          (fun h' => hδ0 (by linarith)) ⟨p, q, hpq, hmem, hon_hit⟩
    · have hbp_m : bp (s a + (-ε_a)) = (x₀ - δ_x, (y₀ + δ_y) - (s a - ε_a - 2) * (2 * δ_y)) := by
        simp only [bp, boxParam, show s a + (-ε_a) ≤ 4 by linarith, ↓reduceIte, boxParam0,
          show ¬ s a + (-ε_a) ≤ 1 by linarith, show ¬ s a + (-ε_a) ≤ 2 by linarith,
          show s a + (-ε_a) ≤ 3 by linarith]; ring_nf
      have hbp_p : bp (s a + ε_a) = (x₀ - δ_x, (y₀ + δ_y) - (s a + ε_a - 2) * (2 * δ_y)) := by
        simp only [bp, boxParam, show s a + ε_a ≤ 4 by linarith, ↓reduceIte, boxParam0,
          show ¬ s a + ε_a ≤ 1 by linarith, show ¬ s a + ε_a ≤ 2 by linarith,
          show s a + ε_a ≤ 3 by linarith]
      rw [hbp_m, hbp_p]
      have hval_a : (y₀ + δ_y) - (s a - 2) * (2 * δ_y) = D.edgeR v a hva' (x₀ - δ_x + 2 * Real.pi) := by
        have h4 : s a ≤ 4 := by linarith [(hs_gt a hva').1.2]
        have h1 : ¬ s a ≤ 1 := by linarith [(hs_gt a hva').1.1]
        have h2 : ¬ s a ≤ 2 := not_le.mpr (hs_gt a hva').1.1
        have h3 : s a ≤ 3 := le_of_lt (hs_gt a hva').1.2
        have h5 := congrArg Prod.snd (hs_gt a hva').2
        simp only [boxParam, h4, ↓reduceIte, boxParam0, h1, h2, h3] at h5
        exact h5
      have hrad_a : D.radAt v a hva' (x₀ - δ_x) = D.edgeR v a hva' (x₀ - δ_x + 2 * Real.pi) := by
        simp [PolarGTDrawing.radAt, show x₀ - δ_x ≤ D.θ v by linarith]
      symm
      apply D.aboveParity_flip_vertical T hva' (by simp [T])
        ⟨by linarith, by linarith [D.θ_lt_two_pi v]⟩ (Or.inl (by linarith))
        (by rw [hrad_a, ← hval_a]; nlinarith) (by rw [hrad_a, ← hval_a]; nlinarith)
      intro p q hpq hmem hne_pair hact
      by_contra hnot_out; push Not at hnot_out
      let ρ_hit := D.radAt p q hpq (x₀ - δ_x)
      let δ' := (D.edgeR v a hva' (x₀ - δ_x + 2 * Real.pi) - ρ_hit) / (2 * δ_y)
      have hδ'_le : |δ'| ≤ ε_a := by
        rw [abs_le]; constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith [hnot_out.2, hval_a]
        · rw [div_le_iff₀ (by positivity)]; nlinarith [hnot_out.1, hval_a]
      have hbp_hit : bp (s₀ + pos a + δ') = (x₀ - δ_x, ρ_hit) := by
        rw [hshift_eq δ' hδ'_le]
        simp only [bp, boxParam, show s a + δ' ≤ 4 by linarith [(abs_le.mp hδ'_le).2], ↓reduceIte,
          boxParam0, show ¬ s a + δ' ≤ 1 by linarith [(abs_le.mp hδ'_le).1],
          show ¬ s a + δ' ≤ 2 by linarith [(abs_le.mp hδ'_le).1],
          show s a + δ' ≤ 3 by linarith [(abs_le.mp hδ'_le).2]]
        refine Prod.ext rfl ?_
        have : (y₀ + δ_y) - (s a + δ' - 2) * (2 * δ_y) = ((y₀ + δ_y) - (s a - 2) * (2 * δ_y)) - δ' * (2 * δ_y) := by ring
        rw [this, hval_a]; dsimp [δ']; field_simp [ne_of_gt hδ_y]; ring
      have hon_hit : D.OnEdge p q hpq (bp (s₀ + pos a + δ')) := by
        rw [hbp_hit, D.onEdge_iff_wrap hpq, wrapAngle_eq_self ⟨by linarith, by linarith [D.θ_lt_two_pi v]⟩]
        exact ⟨hact.imp le_of_lt id, rfl⟩
      by_cases hδ0 : δ' = 0
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne_pair rfl
          · exact absurd (lt_trans hpq hva') (lt_irrefl _)
        · have hhit := hbp_on_inc c hvc.symm (s₀ + pos a) ⟨by linarith [hs₀_in.1], by linarith [hs₀_in.2, hpb_hi]⟩
            ⟨p, q, hpq, by simp [h], by simpa [hδ0] using hon_hit⟩
          have hne_ac : s₀ + pos a ≠ s c ∧ s₀ + pos a ≠ s c + 4 := by
            have hlt_c : pos a < pos c := lt_trans hpos_ab hpos_bc
            dsimp only [pos] at hlt_c ⊢
            constructor
            · split_ifs at hlt_c ⊢ <;> linarith [hs₀_in.1, hs₀_in.2, (hs_range c hvc.symm).1, (hs_range c hvc.symm).2, (hs_range a hva.symm).1, (hs_range a hva.symm).2]
            · split_ifs at hlt_c ⊢ <;> linarith [hs₀_in.1, hs₀_in.2, (hs_range c hvc.symm).1, (hs_range c hvc.symm).2, (hs_range a hva.symm).1, (hs_range a hva.symm).2]
          rcases hhit with h' | h' <;> [exact hne_ac.1 h'; exact hne_ac.2 h']
        · have hni : p ≠ v := by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hva.symm; exact hvc.symm]
          have hnj : q ≠ v := by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvc.symm; exact hva.symm]
          have hbx := boxParam_mem_box (x₀ := x₀) (y₀ := y₀) hδ_x hδ_y (show s₀ + pos a + δ' ∈ Set.Icc (0 : ℝ) 8 from
            ⟨by linarith [hs₀_in.1, (abs_le.mp hδ'_le).1, hε_pa], by linarith [hs₀_in.2, hpb_hi, (abs_le.mp hδ'_le).2, hε_pab]⟩)
          exact hbox_non p q hpq hni hnj _ hbx.1 hbx.2 hon_hit
      · exact hbp_av_T (s₀ + pos a + δ')
          ⟨by linarith [(abs_le.mp hδ'_le).1, hε_pa], by linarith [(abs_le.mp hδ'_le).2, hε_pab]⟩
          (fun h' => hδ0 (by linarith)) ⟨p, q, hpq, hmem, hon_hit⟩
  change D.edgeSetAboveParity T (bp (s b)) = false
  rw [← hbp_pos b hvb.symm, hc2]
  rw [hc1, hpar_s0] at hflip
  cases h : D.edgeSetAboveParity T (bp (s₀ + pos a + ε_a))
  · rfl
  · exact absurd h.symm hflip

/-- Step D of middle-spoke exclusion: following the crossing edge `s(v, b)` from the box boundary
    to `(D.θ b, D.r b)` crosses `s(a, c)` once, flipping `edgeSetAboveParity` on
    `T = {s(v, a), s(v, c), s(a, c)}` from `false` to `true`. -/
private lemma PolarGTDrawing.edge_vb_parity_flip_origin {n : ℕ} (D : PolarGTDrawing n)
    {v a b c : Fin n} (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {δ_x δ_y : ℝ} (hδ_x : 0 < δ_x)
    (hbox_non : ∀ (i j : Fin n) (h : i < j), i ≠ v → j ≠ v →
      ∀ p : ℝ × ℝ, |p.1 - D.θ v| ≤ δ_x → |p.2 - D.r v| ≤ δ_y → ¬ D.OnEdge i j h p)
    (hbox_R : ∀ (u : Fin n) (h : u < v) (α : ℝ), α ∈ Set.Icc (D.θ v) (D.θ v + δ_x) →
      |D.edgeR u v h α - D.r v| < δ_y)
    (hbox_L : ∀ (u : Fin n) (h : v < u) (α : ℝ), α ∈ Set.Icc (D.θ v - δ_x) (D.θ v) →
      |D.edgeR v u h (α + 2 * Real.pi) - D.r v| < δ_y)
    {s : Fin n → ℝ}
    (hs_lt : ∀ (u : Fin n) (h : u < v), s u ∈ Set.Ioo (0 : ℝ) 1 ∧
      boxParam (D.θ v) (D.r v) δ_x δ_y (s u) = (D.θ v + δ_x, D.edgeR u v h (D.θ v + δ_x)))
    (hs_gt : ∀ (u : Fin n) (h : v < u), s u ∈ Set.Ioo (2 : ℝ) 3 ∧
      boxParam (D.θ v) (D.r v) δ_x δ_y (s u) = (D.θ v - δ_x, D.edgeR v u h (D.θ v - δ_x + 2 * Real.pi)))
    (hcr : D.crossSystem.crosses s(v, b) s(a, c))
    (hpar_pb : D.edgeSetAboveParity ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n)))
      (boxParam (D.θ v) (D.r v) δ_x δ_y (s b)) = false) :
    D.edgeSetAboveParity ({s(v, a), s(v, c), s(a, c)} : Finset (Sym2 (Fin n))) (D.θ b, D.r b) = true := by
  let x₀ := D.θ v; let y₀ := D.r v
  let bp : ℝ → ℝ × ℝ := boxParam x₀ y₀ δ_x δ_y
  let T : Finset (Sym2 (Fin n)) := {s(v, a), s(v, c), s(a, c)}
  have hT_euler : ∀ u : Fin n, Even (edgeDegree T u) := triangle_eulerian_unordered hva hvc hac
  obtain ⟨ε_b, hε_b, hnear_b⟩ :=
    D.eulerian_aboveParity_locally_const_at T hT_euler (D.θ b, D.r b)
      (D.vertex_not_on_triangle_edges hvb.symm hab.symm hbc)
  have hord_ac : ∃ i₂ j₂ : Fin n, i₂ < j₂ ∧ s(i₂, j₂) = s(a, c) := by
    rcases lt_or_gt_of_ne hac with h | h; exact ⟨a, c, h, rfl⟩; exact ⟨c, a, h, Sym2.eq_swap⟩
  rcases hord_ac with ⟨i₂, j₂, h₂, he₂⟩
  have hne_i2v : i₂ ≠ v := by rcases Sym2.eq_iff.mp he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hva.symm; exact hvc.symm]
  have hne_j2v : j₂ ≠ v := by rcases Sym2.eq_iff.mp he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvc.symm; exact hva.symm]
  rcases lt_or_gt_of_ne hvb.symm with hbv | hvb'
  · have hex_cr : ∃ tStar ∈ Set.Ioo (D.θ v + δ_x) (D.θ b + 2 * Real.pi),
        D.OnEdgeSet ({s(a, c)} : Finset (Sym2 (Fin n))) (tStar, D.edgeR b v hbv tStar) := by
      have hcr' : D.crossSystem.crosses s(b, v) s(i₂, j₂) := by rwa [Sym2.eq_swap, he₂]
      rcases hcr' with ⟨a₁, b₁, ha₁, a₂, b₂, ha₂, he₁', he₂', _, _, _, _, α, hα, hact₁, hact₂, heq⟩
      have h1 : a₁ = b ∧ b₁ = v := by
        rcases Sym2.eq_iff.mp he₁' with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · exact ⟨h1a.symm, h1b.symm⟩
        · exact absurd (lt_trans (h1a ▸ h1b ▸ hbv) ha₁) (lt_irrefl _)
      have h2 : a₂ = i₂ ∧ b₂ = j₂ := by
        rcases Sym2.eq_iff.mp he₂' with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact ⟨h2a.symm, h2b.symm⟩
        · exact absurd (lt_trans (h2a ▸ h2b ▸ h₂) ha₂) (lt_irrefl _)
      rcases h1 with ⟨ha1_eq, hb1_eq⟩; rcases h2 with ⟨ha2_eq, hb2_eq⟩
      subst a₁; subst b₁; subst a₂; subst b₂
      let tStar : ℝ := if α ≤ D.θ b then α + 2 * Real.pi else α
      have htStar_in : tStar ∈ Set.Icc (D.θ v) (D.θ b + 2 * Real.pi) := by
        dsimp only [tStar]; split_ifs with hle
        · exact ⟨by linarith [hα.1, D.θ_lt_two_pi v], by linarith⟩
        · exact ⟨hact₁.resolve_left hle, by linarith [hα.2, D.θ_pos b]⟩
      have hrad1 : D.radAt b v hbv α = D.edgeR b v hbv tStar := by
        dsimp only [tStar, PolarGTDrawing.radAt]; split_ifs <;> rfl
      have hon_ac : D.OnEdge i₂ j₂ h₂ (tStar, D.edgeR b v hbv tStar) := by
        rw [D.onEdge_iff_wrap h₂]
        have hwt : wrapAngle tStar = α := by
          dsimp only [tStar]; split_ifs with hle
          · have : α + 2 * Real.pi = α + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
            rw [this, wrapAngle_add_int_mul, wrapAngle_eq_self hα]
          · exact wrapAngle_eq_self hα
        rw [hwt]; exact ⟨hact₂, hrad1.symm.trans heq⟩
      have htStar_gt : D.θ v + δ_x < tStar := by
        by_contra hle; push Not at hle
        have hbx2 : |D.edgeR b v hbv tStar - y₀| ≤ δ_y := le_of_lt (hbox_R b hbv tStar ⟨htStar_in.1, hle⟩)
        have hbx1 : |tStar - x₀| ≤ δ_x := abs_le.mpr ⟨by linarith [htStar_in.1], by linarith⟩
        exact hbox_non i₂ j₂ h₂ hne_i2v hne_j2v (tStar, D.edgeR b v hbv tStar) hbx1 hbx2 hon_ac
      have htStar_lt : tStar < D.θ b + 2 * Real.pi := by
        refine lt_of_le_of_ne htStar_in.2 ?_
        intro heq_end
        rw [heq_end, D.edgeR_end b v hbv] at hon_ac
        have hper : D.OnEdge i₂ j₂ h₂ (D.θ b, D.r b) := by
          rw [D.onEdge_iff_wrap h₂] at hon_ac ⊢
          have : wrapAngle (D.θ b + 2 * Real.pi) = wrapAngle (D.θ b) := by
            have h1 : D.θ b + 2 * Real.pi = D.θ b + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
            rw [h1, wrapAngle_add_int_mul]
          rwa [this] at hon_ac
        exact D.vertex_not_on_triangle_edges hvb.symm hab.symm hbc ⟨i₂, j₂, h₂, by rw [he₂]; simp, hper⟩
      exact ⟨tStar, ⟨htStar_gt, htStar_lt⟩, ⟨i₂, j₂, h₂, by rw [he₂]; simp, hon_ac⟩⟩
    rcases hex_cr with ⟨tStar, htStar_oo, hon_ac⟩
    have hca_b := D.edgeR_cont b v hbv (D.θ b + 2 * Real.pi) ⟨by linarith [D.θ_pos b, D.θ_lt_two_pi v], le_rfl⟩
    rw [Metric.continuousWithinAt_iff, D.edgeR_end b v hbv] at hca_b
    obtain ⟨δ_b, hδ_b, hn_b⟩ := hca_b ε_b hε_b
    let η_b := min (min (ε_b / 2) (δ_b / 2)) ((D.θ b + 2 * Real.pi - tStar) / 2)
    have hη_b : 0 < η_b := lt_min (lt_min (half_pos hε_b) (half_pos hδ_b)) (half_pos (sub_pos.mpr htStar_oo.2))
    let t_hi := D.θ b + 2 * Real.pi - η_b
    have htStar_lt_hi : tStar < t_hi := by
      have : η_b ≤ (D.θ b + 2 * Real.pi - tStar) / 2 := min_le_right _ _; linarith [htStar_oo.2]
    have hpar_hi : D.edgeSetAboveParity T (t_hi, D.edgeR b v hbv t_hi) =
        D.edgeSetAboveParity T (D.θ b, D.r b) := by
      have hper : D.edgeSetAboveParity T (t_hi, D.edgeR b v hbv t_hi) =
          D.edgeSetAboveParity T (t_hi - 2 * Real.pi, D.edgeR b v hbv t_hi) := by
        simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount]
        have : wrapAngle (t_hi - 2 * Real.pi) = wrapAngle t_hi := by
          have h1 : t_hi - 2 * Real.pi = t_hi - (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
          rw [h1, wrapAngle_sub_int_mul]
        rw [this]
      rw [hper]
      have h1 : |t_hi - 2 * Real.pi - D.θ b| < ε_b := by
        rw [show t_hi - 2 * Real.pi - D.θ b = -η_b by dsimp [t_hi]; ring, abs_neg, abs_of_pos hη_b]
        exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hε_b)
      have h2 : |D.edgeR b v hbv t_hi - D.r b| < ε_b := by
        have hd : dist t_hi (D.θ b + 2 * Real.pi) < δ_b := by
          rw [Real.dist_eq, show t_hi - (D.θ b + 2 * Real.pi) = -η_b by dsimp [t_hi]; ring, abs_neg, abs_of_pos hη_b]
          exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ_b)
        have ht_in : t_hi ∈ Set.Icc (D.θ v) (D.θ b + 2 * Real.pi) :=
          ⟨by linarith [htStar_oo.1], by linarith⟩
        simpa [Real.dist_eq] using hn_b ht_in hd
      exact hnear_b (t_hi - 2 * Real.pi, D.edgeR b v hbv t_hi) h1 h2
    have hflip := D.aboveParity_flip_along_crossing_edge hva hvb hvc hab hac hbc hbv Sym2.eq_swap
      (by linarith [htStar_oo.1])
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hcr ⟨tStar, ⟨htStar_oo.1, htStar_lt_hi⟩, hon_ac⟩
    rw [← (hs_lt b hbv).2, hpar_pb, hpar_hi] at hflip
    cases h : D.edgeSetAboveParity T (D.θ b, D.r b)
    · exact absurd h.symm hflip
    · rfl
  · have hex_cr : ∃ tStar ∈ Set.Ioo (D.θ b) (D.θ v - δ_x + 2 * Real.pi),
        D.OnEdgeSet ({s(a, c)} : Finset (Sym2 (Fin n))) (tStar, D.edgeR v b hvb' tStar) := by
      have hcr' : D.crossSystem.crosses s(v, b) s(i₂, j₂) := by rwa [he₂]
      rcases hcr' with ⟨a₁, b₁, ha₁, a₂, b₂, ha₂, he₁', he₂', _, _, _, _, α, hα, hact₁, hact₂, heq⟩
      have h1 : a₁ = v ∧ b₁ = b := by
        rcases Sym2.eq_iff.mp he₁' with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · exact ⟨h1a.symm, h1b.symm⟩
        · exact absurd (lt_trans (h1a ▸ h1b ▸ hvb') ha₁) (lt_irrefl _)
      have h2 : a₂ = i₂ ∧ b₂ = j₂ := by
        rcases Sym2.eq_iff.mp he₂' with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact ⟨h2a.symm, h2b.symm⟩
        · exact absurd (lt_trans (h2a ▸ h2b ▸ h₂) ha₂) (lt_irrefl _)
      rcases h1 with ⟨ha1_eq, hb1_eq⟩; rcases h2 with ⟨ha2_eq, hb2_eq⟩
      subst a₁; subst b₁; subst a₂; subst b₂
      let tStar : ℝ := if α ≤ D.θ v then α + 2 * Real.pi else α
      have htStar_in : tStar ∈ Set.Icc (D.θ b) (D.θ v + 2 * Real.pi) := by
        dsimp only [tStar]; split_ifs with hle
        · exact ⟨by linarith [hα.1, D.θ_lt_two_pi b], by linarith⟩
        · exact ⟨hact₁.resolve_left hle, by linarith [hα.2, D.θ_pos v]⟩
      have hrad1 : D.radAt v b hvb' α = D.edgeR v b hvb' tStar := by
        dsimp only [tStar, PolarGTDrawing.radAt]; split_ifs <;> rfl
      have hon_ac : D.OnEdge i₂ j₂ h₂ (tStar, D.edgeR v b hvb' tStar) := by
        rw [D.onEdge_iff_wrap h₂]
        have hwt : wrapAngle tStar = α := by
          dsimp only [tStar]; split_ifs with hle
          · have : α + 2 * Real.pi = α + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
            rw [this, wrapAngle_add_int_mul, wrapAngle_eq_self hα]
          · exact wrapAngle_eq_self hα
        rw [hwt]; exact ⟨hact₂, hrad1.symm.trans heq⟩
      have htStar_lt : tStar < D.θ v - δ_x + 2 * Real.pi := by
        by_contra hge; push Not at hge
        have hbx2 : |D.edgeR v b hvb' tStar - y₀| ≤ δ_y := by
          have h1 := hbox_L b hvb' (tStar - 2 * Real.pi) ⟨by linarith, by linarith [htStar_in.2]⟩
          simpa [sub_add_cancel] using le_of_lt h1
        have hbx1 : |(tStar - 2 * Real.pi) - x₀| ≤ δ_x :=
          abs_le.mpr ⟨by linarith, by linarith [htStar_in.2]⟩
        have hon_sh : D.OnEdge i₂ j₂ h₂ (tStar - 2 * Real.pi, D.edgeR v b hvb' tStar) := by
          rw [D.onEdge_iff_wrap h₂] at hon_ac ⊢
          have : wrapAngle (tStar - 2 * Real.pi) = wrapAngle tStar := by
            have h1 : tStar - 2 * Real.pi = tStar - (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
            rw [h1, wrapAngle_sub_int_mul]
          rwa [this]
        exact hbox_non i₂ j₂ h₂ hne_i2v hne_j2v _ hbx1 hbx2 hon_sh
      have htStar_gt : D.θ b < tStar := by
        refine lt_of_le_of_ne htStar_in.1 ?_
        intro heq_start
        rw [← heq_start, D.edgeR_start v b hvb'] at hon_ac
        exact D.vertex_not_on_triangle_edges hvb.symm hab.symm hbc ⟨i₂, j₂, h₂, by rw [he₂]; simp, hon_ac⟩
      exact ⟨tStar, ⟨htStar_gt, htStar_lt⟩, ⟨i₂, j₂, h₂, by rw [he₂]; simp, hon_ac⟩⟩
    rcases hex_cr with ⟨tStar, htStar_oo, hon_ac⟩
    have hca_b := D.edgeR_cont v b hvb' (D.θ b) ⟨le_rfl, by linarith [D.θ_pos v, D.θ_lt_two_pi b]⟩
    rw [Metric.continuousWithinAt_iff, D.edgeR_start v b hvb'] at hca_b
    obtain ⟨δ_b, hδ_b, hn_b⟩ := hca_b ε_b hε_b
    let η_b := min (min (ε_b / 2) (δ_b / 2)) ((tStar - D.θ b) / 2)
    have hη_b : 0 < η_b := lt_min (lt_min (half_pos hε_b) (half_pos hδ_b)) (half_pos (sub_pos.mpr htStar_oo.1))
    let t_lo := D.θ b + η_b
    have hlo_lt_tStar : t_lo < tStar := by
      have : η_b ≤ (tStar - D.θ b) / 2 := min_le_right _ _; linarith [htStar_oo.1]
    have hpar_lo : D.edgeSetAboveParity T (t_lo, D.edgeR v b hvb' t_lo) =
        D.edgeSetAboveParity T (D.θ b, D.r b) := by
      have h1 : |t_lo - D.θ b| < ε_b := by
        rw [show t_lo - D.θ b = η_b by dsimp [t_lo]; ring, abs_of_pos hη_b]
        exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hε_b)
      have h2 : |D.edgeR v b hvb' t_lo - D.r b| < ε_b := by
        have hd : dist t_lo (D.θ b) < δ_b := by
          rw [Real.dist_eq, show t_lo - D.θ b = η_b by dsimp [t_lo]; ring, abs_of_pos hη_b]
          exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ_b)
        have ht_in : t_lo ∈ Set.Icc (D.θ b) (D.θ v + 2 * Real.pi) :=
          ⟨by linarith, by linarith [htStar_oo.2]⟩
        simpa [Real.dist_eq] using hn_b ht_in hd
      exact hnear_b (t_lo, D.edgeR v b hvb' t_lo) h1 h2
    have hpar_hi_eq : D.edgeSetAboveParity T (x₀ - δ_x + 2 * Real.pi, D.edgeR v b hvb' (x₀ - δ_x + 2 * Real.pi)) =
        D.edgeSetAboveParity T (bp (s b)) := by
      rw [show bp (s b) = (x₀ - δ_x, D.edgeR v b hvb' (x₀ - δ_x + 2 * Real.pi)) from (hs_gt b hvb').2]
      simp only [PolarGTDrawing.edgeSetAboveParity, PolarGTDrawing.edgeSetAboveCount]
      have : wrapAngle (x₀ - δ_x + 2 * Real.pi) = wrapAngle (x₀ - δ_x) := by
        have h1 : x₀ - δ_x + 2 * Real.pi = (x₀ - δ_x) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [h1, wrapAngle_add_int_mul]
      rw [this]
    have hflip := D.aboveParity_flip_along_crossing_edge hva hvb hvc hab hac hbc hvb' rfl
      (by linarith [htStar_oo.2])
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hcr ⟨tStar, ⟨hlo_lt_tStar, htStar_oo.2⟩, hon_ac⟩
    rw [hpar_lo, hpar_hi_eq, hpar_pb] at hflip
    cases h : D.edgeSetAboveParity T (D.θ b, D.r b)
    · exact absurd h hflip
    · rfl

/-- Core geometric bridge for pole `.origin`: every vertex `v` incident with the `.origin` cell
    admits a valid neighbor cut `ord : Fin (n - 1) ↪ Fin n`. -/
lemma PolarGTDrawing.polar_cut_is_valid_neighbor_cut_origin {n : ℕ} (D : PolarGTDrawing n)
    {v : Fin n} (hv : D.IncidentWithPoleCell .origin v) :
    ∃ ord : Fin (n - 1) ↪ Fin n, IsValidNeighborCut D.crossSystem v ord := by
  classical
  rcases hv with ⟨γ_raw, hcont_raw, hpos_raw, h0_raw, ⟨k_v, hk_v1, hk_v2⟩, havoid_raw⟩
  -- Shift γ_raw horizontally by -k_v * 2π so that γ 1 = (D.θ v, D.r v)!
  let γ : ℝ → ℝ × ℝ := fun t => ((γ_raw t).1 - (k_v : ℝ) * (2 * Real.pi), (γ_raw t).2)
  have hcont : ContinuousOn γ (Set.Icc 0 1) :=
    ContinuousOn.prodMk ((continuous_fst.comp_continuousOn hcont_raw).sub continuousOn_const)
      (continuous_snd.comp_continuousOn hcont_raw)
  have h0_orig : D.InPoleRegion .origin (γ 0) := by
    simpa [γ, PolarGTDrawing.InPoleRegion] using h0_raw
  have h1_v : γ 1 = (D.θ v, D.r v) := Prod.ext (by dsimp only [γ]; linarith [hk_v1]) hk_v2
  have havoid : ∀ t ∈ Set.Ico (0 : ℝ) 1, ¬ D.OnDrawing (γ t) := by
    intro t ht hon
    apply havoid_raw t ht
    rcases hon with ⟨u, k, h1, h2⟩ | ⟨i, j, hij, k, h1, h2⟩
    · left; refine ⟨u, k + k_v, ?_, h2⟩
      dsimp only [γ] at h1; push_cast; linarith
    · right; refine ⟨i, j, hij, k + k_v, ?_, ?_⟩
      · have : (γ_raw t).1 - ((k + k_v : ℤ) : ℝ) * (2 * Real.pi) = (γ t).1 - (k : ℝ) * (2 * Real.pi) := by
          dsimp [γ]; push_cast; ring
        rwa [this]
      · have : (γ_raw t).1 - ((k + k_v : ℤ) : ℝ) * (2 * Real.pi) = (γ t).1 - (k : ℝ) * (2 * Real.pi) := by
          dsimp [γ]; push_cast; ring
        rwa [this]
  -- Build the small box B = [θ v - δ_x, θ v + δ_x] × [r v - δ_y, r v + δ_y]
  obtain ⟨δ_x, δ_y, hδ_x, hδ_y, hδx_lo, hδx_hi, hδx_gap, hδy_half, hδy_γ0, hbox_non, hbox_R, hbox_L⟩ :=
    D.exists_vertex_box v (γ 0).2 (h0_orig.2.1 v)
  let x₀ := D.θ v; let y₀ := D.r v
  let bp : ℝ → ℝ × ℝ := boxParam x₀ y₀ δ_x δ_y
  -- Find the last exit time t₀ ∈ [0, 1) of γ on ∂B!
  have hex_t0 : ∃ t₀ ∈ Set.Ico (0 : ℝ) 1,
      |(γ t₀).1 - x₀| ≤ δ_x ∧ |(γ t₀).2 - y₀| ≤ δ_y ∧
      (|(γ t₀).1 - x₀| = δ_x ∨ |(γ t₀).2 - y₀| = δ_y) := by
    let K : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | δ_x ≤ |(γ t).1 - x₀| ∨ δ_y ≤ |(γ t).2 - y₀|}
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {p : ℝ × ℝ | δ_x ≤ |p.1 - x₀| ∨ δ_y ≤ |p.2 - y₀|} :=
        (isClosed_le continuous_const ((continuous_fst.sub continuous_const).abs)).union
          (isClosed_le continuous_const ((continuous_snd.sub continuous_const).abs))
      have heq : K = Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' {p : ℝ × ℝ | δ_x ≤ |p.1 - x₀| ∨ δ_y ≤ |p.2 - y₀|} := rfl
      rw [heq]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc h1
    have hK_comp : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed (fun _ ht => ht.1)
    have h0_in : (0 : ℝ) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, Or.inr (by
      rw [abs_of_neg (by linarith [h0_orig.2.1 v]), neg_sub]; linarith)⟩
    obtain ⟨t₀, ht₀_in, ht₀_max⟩ := hK_comp.exists_isMaxOn ⟨0, h0_in⟩ continuousOn_id
    have ht₀_lt1 : t₀ < 1 := by
      refine lt_of_le_of_ne ht₀_in.1.2 ?_
      intro h1; rw [h1] at ht₀_in
      rcases ht₀_in.2 with h | h <;> simp [h1_v, x₀, y₀] at h <;> linarith
    -- Show |(γ t₀).1 - x₀| ≤ δ_x and |(γ t₀).2 - y₀| ≤ δ_y by continuity to the right of t₀!
    have hle_x : |(γ t₀).1 - x₀| ≤ δ_x := by
      by_contra hgt; push Not at hgt
      have hca := hcont t₀ ht₀_in.1
      rw [Metric.continuousWithinAt_iff] at hca
      obtain ⟨ε, hε, hnear⟩ := hca ((|(γ t₀).1 - x₀| - δ_x) / 2) (by linarith)
      let t₁ := min 1 (t₀ + ε / 2)
      have ht₁_in : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_in.1.1, min_le_left (1 : ℝ) (t₀ + ε / 2), lt_min ht₀_lt1 (show t₀ < t₀ + ε / 2 by linarith)], min_le_left _ _⟩
      have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
      have hd : dist t₁ t₀ < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        linarith [min_le_right (1 : ℝ) (t₀ + ε / 2)]
      have hn := hnear ht₁_in hd
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hn
      have hge1 : δ_x ≤ |(γ t₁).1 - x₀| := by
        have htri := abs_sub_abs_le_abs_sub ((γ t₀).1 - x₀) ((γ t₁).1 - x₀)
        have heq_sub : (γ t₀).1 - x₀ - ((γ t₁).1 - x₀) = -((γ t₁).1 - (γ t₀).1) := by ring
        rw [heq_sub, abs_neg] at htri
        linarith [hn.1]
      have : t₁ ≤ t₀ := ht₀_max ⟨ht₁_in, Or.inl hge1⟩
      linarith
    have hle_y : |(γ t₀).2 - y₀| ≤ δ_y := by
      by_contra hgt; push Not at hgt
      have hca := hcont t₀ ht₀_in.1
      rw [Metric.continuousWithinAt_iff] at hca
      obtain ⟨ε, hε, hnear⟩ := hca ((|(γ t₀).2 - y₀| - δ_y) / 2) (by linarith)
      let t₁ := min 1 (t₀ + ε / 2)
      have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
      have ht₁_in : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_in.1.1, ht₁_gt], min_le_left _ _⟩
      have hd : dist t₁ t₀ < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        linarith [min_le_right (1 : ℝ) (t₀ + ε / 2)]
      have hn := hnear ht₁_in hd
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hn
      have hge2 : δ_y ≤ |(γ t₁).2 - y₀| := by
        have htri := abs_sub_abs_le_abs_sub ((γ t₀).2 - y₀) ((γ t₁).2 - y₀)
        have heq_sub : (γ t₀).2 - y₀ - ((γ t₁).2 - y₀) = -((γ t₁).2 - (γ t₀).2) := by ring
        rw [heq_sub, abs_neg] at htri
        linarith [hn.2]
      have : t₁ ≤ t₀ := ht₀_max ⟨ht₁_in, Or.inr hge2⟩
      linarith
    refine ⟨t₀, ⟨ht₀_in.1.1, ht₀_lt1⟩, hle_x, hle_y, ?_⟩
    rcases ht₀_in.2 with h | h
    · exact Or.inl (le_antisymm hle_x h)
    · exact Or.inr (le_antisymm hle_y h)
  rcases hex_t0 with ⟨t₀, ht₀, ht₀_x, ht₀_y, ht₀_bd⟩
  obtain ⟨s₀, hs₀_in, hs₀_eq⟩ := boxParam_surj_bdry hδ_x hδ_y ht₀_x ht₀_y ht₀_bd
  -- Define CCW exit coordinate s(u) ∈ (0, 1) ∪ (2, 3) for every neighbor u ≠ v
  let s : Fin n → ℝ := fun u =>
    if h1 : u < v then (D.edgeR u v h1 (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y)
    else if h2 : v < u then 2 + ((y₀ + δ_y) - D.edgeR v u h2 (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y)
    else 0
  have hs_lt : ∀ (u : Fin n) (h : u < v), s u ∈ Set.Ioo (0 : ℝ) 1 ∧
      bp (s u) = (x₀ + δ_x, D.edgeR u v h (x₀ + δ_x)) := by
    intro u h
    have hnear := hbox_R u h (x₀ + δ_x) ⟨by linarith, le_rfl⟩
    have h1 := (abs_lt.mp hnear).1; have h2 := (abs_lt.mp hnear).2
    have hval : s u = (D.edgeR u v h (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y) := by simp [s, h]
    have h0 : 0 < s u := by rw [hval]; exact div_pos (by linarith) (by positivity)
    have h1' : s u < 1 := by rw [hval]; exact (div_lt_one (by positivity)).mpr (by linarith)
    refine ⟨⟨h0, h1'⟩, ?_⟩
    simp only [bp, boxParam, show s u ≤ 4 by linarith, ↓reduceIte, boxParam0, le_of_lt h1']
    rw [hval]; exact Prod.ext rfl (by field_simp [ne_of_gt hδ_y]; ring)
  have hs_gt : ∀ (u : Fin n) (h : v < u), s u ∈ Set.Ioo (2 : ℝ) 3 ∧
      bp (s u) = (x₀ - δ_x, D.edgeR v u h (x₀ - δ_x + 2 * Real.pi)) := by
    intro u h
    have hnear := hbox_L u h (x₀ - δ_x) ⟨le_rfl, by linarith⟩
    have h1 := (abs_lt.mp hnear).1; have h2 := (abs_lt.mp hnear).2
    have hnot : ¬ u < v := not_lt.mpr (le_of_lt h)
    have hval : s u = 2 + ((y₀ + δ_y) - D.edgeR v u h (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by
      simp [s, hnot, h]
    have h2' : 2 < s u := by rw [hval]; have := div_pos (show 0 < (y₀ + δ_y) - D.edgeR v u h (x₀ - δ_x + 2 * Real.pi) by linarith) (show 0 < 2 * δ_y by positivity); linarith
    have h3' : s u < 3 := by rw [hval]; have := (div_lt_one (show 0 < 2 * δ_y by positivity)).mpr (show (y₀ + δ_y) - D.edgeR v u h (x₀ - δ_x + 2 * Real.pi) < 2 * δ_y by linarith); linarith
    refine ⟨⟨h2', h3'⟩, ?_⟩
    simp only [bp, boxParam, show s u ≤ 4 by linarith, ↓reduceIte, boxParam0,
      show ¬ s u ≤ 1 by linarith, not_le.mpr h2', le_of_lt h3']
    rw [hval]; exact Prod.ext rfl (by field_simp [ne_of_gt hδ_y]; ring)
  have hs_range : ∀ u : Fin n, u ≠ v → 0 < s u ∧ s u < 4 := by
    intro u huv
    rcases lt_or_gt_of_ne huv with h | h
    · have := (hs_lt u h).1; exact ⟨this.1, by linarith [this.2]⟩
    · have := (hs_gt u h).1; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- Key characterization: on [0, 8], bp t lies on incident edge s(v, u) iff t = s u ∨ t = s u + 4!
  have hbp_on_inc : ∀ (u : Fin n) (huv : u ≠ v) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 8 →
      D.OnEdgeSet ({s(v, u)} : Finset (Sym2 (Fin n))) (bp t) → t = s u ∨ t = s u + 4 := by
    intro u huv t ht hon
    have hbox := boxParam_mem_box (x₀ := x₀) (y₀ := y₀) hδ_x hδ_y ht
    have hwrap_bp : wrapAngle (bp t).1 = (bp t).1 :=
      wrapAngle_eq_self ⟨by linarith [(abs_le.mp hbox.1).1], by linarith [(abs_le.mp hbox.1).2]⟩
    -- Reduce to t' ∈ [0, 4] with bp t = boxParam0 t'
    have hred : ∀ t' ∈ Set.Icc (0 : ℝ) 4,
        D.OnEdgeSet ({s(v, u)} : Finset (Sym2 (Fin n))) (boxParam0 x₀ y₀ δ_x δ_y t') → t' = s u := by
      intro t' ht' hon'
      have hbp_eq : boxParam0 x₀ y₀ δ_x δ_y t' = boxParam x₀ y₀ δ_x δ_y t' := by simp [boxParam, ht'.2]
      have hbox' := boxParam_mem_box (x₀ := x₀) (y₀ := y₀) hδ_x hδ_y (show t' ∈ Set.Icc (0 : ℝ) 8 from ⟨ht'.1, by linarith [ht'.2]⟩)
      rw [← hbp_eq] at hbox'
      have hwrap' : wrapAngle (boxParam0 x₀ y₀ δ_x δ_y t').1 = (boxParam0 x₀ y₀ δ_x δ_y t').1 :=
        wrapAngle_eq_self ⟨by linarith [(abs_le.mp hbox'.1).1], by linarith [(abs_le.mp hbox'.1).2]⟩
      rcases hon' with ⟨i, j, hij, hmem, hon_ij⟩
      rw [Finset.mem_singleton] at hmem
      rw [D.onEdge_iff_wrap hij, hwrap'] at hon_ij
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · -- u < v => i = u, j = v
        have hi : i = u ∧ j = v := by
          rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (lt_trans hij hlt) (lt_irrefl _)
          · exact ⟨rfl, rfl⟩
        rcases hi with ⟨hi_eq, hj_eq⟩
        subst i; subst j
        have hgi := hδx_gap u (ne_of_lt hlt)
        have hθu : D.θ u < x₀ - δ_x := by
          rw [abs_of_neg (sub_neg.mpr (D.θ_strictMono hlt)), neg_sub] at hgi; linarith
        have hge_v : x₀ ≤ (boxParam0 x₀ y₀ δ_x δ_y t').1 := by
          rcases hon_ij.1 with h1 | h1
          · linarith [(abs_le.mp hbox'.1).1]
          · exact h1
        have hnot_u : ¬ (boxParam0 x₀ y₀ δ_x δ_y t').1 ≤ D.θ u := by linarith [(abs_le.mp hbox'.1).1]
        simp only [PolarGTDrawing.radAt, hnot_u, ↓reduceIte] at hon_ij
        have hstrict_y : |(boxParam0 x₀ y₀ δ_x δ_y t').2 - y₀| < δ_y := by
          rw [hon_ij.2]
          exact hbox_R u hlt _ ⟨hge_v, by linarith [(abs_le.mp hbox'.1).2]⟩
        -- Hence t' CANNOT be on top, left, or bottom walls => MUST be in [0, 1]!
        have ht'1 : t' ≤ 1 := by
          by_contra hgt1; push Not at hgt1
          by_cases h2 : t' ≤ 2
          · simp only [boxParam0, not_le.mpr hgt1, h2, ↓reduceIte] at hstrict_y
            simp [abs_of_pos hδ_y] at hstrict_y
          · by_cases h3 : t' ≤ 3
            · simp only [boxParam0, not_le.mpr hgt1, h2, h3, ↓reduceIte] at hge_v; linarith
            · simp only [boxParam0, not_le.mpr hgt1, h2, h3, ↓reduceIte] at hstrict_y
              simp [abs_of_pos hδ_y] at hstrict_y
        simp only [boxParam0, ht'1, ↓reduceIte] at hon_ij
        have hval : s u = (D.edgeR u v hlt (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y) := by simp [s, hlt]
        rw [hval, ← hon_ij.2]; field_simp [ne_of_gt hδ_y]; ring
      · -- v < u => i = v, j = u
        have hi : i = v ∧ j = u := by
          rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd (lt_trans hij hgt) (lt_irrefl _)
        rcases hi with ⟨hi_eq, hj_eq⟩
        subst i; subst j
        have hgu := hδx_gap u (ne_of_gt hgt)
        have hθu : x₀ + δ_x < D.θ u := by
          rw [abs_of_pos (sub_pos.mpr (D.θ_strictMono hgt))] at hgu; linarith
        have hle_v : (boxParam0 x₀ y₀ δ_x δ_y t').1 ≤ D.θ v := by
          rcases hon_ij.1 with h1 | h1
          · exact h1
          · linarith [(abs_le.mp hbox'.1).2]
        simp only [PolarGTDrawing.radAt, hle_v, ↓reduceIte] at hon_ij
        have hstrict_y : |(boxParam0 x₀ y₀ δ_x δ_y t').2 - y₀| < δ_y := by
          rw [hon_ij.2]
          exact hbox_L u hgt _ ⟨by linarith [(abs_le.mp hbox'.1).1], hle_v⟩
        -- Hence t' MUST be in (2, 3]!
        have ht'23 : 2 < t' ∧ t' ≤ 3 := by
          by_cases h1 : t' ≤ 1
          · simp only [boxParam0, h1, ↓reduceIte] at hle_v; linarith
          · by_cases h2 : t' ≤ 2
            · simp only [boxParam0, h1, h2, ↓reduceIte] at hstrict_y; simp [abs_of_pos hδ_y] at hstrict_y
            · by_cases h3 : t' ≤ 3
              · exact ⟨not_le.mp h2, h3⟩
              · simp only [boxParam0, h1, h2, h3, ↓reduceIte] at hstrict_y; simp [abs_of_pos hδ_y] at hstrict_y
        simp only [boxParam0, show ¬ t' ≤ 1 by linarith [ht'23.1], not_le.mpr ht'23.1, ht'23.2, ↓reduceIte] at hon_ij
        have hnot : ¬ u < v := not_lt.mpr (le_of_lt hgt)
        have hval : s u = 2 + ((y₀ + δ_y) - D.edgeR v u hgt (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by
          simp [s, hnot, hgt]
        rw [hval, ← hon_ij.2]; field_simp [ne_of_gt hδ_y]; ring
    dsimp only [bp, boxParam] at hon
    split_ifs at hon with h4
    · exact Or.inl (hred t ⟨ht.1, h4⟩ hon)
    · have := hred (t - 4) ⟨by linarith [not_le.mp h4], by linarith [ht.2]⟩ hon
      exact Or.inr (by linarith)
  -- s₀ ≠ s u for all u ≠ v (since bp s₀ = γ t₀ avoids OnDrawing!)
  have hs₀_ne : ∀ u : Fin n, u ≠ v → s₀ ≠ s u := by
    intro u huv heq
    apply havoid t₀ ht₀
    right
    rcases lt_or_gt_of_ne huv with h | h
    · have h1 : γ t₀ = (x₀ + δ_x, D.edgeR u v h (x₀ + δ_x)) := hs₀_eq.symm.trans (heq ▸ (hs_lt u h).2)
      have h1x : (γ t₀).1 = x₀ + δ_x := congrArg Prod.fst h1
      have h1y : (γ t₀).2 = D.edgeR u v h (x₀ + δ_x) := congrArg Prod.snd h1
      refine ⟨u, v, h, 0, ?_, ?_⟩
      · rw [h1x]; simp; exact ⟨by linarith, by linarith [D.θ_pos u]⟩
      · rw [h1x, h1y]; simp
    · have h1 : γ t₀ = (x₀ - δ_x, D.edgeR v u h (x₀ - δ_x + 2 * Real.pi)) := hs₀_eq.symm.trans (heq ▸ (hs_gt u h).2)
      have h1x : (γ t₀).1 = x₀ - δ_x := congrArg Prod.fst h1
      have h1y : (γ t₀).2 = D.edgeR v u h (x₀ - δ_x + 2 * Real.pi) := congrArg Prod.snd h1
      refine ⟨v, u, h, -1, ?_, ?_⟩
      · rw [h1x]; push_cast; simp; exact ⟨by linarith [D.θ_lt_two_pi u], by linarith⟩
      · rw [h1x, h1y]; push_cast; simp
  -- Order properties of s matching hccw of cut_laws_of_ccw_shift!
  have hs_R_ord : ∀ x y : Fin n, x ≠ v → y ≠ v → x < v → (hyv : y < v) → (hxy : x < y) →
      (s x < s y ↔ D.triOrient x y v hxy hyv = true) := by
    intro x y _ _ hxv hyv hxy
    have hx : s x = (D.edgeR x v hxv (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y) := by simp [s, hxv]
    have hy : s y = (D.edgeR y v hyv (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y) := by simp [s, hyv]
    have hiff : s x < s y ↔ D.edgeR x v hxv (x₀ + δ_x) < D.edgeR y v hyv (x₀ + δ_x) := by
      rw [hx, hy, div_lt_div_iff_of_pos_right (by positivity)]; constructor <;> intro h <;> linarith
    rw [hiff]
    have ht_in : x₀ + δ_x ∈ Set.Ioc (D.θ v) (D.θ x + 2 * Real.pi) :=
      ⟨by linarith, by linarith [D.θ_pos x]⟩
    cases ho : D.triOrient x y v hxy hyv
    · simp only [Bool.false_eq_true, iff_false, not_lt]
      exact le_of_lt ((D.triangle_order_false hxy hyv ho).2.1 (x₀ + δ_x) ht_in)
    · simp only [iff_true]
      exact (D.triangle_order_true hxy hyv ho).2.1 (x₀ + δ_x) ht_in
  have hs_L_ord : ∀ x y : Fin n, x ≠ v → y ≠ v → (hvx : v < x) → v < y → (hxy : x < y) →
      (s x < s y ↔ D.triOrient v x y hvx hxy = false) := by
    intro x y _ _ hvx hvy hxy
    have hx : s x = 2 + ((y₀ + δ_y) - D.edgeR v x hvx (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by
      simp [s, not_lt.mpr (le_of_lt hvx), hvx]
    have hy : s y = 2 + ((y₀ + δ_y) - D.edgeR v y hvy (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by
      simp [s, not_lt.mpr (le_of_lt hvy), hvy]
    have hiff : s x < s y ↔ D.edgeR v y hvy (x₀ - δ_x + 2 * Real.pi) < D.edgeR v x hvx (x₀ - δ_x + 2 * Real.pi) := by
      rw [hx, hy]
      constructor <;> intro h
      · have h1 : ((y₀ + δ_y) - D.edgeR v x hvx (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) <
            ((y₀ + δ_y) - D.edgeR v y hvy (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by linarith
        rw [div_lt_div_iff_of_pos_right (by positivity)] at h1; linarith
      · have h1 : ((y₀ + δ_y) - D.edgeR v x hvx (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) <
            ((y₀ + δ_y) - D.edgeR v y hvy (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) :=
          (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
        linarith
    rw [hiff]
    have ht_in : x₀ - δ_x + 2 * Real.pi ∈ Set.Ico (D.θ y) (D.θ v + 2 * Real.pi) :=
      ⟨by linarith [D.θ_lt_two_pi y], by linarith⟩
    cases ho : D.triOrient v x y hvx hxy
    · simp only [iff_true]
      exact (D.triangle_order_false hvx hxy ho).2.2.1 (x₀ - δ_x + 2 * Real.pi) ht_in
    · simp only [Bool.true_eq_false, iff_false, not_lt]
      exact le_of_lt ((D.triangle_order_true hvx hxy ho).2.2.1 (x₀ - δ_x + 2 * Real.pi) ht_in)
  have hs_RL_ord : ∀ x y : Fin n, x < v → v < y → s x < s y := by
    intro x y hx hy; linarith [(hs_lt x hx).1.2, (hs_gt y hy).1.1]
  have hs_inj : ∀ x y : Fin n, x ≠ v → y ≠ v → x ≠ y → s x ≠ s y := by
    intro x y hxv hyv hxy
    rcases lt_or_gt_of_ne hxv with hx | hx <;> rcases lt_or_gt_of_ne hyv with hy | hy
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · cases ho : D.triOrient x y v hlt hy
        · intro heq
          have hlt' := (D.triangle_order_false hlt hy ho).2.1 (x₀ + δ_x) ⟨by linarith, by linarith [D.θ_pos x]⟩
          have hx' : s x = (D.edgeR x v hx (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y) := by simp [s, hx]
          have hy' : s y = (D.edgeR y v hy (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y) := by simp [s, hy]
          rw [hx', hy'] at heq
          have := (div_left_inj' (ne_of_gt (show 0 < 2 * δ_y by positivity))).mp heq
          linarith
        · exact ne_of_lt ((hs_R_ord x y hxv hyv hx hy hlt).mpr ho)
      · cases ho : D.triOrient y x v hgt hx
        · intro heq
          have hlt' := (D.triangle_order_false hgt hx ho).2.1 (x₀ + δ_x) ⟨by linarith, by linarith [D.θ_pos y]⟩
          have hx' : s x = (D.edgeR x v hx (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y) := by simp [s, hx]
          have hy' : s y = (D.edgeR y v hy (x₀ + δ_x) - (y₀ - δ_y)) / (2 * δ_y) := by simp [s, hy]
          rw [hx', hy'] at heq
          have := (div_left_inj' (ne_of_gt (show 0 < 2 * δ_y by positivity))).mp heq
          linarith
        · exact ne_of_gt ((hs_R_ord y x hyv hxv hy hx hgt).mpr ho)
    · exact ne_of_lt (hs_RL_ord x y hx hy)
    · exact ne_of_gt (hs_RL_ord y x hy hx)
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · cases ho : D.triOrient v x y hx hlt
        · exact ne_of_lt ((hs_L_ord x y hxv hyv hx hy hlt).mpr ho)
        · intro heq
          have hlt' := (D.triangle_order_true hx hlt ho).2.2.1 (x₀ - δ_x + 2 * Real.pi)
            ⟨by linarith [D.θ_lt_two_pi y], by linarith⟩
          have hx' : s x = 2 + ((y₀ + δ_y) - D.edgeR v x hx (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by
            simp [s, not_lt.mpr (le_of_lt hx), hx]
          have hy' : s y = 2 + ((y₀ + δ_y) - D.edgeR v y hy (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by
            simp [s, not_lt.mpr (le_of_lt hy), hy]
          rw [hx', hy'] at heq
          have h1 : ((y₀ + δ_y) - D.edgeR v x hx (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) =
              ((y₀ + δ_y) - D.edgeR v y hy (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by linarith
          have := (div_left_inj' (ne_of_gt (show 0 < 2 * δ_y by positivity))).mp h1
          linarith
      · cases ho : D.triOrient v y x hy hgt
        · exact ne_of_gt ((hs_L_ord y x hyv hxv hy hx hgt).mpr ho)
        · intro heq
          have hlt' := (D.triangle_order_true hy hgt ho).2.2.1 (x₀ - δ_x + 2 * Real.pi)
            ⟨by linarith [D.θ_lt_two_pi x], by linarith⟩
          have hx' : s x = 2 + ((y₀ + δ_y) - D.edgeR v x hx (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by
            simp [s, not_lt.mpr (le_of_lt hx), hx]
          have hy' : s y = 2 + ((y₀ + δ_y) - D.edgeR v y hy (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by
            simp [s, not_lt.mpr (le_of_lt hy), hy]
          rw [hx', hy'] at heq
          have h1 : ((y₀ + δ_y) - D.edgeR v x hx (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) =
              ((y₀ + δ_y) - D.edgeR v y hy (x₀ - δ_x + 2 * Real.pi)) / (2 * δ_y) := by linarith
          have := (div_left_inj' (ne_of_gt (show 0 < 2 * δ_y by positivity))).mp h1
          linarith
  -- Define cut coordinate pos u ∈ (0, 4) and build the sorted embedding ord : Fin (n - 1) ↪ Fin n!
  let pos : Fin n → ℝ := fun u => if s₀ < s u then s u - s₀ else s u - s₀ + 4
  have hpos_range : ∀ u : Fin n, u ≠ v → 0 < pos u ∧ pos u < 4 := by
    intro u huv
    obtain ⟨hs_lo, hs_hi⟩ := hs_range u huv
    have hne := hs₀_ne u huv
    dsimp only [pos]; split_ifs with hlt
    · exact ⟨by linarith, by linarith [hs₀_in.1]⟩
    · have hgt : s u < s₀ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      exact ⟨by linarith [hs₀_in.2], by linarith⟩
  have hpos_inj : Set.InjOn pos (Finset.univ.erase v : Set (Fin n)) := by
    intro x hx y hy heq
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
    by_contra hxy
    have hne_s := hs_inj x y hxv hyv hxy
    have hne_x := hs₀_ne x hxv; have hne_y := hs₀_ne y hyv
    obtain ⟨hx1, hx2⟩ := hs_range x hxv; obtain ⟨hy1, hy2⟩ := hs_range y hyv
    dsimp only [pos] at heq
    split_ifs at heq with h1 h2 h2
    · exact hne_s (by linarith)
    · have hy' : s y < s₀ := lt_of_le_of_ne (not_lt.mp h2) hne_y.symm; linarith
    · have hx' : s x < s₀ := lt_of_le_of_ne (not_lt.mp h1) hne_x.symm; linarith
    · exact hne_s (by linarith)
  -- Build ord by sorting P = (Finset.univ.erase v).image pos!
  let P : Finset ℝ := (Finset.univ.erase v).image pos
  have hPcard : P.card = n - 1 := by
    rw [Finset.card_image_of_injOn hpos_inj, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  let embP : Fin (n - 1) ↪o ℝ := P.orderEmbOfFin hPcard
  have hex_ord : ∀ i : Fin (n - 1), ∃ u ∈ Finset.univ.erase v, pos u = embP i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem P hPcard i)
  choose ordFn hord_mem hord_pos using hex_ord
  have hord_inj : Function.Injective ordFn := by
    intro i j hij
    apply embP.injective
    rw [← hord_pos i, ← hord_pos j, hij]
  let ord : Fin (n - 1) ↪ Fin n := ⟨ordFn, hord_inj⟩
  have hord_ne : ∀ i : Fin (n - 1), ord i ≠ v := fun i => (Finset.mem_erase.mp (hord_mem i)).1
  have hord_mono : ∀ i j : Fin (n - 1), i < j → pos (ord i) < pos (ord j) := by
    intro i j hij; change pos (ordFn i) < pos (ordFn j); rw [hord_pos i, hord_pos j]; exact embP.strictMono hij
  -- CORE MIDDLE-SPOKE EXCLUSION: for any distinct a, b, c ≠ v with pos a < pos b < pos c,
  -- ¬ D.crossSystem.crosses s(v, b) s(a, c)!
  have hnomid : ∀ {a b c : Fin n},
      v ≠ a → v ≠ b → v ≠ c → a ≠ b → a ≠ c → b ≠ c →
      pos a < pos b → pos b < pos c →
      ¬ D.crossSystem.crosses s(v, b) s(a, c) := by
    intro a b c hva hvb hvc hab hac hbc hpos_ab hpos_bc hcr
    let T : Finset (Sym2 (Fin n)) := {s(v, a), s(v, c), s(a, c)}
    let T' : Finset (Sym2 (Fin n)) := {s(b, a), s(b, c), s(a, c)}
    have hT_euler : ∀ u : Fin n, Even (edgeDegree T u) := triangle_eulerian_unordered hva hvc hac
    have hT'_euler : ∀ u : Fin n, Even (edgeDegree T' u) := triangle_eulerian_unordered hab.symm hbc hac
    -- Step A: edgeSetAboveParity D T' (D.θ v, D.r v) = true (γ avoids T' on ALL of [0, 1]!)
    have hpar_v : D.edgeSetAboveParity T' (D.θ v, D.r v) = true := by
      have hav_T' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T' (γ t) := by
        intro t ht hon
        by_cases h1 : t = 1
        · subst h1; rw [h1_v] at hon
          exact D.vertex_not_on_triangle_edges hvb hva hvc hon
        · apply havoid t ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
          rcases hon with ⟨i, j, hij, _, hon_ij⟩
          exact Or.inr ⟨i, j, hij, hon_ij⟩
      have hc := D.eulerian_aboveParity_path_const T' hT'_euler hcont hav_T' 1 ⟨zero_le_one, le_rfl⟩
      rw [h1_v] at hc
      exact hc.trans (D.triangle_aboveParity_pole_unordered hab.symm hbc hac (γ 0) |>.1 h0_orig)
    -- Step B: edgeSetAboveParity D T (bp s₀) = true (γ avoids T on [0, t₀]!)
    have hpar_s0 : D.edgeSetAboveParity T (bp s₀) = true := by
      let γ0 : ℝ → ℝ × ℝ := fun u => γ (u * t₀)
      have hcont0 : ContinuousOn γ0 (Set.Icc 0 1) :=
        hcont.comp (continuousOn_id.mul continuousOn_const)
          (fun u hu => ⟨mul_nonneg hu.1 ht₀.1, by nlinarith [hu.2, ht₀.1, ht₀.2]⟩)
      have hav0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ D.OnEdgeSet T (γ0 u) := by
        intro u hu ⟨i, j, hij, _, hon_ij⟩
        apply havoid (u * t₀) ⟨mul_nonneg hu.1 ht₀.1, by nlinarith [hu.2, ht₀.1, ht₀.2]⟩
        exact Or.inr ⟨i, j, hij, hon_ij⟩
      have hc := D.eulerian_aboveParity_path_const T hT_euler hcont0 hav0 1 ⟨zero_le_one, le_rfl⟩
      simp only [γ0, one_mul, zero_mul] at hc
      rw [show bp s₀ = γ t₀ from hs₀_eq]
      exact hc.trans (D.triangle_aboveParity_pole_unordered hva hvc hac (γ 0) |>.1 h0_orig)
    -- Step C: Walk CCW along bp from s₀ to s₀ + pos b => parity(bp(s b)) = false!
    have hpar_pb : D.edgeSetAboveParity T (bp (s b)) = false :=
      D.bp_parity_flip_across_spoke hva hvb hvc hac hδ_x hδ_y hδx_lo hδx_hi hbox_non
        hs₀_in hs_lt hs_gt hs_range hbp_on_inc hs₀_ne hpos_ab hpos_bc hpar_s0
    -- Step D: Follow edge s(v, b) from bp(s b) to (D.θ b, D.r b) => parity(b) = true!
    have hpar_b : D.edgeSetAboveParity T (D.θ b, D.r b) = true :=
      D.edge_vb_parity_flip_origin hva hvb hvc hab hac hbc hδ_x hbox_non hbox_R hbox_L
        hs_lt hs_gt hcr hpar_pb
    -- Step E: Contradiction with triangle_aboveParity_opp_across_crossing!
    exact D.triangle_aboveParity_opp_across_crossing hcr (hpar_b.trans hpar_v.symm)
  -- Assemble IsValidNeighborCut D.crossSystem v ord!
  refine ⟨ord, hord_ne, ?_, ?_⟩
  · intro i j k hij hjk
    have hni := hord_ne i; have hnj := hord_ne j; have hnk := hord_ne k
    have hij' : ord i ≠ ord j := fun h => ne_of_lt hij (ord.injective h)
    have hik' : ord i ≠ ord k := fun h => ne_of_lt (lt_trans hij hjk) (ord.injective h)
    have hjk' : ord j ≠ ord k := fun h => ne_of_lt hjk (ord.injective h)
    have hno := hnomid hni.symm hnj.symm hnk.symm hij' hik' hjk' (hord_mono i j hij) (hord_mono j k hjk)
    obtain ⟨hor, _, hne13, _⟩ := D.four_distinct_exact_one_crossing hni.symm hnj.symm hnk.symm hij' hik' hjk'
    refine ⟨?_, hne13, hno⟩
    rcases hor with h1 | h2 | h3
    · exact Or.inl h1
    · exact absurd h2 hno
    · exact Or.inr h3
  · intro a b c d hab hbc hcd
    have hva : v ≠ ord a := (hord_ne a).symm
    have hvb : v ≠ ord b := (hord_ne b).symm
    have hvc : v ≠ ord c := (hord_ne c).symm
    have hvd : v ≠ ord d := (hord_ne d).symm
    have hab' : ord a ≠ ord b := fun h => ne_of_lt hab (ord.injective h)
    have hac' : ord a ≠ ord c := fun h => ne_of_lt (lt_trans hab hbc) (ord.injective h)
    have had' : ord a ≠ ord d := fun h => ne_of_lt (lt_trans (lt_trans hab hbc) hcd) (ord.injective h)
    have hbc' : ord b ≠ ord c := fun h => ne_of_lt hbc (ord.injective h)
    have hbd' : ord b ≠ ord d := fun h => ne_of_lt (lt_trans hbc hcd) (ord.injective h)
    have hcd' : ord c ≠ ord d := fun h => ne_of_lt hcd (ord.injective h)
    have hccw_hyp : ∃ s' : Fin n → ℝ,
        (∀ x y : Fin n, x ≠ v → y ≠ v → x ≠ y → s' x ≠ s' y) ∧
        (∀ x y : Fin n, x ≠ v → y ≠ v → (hxv : x < v) → (hyv : y < v) → (hxy : x < y) →
          (s' x < s' y ↔ D.triOrient x y v hxy hyv = true)) ∧
        (∀ x y : Fin n, x ≠ v → y ≠ v → (hvx : v < x) → (hvy : v < y) → (hxy : x < y) →
          (s' x < s' y ↔ D.triOrient v x y hvx hxy = false)) ∧
        (∀ x y : Fin n, x < v → v < y → s' x < s' y) ∧
        ∃ s₀' : ℝ, s₀' ≠ s' (ord a) ∧ s₀' ≠ s' (ord b) ∧ s₀' ≠ s' (ord c) ∧ s₀' ≠ s' (ord d) ∧
          let pos' (u : Fin n) : ℝ := if s₀' < s' u then s' u - s₀' else s' u - s₀' + 4
          pos' (ord a) < pos' (ord b) ∧ pos' (ord b) < pos' (ord c) ∧ pos' (ord c) < pos' (ord d) ∧
          ∀ u ∈ ({ord a, ord b, ord c, ord d} : Finset (Fin n)), 0 < s' u ∧ s' u < 4 ∧ 0 ≤ s₀' ∧ s₀' < 4 := by
      refine ⟨s, hs_inj, hs_R_ord, hs_L_ord, hs_RL_ord, s₀,
        hs₀_ne (ord a) (hord_ne a), hs₀_ne (ord b) (hord_ne b),
        hs₀_ne (ord c) (hord_ne c), hs₀_ne (ord d) (hord_ne d),
        hord_mono a b hab, hord_mono b c hbc, hord_mono c d hcd, ?_⟩
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨(hs_range _ (hord_ne a)).1, (hs_range _ (hord_ne a)).2, hs₀_in.1, hs₀_in.2⟩
      · exact ⟨(hs_range _ (hord_ne b)).1, (hs_range _ (hord_ne b)).2, hs₀_in.1, hs₀_in.2⟩
      · exact ⟨(hs_range _ (hord_ne c)).1, (hs_range _ (hord_ne c)).2, hs₀_in.1, hs₀_in.2⟩
      · exact ⟨(hs_range _ (hord_ne d)).1, (hs_range _ (hord_ne d)).2, hs₀_in.1, hs₀_in.2⟩
    exact D.cut_laws_of_ccw_shift hva hvb hvc hvd hab' hac' had' hbc' hbd' hcd' hccw_hyp
      (hnomid hva hvb hvc hab' hac' hbc' (hord_mono a b hab) (hord_mono b c hbc))
      (hnomid hva hvb hvd hab' had' hbd' (hord_mono a b hab) (hord_mono b d (lt_trans hbc hcd)))
      (hnomid hva hvc hvd hac' had' hcd' (hord_mono a c (lt_trans hab hbc)) (hord_mono c d hcd))
      (hnomid hvb hvc hvd hbc' hbd' hcd' (hord_mono b c hbc) (hord_mono c d hcd))

/-- Main bridge theorem for Sections 1–3: every vertex `v` incident with the cell of either pole
    `P ∈ {.origin, .infinity}` admits a valid neighbor cut `ord : Fin (n - 1) ↪ Fin n`. -/
theorem PolarGTDrawing.polar_cut_is_valid_neighbor_cut {n : ℕ} (D : PolarGTDrawing n)
    (P : Pole) {v : Fin n} (hv : D.IncidentWithPoleCell P v) :
    ∃ ord : Fin (n - 1) ↪ Fin n, IsValidNeighborCut D.crossSystem v ord := by
  cases P with
  | origin => exact D.polar_cut_is_valid_neighbor_cut_origin hv
  | infinity =>
    obtain ⟨ord, hcut⟩ := D.invert.polar_cut_is_valid_neighbor_cut_origin
      ((D.invert_incidentWithPoleCell_origin v).mpr hv)
    refine ⟨ord, hcut.1, ?_, ?_⟩
    · intro i j k hij hjk
      simpa only [D.invert_sameCrossings _ _] using hcut.2.1 i j k hij hjk
    · intro a b c d hab hbc hcd
      simpa only [D.invert_sameCrossings _ _] using hcut.2.2 a b c d hab hbc hcd

end GeneralizedTwistedDrawings
