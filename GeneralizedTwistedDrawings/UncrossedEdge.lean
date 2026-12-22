/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

@[expose] public section

namespace GeneralizedTwistedDrawings

/-!
# Section 2: Uncrossed Edges at a Cut Vertex

Proves `pole_vertex_uncrossed_edges_combinatorial` (Auxiliary 3): for every `n ≥ 3`, every
`LocallyTwisted5` crossing system `C`, and every vertex `v` equipped with a valid linear neighbor
cut `ord`, the induced directed graph `cutDigraphEdge C v ord` on `Fin (n - 1)` is acyclic, its
sinks correspond bijectively to the uncrossed edges at `v`, and `v` has either 1 or 2 uncrossed
incident edges.
-/

private lemma ord_surj_ne {n : ℕ} {v : Fin n} (ord : Fin (n - 1) ↪ Fin n)
    (hne : ∀ i : Fin (n - 1), ord i ≠ v) (u : Fin n) (hu : u ≠ v) :
    ∃ i : Fin (n - 1), ord i = u := by
  have hsub : Finset.univ.image ord ⊆ Finset.univ.erase v := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨hne i, Finset.mem_univ _⟩
  have hcard : (Finset.univ.image ord).card = (Finset.univ.erase v).card := by
    rw [Finset.card_image_of_injective _ ord.injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have heq : Finset.univ.image ord = Finset.univ.erase v :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hu_mem : u ∈ Finset.univ.image ord := by
    rw [heq]; exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
  rcases Finset.mem_image.mp hu_mem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private lemma left_indep {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord)
    {i j k₁ k₂ : Fin (n - 1)} (hi₁ : i < k₁) (hk₁ : k₁ < j) (hi₂ : i < k₂) (hk₂ : k₂ < j) :
    C.crosses s(v, ord i) s(ord k₁, ord j) ↔ C.crosses s(v, ord i) s(ord k₂, ord j) := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (hord.2.2 i k₁ k₂ j hi₁ hlt hk₂).1
  · exact Iff.rfl
  · exact (hord.2.2 i k₂ k₁ j hi₂ hgt hk₁).1.symm

private lemma right_indep {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord)
    {i j k₁ k₂ : Fin (n - 1)} (hi₁ : i < k₁) (hk₁ : k₁ < j) (hi₂ : i < k₂) (hk₂ : k₂ < j) :
    C.crosses s(v, ord j) s(ord i, ord k₁) ↔ C.crosses s(v, ord j) s(ord i, ord k₂) := by
  have h1 := hord.2.1 i k₁ j hi₁ hk₁
  have h2 := hord.2.1 i k₂ j hi₂ hk₂
  have hL := left_indep hord hi₁ hk₁ hi₂ hk₂
  constructor
  · intro hr
    have hnl₁ : ¬ C.crosses s(v, ord i) s(ord k₁, ord j) := fun hl => h1.2.1 ⟨hl, hr⟩
    have hnl₂ : ¬ C.crosses s(v, ord i) s(ord k₂, ord j) := fun hl => hnl₁ (hL.mpr hl)
    exact h2.1.resolve_left hnl₂
  · intro hr
    have hnl₂ : ¬ C.crosses s(v, ord i) s(ord k₂, ord j) := fun hl => h2.2.1 ⟨hl, hr⟩
    have hnl₁ : ¬ C.crosses s(v, ord i) s(ord k₁, ord j) := fun hl => hnl₂ (hL.mp hl)
    exact h1.1.resolve_left hnl₁

private lemma cutDigraphEdge_nonconsec {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} {x y : Fin (n - 1)} (h : cutDigraphEdge C v ord x y) :
    x.1 + 2 ≤ y.1 ∨ y.1 + 2 ≤ x.1 := by
  rcases h with ⟨k, h1, h2, _⟩ | ⟨k, h1, h2, _⟩
  · left; exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt h1) h2)
  · right; exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt h1) h2)

private lemma cutDigraphEdge_irrefl {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} (x : Fin (n - 1)) : ¬ cutDigraphEdge C v ord x x := by
  intro h
  rcases cutDigraphEdge_nonconsec h with h1 | h2 <;> omega

private lemma cutDigraphEdge_asymm {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord)
    {x y : Fin (n - 1)} (hxy : cutDigraphEdge C v ord x y) (hyx : cutDigraphEdge C v ord y x) :
    False := by
  rcases hxy with ⟨k₁, hx₁, hy₁, hcr₁⟩ | ⟨k₁, hy₁, hx₁, hcr₁⟩
  · rcases hyx with ⟨k₂, hy₂, hx₂, _⟩ | ⟨k₂, hx₂, hy₂, hcr₂⟩
    · exact lt_asymm (lt_trans hx₁ hy₁) (lt_trans hy₂ hx₂)
    · have hcr₂' := (right_indep hord hx₂ hy₂ hx₁ hy₁).mp hcr₂
      exact (hord.2.1 x k₁ y hx₁ hy₁).2.1 ⟨hcr₁, hcr₂'⟩
  · rcases hyx with ⟨k₂, hy₂, hx₂, hcr₂⟩ | ⟨k₂, hx₂, hy₂, _⟩
    · have hcr₁' := (right_indep hord hy₁ hx₁ hy₂ hx₂).mp hcr₁
      exact (hord.2.1 y k₂ x hy₂ hx₂).2.1 ⟨hcr₂, hcr₁'⟩
    · exact lt_asymm (lt_trans hy₁ hx₁) (lt_trans hx₂ hy₂)

private lemma cutDigraphEdge_total_nonconsec {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord)
    {x y : Fin (n - 1)} (hxy : x.1 + 2 ≤ y.1) :
    cutDigraphEdge C v ord x y ∨ cutDigraphEdge C v ord y x := by
  let k : Fin (n - 1) := ⟨x.1 + 1, by omega⟩
  have hxk : x < k := by simp [k, Fin.lt_def]
  have hky : k < y := by simp [k, Fin.lt_def]; omega
  rcases (hord.2.1 x k y hxk hky).1 with hL | hR
  · exact Or.inl (Or.inl ⟨k, hxk, hky, hL⟩)
  · exact Or.inr (Or.inr ⟨k, hxk, hky, hR⟩)

private lemma cutDigraphEdge_lt_iff {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord)
    {x k y : Fin (n - 1)} (hxk : x < k) (hky : k < y) :
    cutDigraphEdge C v ord x y ↔ C.crosses s(v, ord x) s(ord k, ord y) := by
  constructor
  · rintro (⟨k', h1, h2, hcr⟩ | ⟨k', h1, h2, _⟩)
    · exact (left_indep hord h1 h2 hxk hky).mp hcr
    · exact absurd (lt_trans hxk hky) (lt_asymm (lt_trans h1 h2))
  · intro hcr
    exact Or.inl ⟨k, hxk, hky, hcr⟩

private lemma cutDigraphEdge_gt_iff {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord)
    {x k y : Fin (n - 1)} (hxk : x < k) (hky : k < y) :
    cutDigraphEdge C v ord y x ↔ C.crosses s(v, ord y) s(ord x, ord k) := by
  constructor
  · rintro (⟨k', h1, h2, _⟩ | ⟨k', h1, h2, hcr⟩)
    · exact absurd (lt_trans hxk hky) (lt_asymm (lt_trans h1 h2))
    · exact (right_indep hord h1 h2 hxk hky).mp hcr
  · intro hcr
    exact Or.inr ⟨k, hxk, hky, hcr⟩

private lemma sink_iff_uncrossed {n : ℕ} {C : CrossSystem n} {v : Fin n}
    {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord)
    (i : Fin (n - 1)) :
    IsUncrossed C v (ord i) ↔ ∀ j : Fin (n - 1), ¬ cutDigraphEdge C v ord i j := by
  constructor
  · intro hunc j hdir
    rcases hdir with ⟨k, _, _, hcr⟩ | ⟨k, _, _, hcr⟩
    · exact hunc.2 _ hcr
    · exact hunc.2 _ hcr
  · intro hsink
    refine ⟨(hord.1 i).symm, ?_⟩
    intro e hcr
    induction e using Sym2.ind with
    | _ u₁ u₂ =>
      have hne12 : u₁ ≠ u₂ := fun h => (C.nondeg hcr).2 (Sym2.mk_isDiag_iff.mpr h)
      have hdisj := C.disjoint hcr
      have hu₁v : u₁ ≠ v := fun h => hdisj v ⟨by simp, by simp [h]⟩
      have hu₂v : u₂ ≠ v := fun h => hdisj v ⟨by simp, by simp [h]⟩
      have hu₁i : u₁ ≠ ord i := fun h => hdisj (ord i) ⟨by simp, by simp [h]⟩
      have hu₂i : u₂ ≠ ord i := fun h => hdisj (ord i) ⟨by simp, by simp [h]⟩
      obtain ⟨j₁, hj₁⟩ := ord_surj_ne ord hord.1 u₁ hu₁v
      obtain ⟨j₂, hj₂⟩ := ord_surj_ne ord hord.1 u₂ hu₂v
      subst hj₁; subst hj₂
      have hjne : j₁ ≠ j₂ := fun h => hne12 (congr_arg ord h)
      have hj₁i : j₁ ≠ i := fun h => hu₁i (congr_arg ord h)
      have hj₂i : j₂ ≠ i := fun h => hu₂i (congr_arg ord h)
      have hord_lt : ∀ j₁ j₂ : Fin (n - 1), j₁ < j₂ → j₁ ≠ i → j₂ ≠ i →
          ¬ C.crosses s(v, ord i) s(ord j₁, ord j₂) := by
        intro j₁ j₂ hlt hj₁i hj₂i hcr'
        rcases lt_trichotomy i j₁ with hil | rfl | hig
        · exact hsink j₂ (Or.inl ⟨j₁, hil, hlt, hcr'⟩)
        · exact hj₁i rfl
        · rcases lt_trichotomy i j₂ with hmid | rfl | hgt
          · exact (hord.2.1 j₁ i j₂ hig hmid).2.2 hcr'
          · exact hj₂i rfl
          · exact hsink j₁ (Or.inr ⟨j₂, hlt, hgt, hcr'⟩)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · exact hord_lt j₁ j₂ hlt hj₁i hj₂i hcr
      · rw [Sym2.eq_swap (a := ord j₁) (b := ord j₂)] at hcr
        exact hord_lt j₂ j₁ hgt hj₂i hj₁i hcr

private lemma pair_mem_three_matchings {α : Type*} [DecidableEq α]
    {i₁ i₂ i₃ i₄ a b c d : α}
    (ha : a = i₁ ∨ a = i₂ ∨ a = i₃ ∨ a = i₄)
    (hb : b = i₁ ∨ b = i₂ ∨ b = i₃ ∨ b = i₄)
    (hc : c = i₁ ∨ c = i₂ ∨ c = i₃ ∨ c = i₄)
    (hd : d = i₁ ∨ d = i₂ ∨ d = i₃ ∨ d = i₄)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (s(a, b) = s(i₁, i₄) ∧ s(c, d) = s(i₂, i₃)) ∨
    (s(a, b) = s(i₂, i₃) ∧ s(c, d) = s(i₁, i₄)) ∨
    (s(a, b) = s(i₁, i₂) ∧ s(c, d) = s(i₃, i₄)) ∨
    (s(a, b) = s(i₃, i₄) ∧ s(c, d) = s(i₁, i₂)) ∨
    (s(a, b) = s(i₁, i₃) ∧ s(c, d) = s(i₂, i₄)) ∨
    (s(a, b) = s(i₂, i₄) ∧ s(c, d) = s(i₁, i₃)) := by
  have htwo : ∀ {u v p q : α}, u ≠ v → (u = p ∨ u = q) → (v = p ∨ v = q) → s(u, v) = s(p, q) := by
    intro u v p q huv hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv
  have hmain : ∀ {a b c d : α},
      a = i₁ → (b = i₂ ∨ b = i₃ ∨ b = i₄) →
      (c = i₂ ∨ c = i₃ ∨ c = i₄) → (d = i₂ ∨ d = i₃ ∨ d = i₄) →
      b ≠ c → b ≠ d → c ≠ d →
      (s(a, b) = s(i₁, i₄) ∧ s(c, d) = s(i₂, i₃)) ∨
      (s(a, b) = s(i₁, i₂) ∧ s(c, d) = s(i₃, i₄)) ∨
      (s(a, b) = s(i₁, i₃) ∧ s(c, d) = s(i₂, i₄)) := by
    intro a b c d rfl hb' hc' hd' hbc' hbd' hcd'
    rcases hb' with rfl | rfl | rfl
    · right; left; exact ⟨rfl, htwo hcd' (hc'.resolve_left hbc'.symm) (hd'.resolve_left hbd'.symm)⟩
    · right; right
      refine ⟨rfl, htwo hcd' ?_ ?_⟩
      · rcases hc' with h | h | h
        · exact Or.inl h
        · exact absurd h hbc'.symm
        · exact Or.inr h
      · rcases hd' with h | h | h
        · exact Or.inl h
        · exact absurd h hbd'.symm
        · exact Or.inr h
    · left
      refine ⟨rfl, htwo hcd' ?_ ?_⟩
      · rcases hc' with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hbc'.symm
      · rcases hd' with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hbd'.symm
  have hi1 : a = i₁ ∨ b = i₁ ∨ c = i₁ ∨ d = i₁ := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3, h4⟩
    have hsub : ({a, b, c, d} : Finset α) ⊆ {i₂, i₃, i₄} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha.resolve_left h1
      · exact hb.resolve_left h2
      · exact hc.resolve_left h3
      · exact hd.resolve_left h4
    have hcard4 : ({a, b, c, d} : Finset α).card = 4 := by
      simp [hab, hac, had, hbc, hbd, hcd]
    have hcard3 : ({i₂, i₃, i₄} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))
    have hle := Finset.card_le_card hsub
    omega
  rcases hi1 with rfl | rfl | rfl | rfl
  · rcases hmain rfl (hb.resolve_left hab.symm) (hc.resolve_left hac.symm) (hd.resolve_left had.symm)
        hbc hbd hcd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases hmain rfl (ha.resolve_left hab) (hc.resolve_left hbc.symm) (hd.resolve_left hbd.symm)
        hac had hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Sym2.eq_swap.trans h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap.trans h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap.trans h1, h2⟩))))
  · rcases hmain rfl (hd.resolve_left hcd.symm) (ha.resolve_left hac) (hb.resolve_left hbc)
        had.symm hbd.symm hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
  · rcases hmain rfl (hc.resolve_left hcd) (ha.resolve_left had) (hb.resolve_left hbd)
        hac.symm hbc.symm hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, Sym2.eq_swap.trans h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, Sym2.eq_swap.trans h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, Sym2.eq_swap.trans h1⟩))))

private lemma five_elem_max_cross_deg_contradiction {n : ℕ} {C : CrossSystem n}
    (hC : LocallyTwisted5 C) (pts : Fin 5 → Fin n) (hpts_inj : Function.Injective pts)
    (hS_cross :
      C.crosses s(pts 0, pts 1) s(pts 2, pts 3) ∧
      C.crosses s(pts 0, pts 1) s(pts 2, pts 4) ∧
      C.crosses s(pts 0, pts 4) s(pts 1, pts 3) ∧
      C.crosses s(pts 0, pts 2) s(pts 3, pts 4) ∧
      C.crosses s(pts 1, pts 2) s(pts 3, pts 4)) :
    False := by
  let S : Finset (Fin n) := Finset.univ.image pts
  have hScard : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨f, hfS, hftw⟩ := hC S hScard
  have hf_pts : ∀ i : Fin 5, ∃ j : Fin 5, f i = pts j := by
    intro i
    rcases Finset.mem_image.mp (hfS i) with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  choose g hg using hf_pts
  have hg_inj : Function.Injective g := fun i j hij =>
    f.injective (by rw [hg i, hg j, hij])
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  -- Any two crossing pairs on the same 4-subset of Fin 5 must coincide (by hftw uniqueness)
  have hpair_uniq : ∀ (i₁ i₂ i₃ i₄ : Fin 5), i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
      ∀ (a₁ b₁ c₁ d₁ : Fin 5),
        (a₁ = i₁ ∨ a₁ = i₂ ∨ a₁ = i₃ ∨ a₁ = i₄) →
        (b₁ = i₁ ∨ b₁ = i₂ ∨ b₁ = i₃ ∨ b₁ = i₄) →
        (c₁ = i₁ ∨ c₁ = i₂ ∨ c₁ = i₃ ∨ c₁ = i₄) →
        (d₁ = i₁ ∨ d₁ = i₂ ∨ d₁ = i₃ ∨ d₁ = i₄) →
        C.crosses s(f a₁, f b₁) s(f c₁, f d₁) →
        (s(a₁, b₁) = s(i₁, i₄) ∧ s(c₁, d₁) = s(i₂, i₃)) ∨
        (s(a₁, b₁) = s(i₂, i₃) ∧ s(c₁, d₁) = s(i₁, i₄)) := by
    intro i₁ i₂ i₃ i₄ h12 h23 h34 a₁ b₁ c₁ d₁ ha hb hc hd hcr
    have htw := hftw i₁ i₂ i₃ i₄ h12 h23 h34
    have hdisj := C.disjoint hcr
    have hnd := C.nondeg hcr
    have hab' : a₁ ≠ b₁ := fun h => hnd.1 (Sym2.mk_isDiag_iff.mpr (congr_arg f h))
    have hcd' : c₁ ≠ d₁ := fun h => hnd.2 (Sym2.mk_isDiag_iff.mpr (congr_arg f h))
    have hac' : a₁ ≠ c₁ := fun h => hdisj (f a₁) ⟨by simp, by simp [h]⟩
    have had' : a₁ ≠ d₁ := fun h => hdisj (f a₁) ⟨by simp, by simp [h]⟩
    have hbc' : b₁ ≠ c₁ := fun h => hdisj (f b₁) ⟨by simp, by simp [h]⟩
    have hbd' : b₁ ≠ d₁ := fun h => hdisj (f b₁) ⟨by simp, by simp [h]⟩
    have h3 := pair_mem_three_matchings ha hb hc hd hab' hac' had' hbc' hbd' hcd'
    have map_f : ∀ {u₁ v₁ u₂ v₂ : Fin 5}, s(u₁, v₁) = s(u₂, v₂) →
        s(f u₁, f v₁) = s(f u₂, f v₂) := fun h => congr_arg (Sym2.map f) h
    rcases h3 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (map_f h1 ▸ map_f h2 ▸ hcr) htw.2.1
    · exact absurd (map_f h2 ▸ map_f h1 ▸ C.symm hcr) htw.2.1
    · exact absurd (map_f h1 ▸ map_f h2 ▸ hcr) htw.2.2
    · exact absurd (map_f h2 ▸ map_f h1 ▸ C.symm hcr) htw.2.2
  have huniq4 : ∀ (o : Fin 5) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin 5),
      a₁ ≠ o → b₁ ≠ o → c₁ ≠ o → d₁ ≠ o →
      a₂ ≠ o → b₂ ≠ o → c₂ ≠ o → d₂ ≠ o →
      C.crosses s(pts a₁, pts b₁) s(pts c₁, pts d₁) →
      C.crosses s(pts a₂, pts b₂) s(pts c₂, pts d₂) →
      (s(a₁, b₁) = s(a₂, b₂) ∧ s(c₁, d₁) = s(c₂, d₂)) ∨
      (s(a₁, b₁) = s(c₂, d₂) ∧ s(c₁, d₁) = s(a₂, b₂)) := by
    intro o a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2 hcrA hcrB
    obtain ⟨io, hio⟩ := hg_surj o
    obtain ⟨ia₁, hia₁⟩ := hg_surj a₁; obtain ⟨ib₁, hib₁⟩ := hg_surj b₁
    obtain ⟨ic₁, hic₁⟩ := hg_surj c₁; obtain ⟨id₁, hid₁⟩ := hg_surj d₁
    obtain ⟨ia₂, hia₂⟩ := hg_surj a₂; obtain ⟨ib₂, hib₂⟩ := hg_surj b₂
    obtain ⟨ic₂, hic₂⟩ := hg_surj c₂; obtain ⟨id₂, hid₂⟩ := hg_surj d₂
    have h4 : ∃ i₁ i₂ i₃ i₄ : Fin 5, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
        ∀ u : Fin 5, u ≠ io → u = i₁ ∨ u = i₂ ∨ u = i₃ ∨ u = i₄ := by
      have hall5 : ∀ u : Fin 5, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := fun u => by
        fin_cases u <;> simp
      fin_cases io
      · exact ⟨1, 2, 3, 4, by decide, by decide, by decide, fun u hu => (hall5 u).resolve_left hu⟩
      · exact ⟨0, 2, 3, 4, by decide, by decide, by decide, fun u hu => by
          rcases hall5 u with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hu | simp⟩
      · exact ⟨0, 1, 3, 4, by decide, by decide, by decide, fun u hu => by
          rcases hall5 u with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hu | simp⟩
      · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, fun u hu => by
          rcases hall5 u with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hu | simp⟩
      · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, fun u hu => by
          rcases hall5 u with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hu | simp⟩
    rcases h4 with ⟨i₁, i₂, i₃, i₄, h12, h23, h34, hall⟩
    have lift_ne : ∀ {x ix : Fin 5}, g ix = x → x ≠ o → ix ≠ io :=
      fun hgx hxo h => hxo (by rw [← hgx, ← hio, h])
    have hcrA' : C.crosses s(f ia₁, f ib₁) s(f ic₁, f id₁) := by
      simpa [hg, hia₁, hib₁, hic₁, hid₁] using hcrA
    have hcrB' : C.crosses s(f ia₂, f ib₂) s(f ic₂, f id₂) := by
      simpa [hg, hia₂, hib₂, hic₂, hid₂] using hcrB
    have hA := hpair_uniq i₁ i₂ i₃ i₄ h12 h23 h34 ia₁ ib₁ ic₁ id₁
      (hall _ (lift_ne hia₁ ha1)) (hall _ (lift_ne hib₁ hb1))
      (hall _ (lift_ne hic₁ hc1)) (hall _ (lift_ne hid₁ hd1)) hcrA'
    have hB := hpair_uniq i₁ i₂ i₃ i₄ h12 h23 h34 ia₂ ib₂ ic₂ id₂
      (hall _ (lift_ne hia₂ ha2)) (hall _ (lift_ne hib₂ hb2))
      (hall _ (lift_ne hic₂ hc2)) (hall _ (lift_ne hid₂ hd2)) hcrB'
    have map_g : ∀ {u₁ v₁ u₂ v₂ : Fin 5}, s(u₁, v₁) = s(u₂, v₂) →
        s(g u₁, g v₁) = s(g u₂, g v₂) := fun h => congr_arg (Sym2.map g) h
    rcases hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩ <;> rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩
    · left
      exact ⟨by rw [← hia₁, ← hib₁, ← hia₂, ← hib₂]; exact map_g (hA1.trans hB1.symm),
             by rw [← hic₁, ← hid₁, ← hic₂, ← hid₂]; exact map_g (hA2.trans hB2.symm)⟩
    · right
      exact ⟨by rw [← hia₁, ← hib₁, ← hic₂, ← hid₂]; exact map_g (hA1.trans hB2.symm),
             by rw [← hic₁, ← hid₁, ← hia₂, ← hib₂]; exact map_g (hA2.trans hB1.symm)⟩
    · right
      exact ⟨by rw [← hia₁, ← hib₁, ← hic₂, ← hid₂]; exact map_g (hA1.trans hB2.symm),
             by rw [← hic₁, ← hid₁, ← hia₂, ← hib₂]; exact map_g (hA2.trans hB1.symm)⟩
    · left
      exact ⟨by rw [← hia₁, ← hib₁, ← hia₂, ← hib₂]; exact map_g (hA1.trans hB1.symm),
             by rw [← hic₁, ← hid₁, ← hic₂, ← hid₂]; exact map_g (hA2.trans hB2.symm)⟩
  have h_only5 : ∀ x y z w : Fin 5, C.crosses s(pts x, pts y) s(pts z, pts w) →
      (s(x, y) = s(0, 1) ∧ s(z, w) = s(2, 3)) ∨ (s(x, y) = s(2, 3) ∧ s(z, w) = s(0, 1)) ∨
      (s(x, y) = s(0, 1) ∧ s(z, w) = s(2, 4)) ∨ (s(x, y) = s(2, 4) ∧ s(z, w) = s(0, 1)) ∨
      (s(x, y) = s(0, 4) ∧ s(z, w) = s(1, 3)) ∨ (s(x, y) = s(1, 3) ∧ s(z, w) = s(0, 4)) ∨
      (s(x, y) = s(0, 2) ∧ s(z, w) = s(3, 4)) ∨ (s(x, y) = s(3, 4) ∧ s(z, w) = s(0, 2)) ∨
      (s(x, y) = s(1, 2) ∧ s(z, w) = s(3, 4)) ∨ (s(x, y) = s(3, 4) ∧ s(z, w) = s(1, 2)) := by
    intro x y z w hcr
    have homit : (x ≠ 4 ∧ y ≠ 4 ∧ z ≠ 4 ∧ w ≠ 4) ∨
        (x ≠ 3 ∧ y ≠ 3 ∧ z ≠ 3 ∧ w ≠ 3) ∨
        (x ≠ 2 ∧ y ≠ 2 ∧ z ≠ 2 ∧ w ≠ 2) ∨
        (x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 ∧ w ≠ 1) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0) := by
      have hcard_le4 : ({x, y, z, w} : Finset (Fin 5)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))
      have hne_univ : ({x, y, z, w} : Finset (Fin 5)) ≠ Finset.univ := by
        intro heq
        have : ({x, y, z, w} : Finset (Fin 5)).card = 5 := by rw [heq]; decide
        omega
      obtain ⟨o, ho⟩ : ∃ o : Fin 5, o ∉ ({x, y, z, w} : Finset (Fin 5)) := by
        by_contra hall
        push Not at hall
        apply hne_univ
        ext u; exact ⟨fun _ => Finset.mem_univ _, fun _ => hall u⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
      rcases ho with ⟨h1, h2, h3, h4⟩
      fin_cases o
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩))
      · exact Or.inr (Or.inl ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩)
      · exact Or.inl ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩
    rcases homit with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rcases huniq4 4 x y z w 0 1 2 3 h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide)
        hcr hS_cross.1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases huniq4 3 x y z w 0 1 2 4 h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide)
        hcr hS_cross.2.1 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases huniq4 2 x y z w 0 4 1 3 h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide)
        hcr hS_cross.2.2.1 with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rcases huniq4 1 x y z w 0 2 3 4 h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide)
        hcr hS_cross.2.2.2.1 with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · rcases huniq4 0 x y z w 1 2 3 4 h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide)
        hcr hS_cross.2.2.2.2 with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
  have hcr04_12 : C.crosses s(pts (g 0), pts (g 4)) s(pts (g 1), pts (g 2)) := by
    rw [← hg 0, ← hg 4, ← hg 1, ← hg 2]
    exact (hftw 0 1 2 4 (by decide) (by decide) (by decide)).1
  have hcr04_13 : C.crosses s(pts (g 0), pts (g 4)) s(pts (g 1), pts (g 3)) := by
    rw [← hg 0, ← hg 4, ← hg 1, ← hg 3]
    exact (hftw 0 1 3 4 (by decide) (by decide) (by decide)).1
  have hcr04_23 : C.crosses s(pts (g 0), pts (g 4)) s(pts (g 2), pts (g 3)) := by
    rw [← hg 0, ← hg 4, ← hg 2, ← hg 3]
    exact (hftw 0 2 3 4 (by decide) (by decide) (by decide)).1
  have h1 := h_only5 _ _ _ _ hcr04_12
  have h2 := h_only5 _ _ _ _ hcr04_13
  have h3 := h_only5 _ _ _ _ hcr04_23
  have hd12 : s(g 1, g 2) ≠ s(g 1, g 3) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h23⟩ | ⟨h13, _⟩
    · exact (by decide : (2 : Fin 5) ≠ 3) (hg_inj h23)
    · exact (by decide : (1 : Fin 5) ≠ 3) (hg_inj h13)
  have hd13 : s(g 1, g 2) ≠ s(g 2, g 3) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h12, _⟩ | ⟨h13, _⟩
    · exact (by decide : (1 : Fin 5) ≠ 2) (hg_inj h12)
    · exact (by decide : (1 : Fin 5) ≠ 3) (hg_inj h13)
  have hd23 : s(g 1, g 3) ≠ s(g 2, g 3) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h12, _⟩ | ⟨_, h32⟩
    · exact (by decide : (1 : Fin 5) ≠ 2) (hg_inj h12)
    · exact (by decide : (3 : Fin 5) ≠ 2) (hg_inj h32)
  let partners5 : Sym2 (Fin 5) → Finset (Sym2 (Fin 5)) := fun e =>
    if e = s(0, 1) then {s(2, 3), s(2, 4)}
    else if e = s(2, 3) then {s(0, 1)}
    else if e = s(2, 4) then {s(0, 1)}
    else if e = s(0, 4) then {s(1, 3)}
    else if e = s(1, 3) then {s(0, 4)}
    else if e = s(0, 2) then {s(3, 4)}
    else if e = s(1, 2) then {s(3, 4)}
    else if e = s(3, 4) then {s(0, 2), s(1, 2)}
    else ∅
  have hpart_mem : ∀ e p : Sym2 (Fin 5),
      ((e = s(0, 1) ∧ p = s(2, 3)) ∨ (e = s(2, 3) ∧ p = s(0, 1)) ∨
       (e = s(0, 1) ∧ p = s(2, 4)) ∨ (e = s(2, 4) ∧ p = s(0, 1)) ∨
       (e = s(0, 4) ∧ p = s(1, 3)) ∨ (e = s(1, 3) ∧ p = s(0, 4)) ∨
       (e = s(0, 2) ∧ p = s(3, 4)) ∨ (e = s(3, 4) ∧ p = s(0, 2)) ∨
       (e = s(1, 2) ∧ p = s(3, 4)) ∨ (e = s(3, 4) ∧ p = s(1, 2))) →
      p ∈ partners5 e := by
    intro e p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hpart_le2 : ∀ e : Sym2 (Fin 5), (partners5 e).card ≤ 2 := by
    intro e
    simp only [partners5]
    split_ifs <;> decide
  have hsub3 : ({s(g 1, g 2), s(g 1, g 3), s(g 2, g 3)} : Finset (Sym2 (Fin 5))) ⊆
      partners5 s(g 0, g 4) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hpart_mem _ _ h1
    · exact hpart_mem _ _ h2
    · exact hpart_mem _ _ h3
  have hcard3 : ({s(g 1, g 2), s(g 1, g 3), s(g 2, g 3)} : Finset (Sym2 (Fin 5))).card = 3 := by
    simp [hd12, hd13, hd23]
  have hle := (Finset.card_le_card hsub3).trans (hpart_le2 _)
  omega

/-- No directed 3-cycle exists in `cutDigraphEdge` (using `LocallyTwisted5` crossing-degree 3 vs 2). -/
private lemma no_dir_triangle {n : ℕ} {C : CrossSystem n} (hC : LocallyTwisted5 C)
    {v : Fin n} {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord)
    {a c e : Fin (n - 1)} (hac : a < c) (hce : c < e) :
    ¬ (cutDigraphEdge C v ord a c ∧ cutDigraphEdge C v ord c e ∧ cutDigraphEdge C v ord e a) ∧
    ¬ (cutDigraphEdge C v ord c a ∧ cutDigraphEdge C v ord e c ∧ cutDigraphEdge C v ord a e) := by
  have hmain : ∀ {a c e : Fin (n - 1)}, a < c → c < e →
      ((cutDigraphEdge C v ord a c ∧ cutDigraphEdge C v ord c e ∧ cutDigraphEdge C v ord e a) ∨
       (cutDigraphEdge C v ord c a ∧ cutDigraphEdge C v ord e c ∧ cutDigraphEdge C v ord a e)) →
      False := by
    intro a c e hac hce hcyc
    have ha2c : a.1 + 2 ≤ c.1 := by
      rcases hcyc with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · rcases cutDigraphEdge_nonconsec h1 with h | h <;> omega
      · rcases cutDigraphEdge_nonconsec h1 with h | h <;> omega
    have hc2e : c.1 + 2 ≤ e.1 := by
      rcases hcyc with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
      · rcases cutDigraphEdge_nonconsec h2 with h | h <;> omega
      · rcases cutDigraphEdge_nonconsec h2 with h | h <;> omega
    let b : Fin (n - 1) := ⟨a.1 + 1, by omega⟩
    let d : Fin (n - 1) := ⟨c.1 + 1, by omega⟩
    have hab : a < b := by simp [b, Fin.lt_def]
    have hbc : b < c := by simp [b, Fin.lt_def]; omega
    have hcd : c < d := by simp [d, Fin.lt_def]
    have hde : d < e := by simp [d, Fin.lt_def]; omega
    have hbd : b < d := lt_trans hbc hcd
    have hbe : b < e := lt_trans hbd hde
    have had : a < d := lt_trans hab hbd
    have hae : a < e := lt_trans had hde
    have hS_cross :
        C.crosses s(ord a, ord b) s(ord c, ord d) ∧
        C.crosses s(ord a, ord b) s(ord c, ord e) ∧
        C.crosses s(ord a, ord e) s(ord b, ord d) ∧
        C.crosses s(ord a, ord c) s(ord d, ord e) ∧
        C.crosses s(ord b, ord c) s(ord d, ord e) := by
      have h_eq : (C.crosses s(v, ord a) s(ord b, ord c) ↔ C.crosses s(v, ord c) s(ord d, ord e)) ∧
          ¬ (C.crosses s(v, ord a) s(ord b, ord c) ↔ C.crosses s(v, ord a) s(ord b, ord e)) := by
        rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have h1' := (cutDigraphEdge_lt_iff hord hab hbc).mp h1
          have h2' := (cutDigraphEdge_lt_iff hord hcd hde).mp h2
          have h3' := (cutDigraphEdge_gt_iff hord hab hbe).mp h3
          have hnl : ¬ C.crosses s(v, ord a) s(ord b, ord e) := fun h =>
            (hord.2.1 a b e hab hbe).2.1 ⟨h, h3'⟩
          exact ⟨⟨fun _ => h2', fun _ => h1'⟩, fun heq => hnl (heq.mp h1')⟩
        · have h1' := (cutDigraphEdge_gt_iff hord hab hbc).mp h1
          have h2' := (cutDigraphEdge_gt_iff hord hcd hde).mp h2
          have h3' := (cutDigraphEdge_lt_iff hord hab hbe).mp h3
          have hnl1 : ¬ C.crosses s(v, ord a) s(ord b, ord c) := fun h =>
            (hord.2.1 a b c hab hbc).2.1 ⟨h, h1'⟩
          have hnl2 : ¬ C.crosses s(v, ord c) s(ord d, ord e) := fun h =>
            (hord.2.1 c d e hcd hde).2.1 ⟨h, h2'⟩
          exact ⟨⟨fun h => absurd h hnl1, fun h => absurd h hnl2⟩, fun heq => hnl1 (heq.mpr h3')⟩
      have h_abce := hord.2.2 a b c e hab hbc (lt_trans hcd hde)
      have h_be_neq : ¬ (C.crosses s(v, ord a) s(ord b, ord c) ↔ C.crosses s(v, ord b) s(ord c, ord e)) := by
        intro heq; exact h_eq.2 (h_abce.2.1 heq).symm
      have h_acde := hord.2.2 a c d e hac hcd hde
      have h_ad_neq : ¬ (C.crosses s(v, ord a) s(ord c, ord d) ↔ C.crosses s(v, ord c) s(ord d, ord e)) := by
        intro heq
        have h1 := h_acde.2.1 heq
        have h2 := left_indep hord hab hbe hac (lt_trans hcd hde)
        have h3 : C.crosses s(v, ord a) s(ord b, ord e) ↔ C.crosses s(v, ord a) s(ord b, ord c) :=
          h2.trans (h1.trans (heq.trans h_eq.1.symm))
        exact h_eq.2 h3.symm
      have h_ad_neq_ac : ¬ (C.crosses s(v, ord a) s(ord b, ord d) ↔ C.crosses s(v, ord a) s(ord b, ord c)) := by
        intro heq
        apply h_ad_neq
        exact (left_indep hord hac hcd hab hbd).trans (heq.trans h_eq.1)
      have h_abcd := hord.2.2 a b c d hab hbc hcd
      have h_bd_neq : ¬ (C.crosses s(v, ord a) s(ord b, ord c) ↔ C.crosses s(v, ord b) s(ord c, ord d)) := by
        intro heq; exact h_ad_neq_ac (h_abcd.2.1 heq)
      have h_bcde := hord.2.2 b c d e hbc hcd hde
      have h_bd_neq_ce : ¬ (C.crosses s(v, ord b) s(ord c, ord d) ↔ C.crosses s(v, ord c) s(ord d, ord e)) := by
        intro heq; exact h_bd_neq (h_eq.1.trans heq.symm)
      have h_abde := hord.2.2 a b d e hab hbd hde
      have h_ad_eq_be : C.crosses s(v, ord a) s(ord b, ord d) ↔ C.crosses s(v, ord b) s(ord d, ord e) := by
        have h_be_indep := left_indep hord hbc (lt_trans hcd hde) hbd hde
        by_cases hacL : C.crosses s(v, ord a) s(ord b, ord c)
        · have h1 : ¬ C.crosses s(v, ord a) s(ord b, ord d) := fun h => h_ad_neq_ac ⟨fun _ => hacL, fun _ => h⟩
          have h2 : ¬ C.crosses s(v, ord b) s(ord c, ord e) := fun h => h_be_neq ⟨fun _ => h, fun _ => hacL⟩
          have h2' : ¬ C.crosses s(v, ord b) s(ord d, ord e) := fun h => h2 (h_be_indep.mpr h)
          exact ⟨fun h => absurd h h1, fun h => absurd h h2'⟩
        · have h1 : C.crosses s(v, ord a) s(ord b, ord d) := by
            by_contra hn1
            exact h_ad_neq_ac ⟨fun h => absurd h hn1, fun h => absurd h hacL⟩
          have h2 : C.crosses s(v, ord b) s(ord c, ord e) := by
            by_contra hn2
            exact h_be_neq ⟨fun h => absurd h hacL, fun h => absurd h hn2⟩
          exact ⟨fun _ => h_be_indep.mp h2, fun _ => h1⟩
      exact ⟨h_abcd.2.2.2 h_bd_neq, h_abce.2.2.2 h_be_neq, h_abde.2.2.1 h_ad_eq_be,
        h_acde.2.2.2 h_ad_neq, h_bcde.2.2.2 h_bd_neq_ce⟩
    let pts : Fin 5 → Fin n := fun i =>
      match i with
      | ⟨0, _⟩ => ord a
      | ⟨1, _⟩ => ord b
      | ⟨2, _⟩ => ord c
      | ⟨3, _⟩ => ord d
      | ⟨4, _⟩ => ord e
    have hpts_inj : Function.Injective pts := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> try rfl
      all_goals
        exfalso
        have h := ord.injective hxy
        first | exact absurd h (ne_of_lt hab) | exact absurd h (ne_of_lt hac)
              | exact absurd h (ne_of_lt had) | exact absurd h (ne_of_lt hae)
              | exact absurd h (ne_of_lt hbc) | exact absurd h (ne_of_lt hbd)
              | exact absurd h (ne_of_lt hbe) | exact absurd h (ne_of_lt hcd)
              | exact absurd h (ne_of_lt hce) | exact absurd h (ne_of_lt hde)
              | exact absurd h.symm (ne_of_lt hab) | exact absurd h.symm (ne_of_lt hac)
              | exact absurd h.symm (ne_of_lt had) | exact absurd h.symm (ne_of_lt hae)
              | exact absurd h.symm (ne_of_lt hbc) | exact absurd h.symm (ne_of_lt hbd)
              | exact absurd h.symm (ne_of_lt hbe) | exact absurd h.symm (ne_of_lt hcd)
              | exact absurd h.symm (ne_of_lt hce) | exact absurd h.symm (ne_of_lt hde)
    exact five_elem_max_cross_deg_contradiction hC pts hpts_inj hS_cross
  exact ⟨fun h => hmain hac hce (Or.inl h), fun h => hmain hac hce (Or.inr h)⟩

private lemma cycNext_val {m : ℕ} (a : Fin m) : (cycNext a).1 = (a.1 + 1) % m := by
  simp only [cycNext]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have hm : a.1 + 1 = m := by omega
    rw [hm, Nat.mod_self]

private lemma cycNext_iterate_val {m : ℕ} (k : ℕ) (a : Fin m) :
    ((cycNext^[k]) a).1 = (a.1 + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt a.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cycNext_val, ih]
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma cycNext_inj {m : ℕ} : Function.Injective (@cycNext m) := by
  intro a b hab
  have h := congr_arg Fin.val hab
  rw [cycNext_val, cycNext_val] at h
  have hmod : ∀ x : ℕ, x < m → (x + 1) % m = if x + 1 < m then x + 1 else 0 := by
    intro x hx; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : x + 1 = m := by omega
      rw [this, Nat.mod_self]
  rw [hmod a.1 a.2, hmod b.1 b.2] at h
  split_ifs at h <;> exact Fin.ext (by omega)

private lemma no_dir_cycle_len {n : ℕ} {C : CrossSystem n} (hC : LocallyTwisted5 C)
    {v : Fin n} {ord : Fin (n - 1) ↪ Fin n} (hord : IsValidNeighborCut C v ord) :
    ∀ m : ℕ, 1 ≤ m →
      ¬ ∃ cyc : Fin m → Fin (n - 1),
        ∀ i : Fin m, cutDigraphEdge C v ord (cyc i) (cyc (cycNext i)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm ⟨cyc, hcyc⟩
    have no_chord : ∀ i j : Fin m, i ≠ j → j ≠ cycNext i → i ≠ cycNext j →
        ¬ cutDigraphEdge C v ord (cyc i) (cyc j) := by
      intro i j hij hji_next hij_next hdir
      let d : ℕ := if j.1 < i.1 then i.1 - j.1 else m - j.1 + i.1
      have hd_ge2 : 2 ≤ d := by
        simp only [d]
        split_ifs with hlt
        · have hne : j.1 + 1 ≠ i.1 := by
            intro heq
            apply hij_next
            ext; rw [cycNext_val, heq, Nat.mod_eq_of_lt i.2]
          omega
        · have hne : ¬ (j.1 + 1 = m ∧ i.1 = 0) := by
            rintro ⟨hj1, hi0⟩
            apply hij_next
            ext; rw [cycNext_val, hj1, Nat.mod_self, hi0]
          have : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
          omega
      have hd_lt : d + 1 < m := by
        simp only [d]
        split_ifs with hlt
        · have hne : ¬ (i.1 + 1 = m ∧ j.1 = 0) := by
            rintro ⟨hi1, hj0⟩
            apply hji_next
            ext; rw [cycNext_val, hi1, Nat.mod_self, hj0]
          omega
        · have hne : i.1 + 1 ≠ j.1 := by
            intro heq
            apply hji_next
            ext; rw [cycNext_val, heq, Nat.mod_eq_of_lt j.2]
          omega
      let cyc' : Fin (d + 1) → Fin (n - 1) :=
        fun k => cyc ⟨(j.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩
      apply ih (d + 1) hd_lt (by omega)
      refine ⟨cyc', ?_⟩
      intro k
      by_cases hlast : k.1 + 1 < d + 1
      · have hnext : cycNext k = ⟨k.1 + 1, hlast⟩ := by simp [cycNext, hlast]
        rw [hnext]
        simp only [cyc']
        have hstep : (⟨(j.1 + (k.1 + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            cycNext ⟨(j.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext
          rw [cycNext_val]
          have hmod : (j.1 + (k.1 + 1)) % m = ((j.1 + k.1) % m + 1) % m := by
            simp [← Nat.add_assoc, Nat.add_mod]
          exact hmod
        rw [hstep]
        exact hcyc _
      · have hk_eq : k.1 = d := by omega
        have hnext : cycNext k = ⟨0, by omega⟩ := by simp [cycNext, hlast]
        rw [hnext]
        simp only [cyc', hk_eq, Nat.add_zero]
        have h_start : (⟨j.1 % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
          ext; exact Nat.mod_eq_of_lt j.2
        have h_end : (⟨(j.1 + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
          ext; simp only [d]
          split_ifs with hlt
          · have : j.1 + (i.1 - j.1) = i.1 := by omega
            rw [this, Nat.mod_eq_of_lt i.2]
          · have : j.1 + (m - j.1 + i.1) = m + i.1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
        rw [h_start, h_end]
        exact hdir
    have hcyc_inj : Function.Injective cyc := by
      intro i j hij_eq
      by_contra hne
      have hne_next1 : j ≠ cycNext i := by
        intro h; have h0 := hcyc i; rw [← h, hij_eq] at h0; exact cutDigraphEdge_irrefl _ h0
      have hne_next2 : i ≠ cycNext j := by
        intro h; have h0 := hcyc j; rw [← h, ← hij_eq] at h0; exact cutDigraphEdge_irrefl _ h0
      have hstep : cutDigraphEdge C v ord (cyc i) (cyc (cycNext j)) := by
        rw [hij_eq]; exact hcyc j
      by_cases h1 : cycNext j = cycNext i
      · exact hne (cycNext_inj h1).symm
      by_cases h2 : i = cycNext (cycNext j)
      · exact cutDigraphEdge_asymm hord (hcyc j) (by rw [← hij_eq, h2]; exact hcyc (cycNext j))
      · exact no_chord i (cycNext j) hne_next2 h1 h2 hstep
    by_cases hm1 : m = 1
    · subst hm1
      have h0 := hcyc ⟨0, by decide⟩
      have hn0 : cycNext (⟨0, by decide⟩ : Fin 1) = ⟨0, by decide⟩ := by decide
      rw [hn0] at h0
      exact cutDigraphEdge_irrefl _ h0
    by_cases hm2 : m = 2
    · subst hm2
      have h0 := hcyc ⟨0, by decide⟩
      have h1 := hcyc ⟨1, by decide⟩
      have hn0 : cycNext (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := by decide
      have hn1 : cycNext (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ := by decide
      rw [hn0] at h0; rw [hn1] at h1
      exact cutDigraphEdge_asymm hord h0 h1
    by_cases hm3 : m = 3
    · subst hm3
      have h0 := hcyc ⟨0, by decide⟩
      have h1 := hcyc ⟨1, by decide⟩
      have h2 := hcyc ⟨2, by decide⟩
      have hn0 : cycNext (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := by decide
      have hn1 : cycNext (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := by decide
      have hn2 : cycNext (⟨2, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := by decide
      rw [hn0] at h0; rw [hn1] at h1; rw [hn2] at h2
      have hne01 : cyc 0 ≠ cyc 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hcyc_inj h)
      have hne02 : cyc 0 ≠ cyc 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hcyc_inj h)
      have hne12 : cyc 1 ≠ cyc 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hcyc_inj h)
      rcases lt_trichotomy (cyc 0) (cyc 1) with h01 | he | h10
      · rcases lt_trichotomy (cyc 1) (cyc 2) with h12 | he | h21
        · exact (no_dir_triangle hC hord h01 h12).1 ⟨h0, h1, h2⟩
        · exact hne12 he
        · rcases lt_trichotomy (cyc 0) (cyc 2) with h02 | he | h20
          · exact (no_dir_triangle hC hord h02 h21).2 ⟨h2, h1, h0⟩
          · exact hne02 he
          · exact (no_dir_triangle hC hord h20 h01).1 ⟨h2, h0, h1⟩
      · exact hne01 he
      · rcases lt_trichotomy (cyc 0) (cyc 2) with h02 | he | h20
        · exact (no_dir_triangle hC hord h10 h02).2 ⟨h0, h2, h1⟩
        · exact hne02 he
        · rcases lt_trichotomy (cyc 1) (cyc 2) with h12 | he | h21
          · exact (no_dir_triangle hC hord h12 h20).1 ⟨h1, h2, h0⟩
          · exact hne12 he
          · exact (no_dir_triangle hC hord h21 h10).2 ⟨h1, h0, h2⟩
    by_cases hm4 : m = 4
    · subst hm4
      have h0 := hcyc ⟨0, by decide⟩
      have h1 := hcyc ⟨1, by decide⟩
      have h2 := hcyc ⟨2, by decide⟩
      have h3 := hcyc ⟨3, by decide⟩
      have hn0 : cycNext (⟨0, by decide⟩ : Fin 4) = ⟨1, by decide⟩ := by decide
      have hn1 : cycNext (⟨1, by decide⟩ : Fin 4) = ⟨2, by decide⟩ := by decide
      have hn2 : cycNext (⟨2, by decide⟩ : Fin 4) = ⟨3, by decide⟩ := by decide
      have hn3 : cycNext (⟨3, by decide⟩ : Fin 4) = ⟨0, by decide⟩ := by decide
      rw [hn0] at h0; rw [hn1] at h1; rw [hn2] at h2; rw [hn3] at h3
      have hcon02 : (cyc 0).1 + 1 = (cyc 2).1 ∨ (cyc 2).1 + 1 = (cyc 0).1 := by
        have hne : cyc 0 ≠ cyc 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (hcyc_inj h)
        have h1' := no_chord 0 2 (by decide) (by decide) (by decide)
        have h2' := no_chord 2 0 (by decide) (by decide) (by decide)
        by_contra hc
        have hne' : (cyc 0).1 ≠ (cyc 2).1 := fun h => hne (Fin.ext h)
        by_cases hlt : (cyc 0).1 < (cyc 2).1
        · rcases cutDigraphEdge_total_nonconsec hord (show (cyc 0).1 + 2 ≤ (cyc 2).1 by omega) with h | h
          · exact h1' h
          · exact h2' h
        · rcases cutDigraphEdge_total_nonconsec hord (show (cyc 2).1 + 2 ≤ (cyc 0).1 by omega) with h | h
          · exact h2' h
          · exact h1' h
      have hcon13 : (cyc 1).1 + 1 = (cyc 3).1 ∨ (cyc 3).1 + 1 = (cyc 1).1 := by
        have hne : cyc 1 ≠ cyc 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (hcyc_inj h)
        have h1' := no_chord 1 3 (by decide) (by decide) (by decide)
        have h2' := no_chord 3 1 (by decide) (by decide) (by decide)
        by_contra hc
        have hne' : (cyc 1).1 ≠ (cyc 3).1 := fun h => hne (Fin.ext h)
        by_cases hlt : (cyc 1).1 < (cyc 3).1
        · rcases cutDigraphEdge_total_nonconsec hord (show (cyc 1).1 + 2 ≤ (cyc 3).1 by omega) with h | h
          · exact h1' h
          · exact h2' h
        · rcases cutDigraphEdge_total_nonconsec hord (show (cyc 3).1 + 2 ≤ (cyc 1).1 by omega) with h | h
          · exact h2' h
          · exact h1' h
      have hcontra4 : ∀ a b c d : Fin (n - 1), a < b → b < c → c < d →
          ((cutDigraphEdge C v ord a c ∧ cutDigraphEdge C v ord b d ∧ cutDigraphEdge C v ord d a) ∨
           (cutDigraphEdge C v ord c a ∧ cutDigraphEdge C v ord d b ∧ cutDigraphEdge C v ord a d)) →
          False := by
        intro a b c d hab hbc hcd h
        have hlaw := (hord.2.2 a b c d hab hbc hcd).2.1
        rcases h with ⟨hac, hbd, hda⟩ | ⟨hca, hdb, had⟩
        · have h1' := (cutDigraphEdge_lt_iff hord hab hbc).mp hac
          have h2' := (cutDigraphEdge_lt_iff hord hbc hcd).mp hbd
          have h3' := (cutDigraphEdge_gt_iff hord hab (lt_trans hbc hcd)).mp hda
          have h4' := (hlaw ⟨fun _ => h2', fun _ => h1'⟩).mpr h1'
          exact (hord.2.1 a b d hab (lt_trans hbc hcd)).2.1 ⟨h4', h3'⟩
        · have h1' := (cutDigraphEdge_gt_iff hord hab hbc).mp hca
          have h2' := (cutDigraphEdge_gt_iff hord hbc hcd).mp hdb
          have h3' := (cutDigraphEdge_lt_iff hord hab (lt_trans hbc hcd)).mp had
          have hnl1 : ¬ C.crosses s(v, ord a) s(ord b, ord c) := fun h =>
            (hord.2.1 a b c hab hbc).2.1 ⟨h, h1'⟩
          have hnl2 : ¬ C.crosses s(v, ord b) s(ord c, ord d) := fun h =>
            (hord.2.1 b c d hbc hcd).2.1 ⟨h, h2'⟩
          have h4' := (hlaw ⟨fun h => absurd h hnl1, fun h => absurd h hnl2⟩).mp h3'
          exact hnl1 h4'
      have hne01 : (cyc 0).1 ≠ (cyc 1).1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hcyc_inj (Fin.ext h))
      have hne03 : (cyc 0).1 ≠ (cyc 3).1 := fun h => (by decide : (0 : Fin 4) ≠ 3) (hcyc_inj (Fin.ext h))
      have hne21 : (cyc 2).1 ≠ (cyc 1).1 := fun h => (by decide : (2 : Fin 4) ≠ 1) (hcyc_inj (Fin.ext h))
      have hne23 : (cyc 2).1 ≠ (cyc 3).1 := fun h => (by decide : (2 : Fin 4) ≠ 3) (hcyc_inj (Fin.ext h))
      rcases hcon02 with h02 | h20 <;> rcases hcon13 with h13 | h31
      · by_cases hlt : (cyc 2).1 < (cyc 1).1
        · exact hcontra4 (cyc 0) (cyc 2) (cyc 1) (cyc 3) (by omega) hlt (by omega) (Or.inl ⟨h0, h2, h3⟩)
        · exact hcontra4 (cyc 1) (cyc 3) (cyc 0) (cyc 2) (by omega) (by omega) (by omega) (Or.inr ⟨h0, h2, h1⟩)
      · by_cases hlt : (cyc 2).1 < (cyc 3).1
        · exact hcontra4 (cyc 0) (cyc 2) (cyc 3) (cyc 1) (by omega) hlt (by omega) (Or.inr ⟨h3, h1, h0⟩)
        · exact hcontra4 (cyc 3) (cyc 1) (cyc 0) (cyc 2) (by omega) (by omega) (by omega) (Or.inl ⟨h3, h1, h2⟩)
      · by_cases hlt : (cyc 0).1 < (cyc 1).1
        · exact hcontra4 (cyc 2) (cyc 0) (cyc 1) (cyc 3) (by omega) hlt (by omega) (Or.inr ⟨h1, h3, h2⟩)
        · exact hcontra4 (cyc 1) (cyc 3) (cyc 2) (cyc 0) (by omega) (by omega) (by omega) (Or.inl ⟨h1, h3, h0⟩)
      · by_cases hlt : (cyc 0).1 < (cyc 3).1
        · exact hcontra4 (cyc 2) (cyc 0) (cyc 3) (cyc 1) (by omega) hlt (by omega) (Or.inl ⟨h2, h0, h1⟩)
        · exact hcontra4 (cyc 3) (cyc 1) (cyc 2) (cyc 0) (by omega) (by omega) (by omega) (Or.inr ⟨h2, h0, h3⟩)
    · have hm5 : 5 ≤ m := by omega
      have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin m => (cyc i).1) hne_univ
      let j₁ : Fin m := (cycNext^[2]) i₀
      let j₂ : Fin m := (cycNext^[3]) i₀
      have hiter_ne : ∀ a b : ℕ, a < b → b < m → (cycNext^[a]) i₀ ≠ (cycNext^[b]) i₀ := by
        intro a b hab hbm heq
        have hv := congr_arg Fin.val heq
        rw [cycNext_iterate_val, cycNext_iterate_val] at hv
        have hi0 := i₀.2
        have hred : ∀ x : ℕ, x < m →
            (i₀.1 + x) % m = if i₀.1 + x < m then i₀.1 + x else i₀.1 + x - m := by
          intro x hx; split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hred a (by omega), hred b hbm] at hv
        split_ifs at hv <;> omega
      have hj₁_ne : i₀ ≠ j₁ := hiter_ne 0 2 (by omega) (by omega)
      have hj₂_ne : i₀ ≠ j₂ := hiter_ne 0 3 (by omega) (by omega)
      have hj₁j₂_ne : j₁ ≠ j₂ := hiter_ne 2 3 (by omega) (by omega)
      have hj₁_not_next : j₁ ≠ cycNext i₀ := (hiter_ne 1 2 (by omega) (by omega)).symm
      have hj₂_not_next : j₂ ≠ cycNext i₀ := (hiter_ne 1 3 (by omega) (by omega)).symm
      have hi₀_not_next_j₁ : i₀ ≠ cycNext j₁ := hiter_ne 0 3 (by omega) (by omega)
      have hi₀_not_next_j₂ : i₀ ≠ cycNext j₂ := hiter_ne 0 4 (by omega) (by omega)
      have hle1 : (cyc i₀).1 < (cyc j₁).1 :=
        lt_of_le_of_ne (hmin j₁ (Finset.mem_univ _)) (fun h => hj₁_ne (hcyc_inj (Fin.ext h)))
      have hle2 : (cyc i₀).1 < (cyc j₂).1 :=
        lt_of_le_of_ne (hmin j₂ (Finset.mem_univ _)) (fun h => hj₂_ne (hcyc_inj (Fin.ext h)))
      have hne12 : (cyc j₁).1 ≠ (cyc j₂).1 := fun h => hj₁j₂_ne (hcyc_inj (Fin.ext h))
      have hfar : (cyc i₀).1 + 2 ≤ (cyc j₁).1 ∨ (cyc i₀).1 + 2 ≤ (cyc j₂).1 := by omega
      rcases hfar with hfar1 | hfar2
      · rcases cutDigraphEdge_total_nonconsec hord hfar1 with h | h
        · exact no_chord i₀ j₁ hj₁_ne hj₁_not_next hi₀_not_next_j₁ h
        · exact no_chord j₁ i₀ hj₁_ne.symm hi₀_not_next_j₁ hj₁_not_next h
      · rcases cutDigraphEdge_total_nonconsec hord hfar2 with h | h
        · exact no_chord i₀ j₂ hj₂_ne hj₂_not_next hi₀_not_next_j₂ h
        · exact no_chord j₂ i₀ hj₂_ne.symm hi₀_not_next_j₂ hj₂_not_next h

private lemma transGen_gives_cycle {α : Type*} {r : α → α → Prop} {x : α}
    (h : Relation.TransGen r x x) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ cyc : Fin m → α, ∀ i : Fin m, r (cyc i) (cyc (cycNext i)) := by
  have hpath : ∀ {a b : α}, Relation.TransGen r a b →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ p : Fin (k + 1) → α,
        p ⟨0, by omega⟩ = a ∧ p ⟨k, by omega⟩ = b ∧
        ∀ i : Fin k, r (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) := by
    intro a b hab
    induction hab with
    | @single b hr =>
      refine ⟨1, le_rfl, fun i => if i.1 = 0 then a else b, by simp, by simp, fun i => ?_⟩
      have hi : i.1 = 0 := by omega
      simpa [hi] using hr
    | @tail b c _ hbc ih =>
      rcases ih with ⟨k, hk, p, hp0, hpk, hstep⟩
      refine ⟨k + 1, by omega, fun i => if h : i.1 ≤ k then p ⟨i.1, by omega⟩ else c, ?_, ?_, ?_⟩
      · simpa using hp0
      · simp
      · intro i
        by_cases hik : i.1 < k
        · have h1 : i.1 ≤ k := by omega
          have h2 : i.1 + 1 ≤ k := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hstep ⟨i.1, hik⟩
        · have hik' : i.1 = k := by omega
          simp only [hik', le_refl, Nat.not_succ_le_self, ↓reduceDIte, hpk]
          exact hbc
  rcases hpath h with ⟨k, hk, p, hp0, hpk, hstep⟩
  refine ⟨k, hk, fun i => p ⟨i.1, by omega⟩, fun i => ?_⟩
  by_cases hlt : i.1 + 1 < k
  · simp only [cycNext, hlt, ↓reduceDIte]
    exact hstep i
  · simp only [cycNext, hlt, ↓reduceDIte]
    have hi : i.1 + 1 = k := by omega
    have hstep' := hstep i
    have heq : p ⟨i.1 + 1, by omega⟩ = p ⟨0, by omega⟩ := by
      rw [show (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ by ext; exact hi, hpk, hp0]
    rwa [heq] at hstep'

private lemma exists_sink_of_acyclic {α : Type*} [Fintype α] [Nonempty α]
    {r : α → α → Prop} (hacyc : ∀ x, ¬ Relation.TransGen r x x) :
    ∃ x : α, ∀ y : α, ¬ r x y := by
  by_contra hno
  push Not at hno
  choose f hf using hno
  let x₀ : α := Classical.arbitrary α
  let seq : ℕ → α := fun k => f^[k] x₀
  have hstep : ∀ k : ℕ, r (seq k) (seq (k + 1)) := fun k => by
    simp only [seq, Function.iterate_succ_apply']
    exact hf _
  have hreach : ∀ a b : ℕ, a < b → Relation.TransGen r (seq a) (seq b) := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : a = b
      · subst h; exact Relation.TransGen.single (hstep a)
      · exact Relation.TransGen.tail (ih (by omega)) (hstep b)
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hacyc (seq a) (heq ▸ hreach a b hlt)
  · exact hacyc (seq b) (heq.symm ▸ hreach b a hgt)

/-- Auxiliary 3: Combinatorial uncrossed-edge theorem at a cut vertex (§2): acyclicity of the
    nonconsecutive-pair digraph, exact sink-uncrossed bijection, and `1` or `2` uncrossed edges. -/
theorem pole_vertex_uncrossed_edges_combinatorial (n : ℕ) (hn : 3 ≤ n)
    (C : CrossSystem n) (hC : LocallyTwisted5 C)
    (v : Fin n) (ord : Fin (n - 1) ↪ Fin n) (hord : IsValidNeighborCut C v ord) :
    (∀ x : Fin (n - 1), ¬ Relation.TransGen (cutDigraphEdge C v ord) x x) ∧
    (∀ i : Fin (n - 1), IsUncrossed C v (ord i) ↔ ∀ j : Fin (n - 1), ¬ cutDigraphEdge C v ord i j) ∧
    1 ≤ (uncrossedNeighbors C v).card ∧ (uncrossedNeighbors C v).card ≤ 2 := by
  have hacyc : ∀ x : Fin (n - 1), ¬ Relation.TransGen (cutDigraphEdge C v ord) x x := by
    intro x hx
    obtain ⟨m, hm, cyc, hcyc⟩ := transGen_gives_cycle hx
    exact no_dir_cycle_len hC hord m hm ⟨cyc, hcyc⟩
  have hbij := sink_iff_uncrossed hord
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_sink_of_acyclic hacyc
  have hcard_ge1 : 1 ≤ (uncrossedNeighbors C v).card := by
    apply Finset.card_pos.mpr
    refine ⟨ord i₀, ?_⟩
    simp only [uncrossedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hbij i₀).mpr hi₀
  have hcard_le2 : (uncrossedNeighbors C v).card ≤ 2 := by
    by_contra hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (show 2 < (uncrossedNeighbors C v).card by omega)
    have to_idx : ∀ w ∈ uncrossedNeighbors C v,
        ∃ i : Fin (n - 1), ord i = w ∧ ∀ j, ¬ cutDigraphEdge C v ord i j := by
      intro w hw
      simp only [uncrossedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨i, rfl⟩ := ord_surj_ne ord hord.1 w hw.1.symm
      exact ⟨i, rfl, (hbij i).mp hw⟩
    obtain ⟨i₁, rfl, hs₁⟩ := to_idx w₁ hw₁
    obtain ⟨i₂, rfl, hs₂⟩ := to_idx w₂ hw₂
    obtain ⟨i₃, rfl, hs₃⟩ := to_idx w₃ hw₃
    have hne12 : i₁.1 ≠ i₂.1 := fun h => h12 (congr_arg ord (Fin.ext h))
    have hne13 : i₁.1 ≠ i₃.1 := fun h => h13 (congr_arg ord (Fin.ext h))
    have hne23 : i₂.1 ≠ i₃.1 := fun h => h23 (congr_arg ord (Fin.ext h))
    have hpair : ∀ x y : Fin (n - 1), (∀ j, ¬ cutDigraphEdge C v ord x j) →
        (∀ j, ¬ cutDigraphEdge C v ord y j) → ¬ (x.1 + 2 ≤ y.1) := by
      intro x y hsx hsy h2
      rcases cutDigraphEdge_total_nonconsec hord h2 with h | h
      · exact hsx y h
      · exact hsy x h
    have := hpair i₁ i₂ hs₁ hs₂; have := hpair i₂ i₁ hs₂ hs₁
    have := hpair i₁ i₃ hs₁ hs₃; have := hpair i₃ i₁ hs₃ hs₁
    have := hpair i₂ i₃ hs₂ hs₃; have := hpair i₃ i₂ hs₃ hs₂
    omega
  exact ⟨hacyc, hbij, hcard_ge1, hcard_le2⟩

end GeneralizedTwistedDrawings
