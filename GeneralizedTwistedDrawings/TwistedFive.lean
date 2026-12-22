/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

namespace GeneralizedTwistedDrawings

/-!
# Section 1: Uniqueness of `T_5` Rotations and the 12 Surviving Cut Rows

Proves `t5_rotations_unique_and_cut_rows` (Auxiliary 1): on `Fin 5` with standard twisted
crossings (`ad × bc` for `a < b < c < d`), only the two constant sign assignments admit a
consistent rotation system (unique up to cyclic shift at each vertex), and precisely 12 cyclic
cuts survive middle-spoke exclusion, satisfying `y = z`, implication (1), and crossing law (2).
-/

private def t5CrossesB (e₁ e₂ : Sym2 (Fin 5)) : Bool :=
  (List.finRange 5).any fun a =>
    (List.finRange 5).any fun b =>
      (List.finRange 5).any fun c =>
        (List.finRange 5).any fun d =>
          decide (a < b ∧ b < c ∧ c < d ∧
            ((e₁ = s(a, d) ∧ e₂ = s(b, c)) ∨ (e₁ = s(b, c) ∧ e₂ = s(a, d))))

private lemma t5CrossesB_iff (e₁ e₂ : Sym2 (Fin 5)) :
    t5CrossesB e₁ e₂ = true ↔ standardT5Crosses e₁ e₂ := by
  simp [t5CrossesB, standardT5Crosses]

private def permsOf4 {α : Type*} : List α → List (List α)
  | [a, b, c, d] =>
    [ [a, b, c, d], [a, b, d, c], [a, c, b, d], [a, c, d, b], [a, d, b, c], [a, d, c, b],
      [b, a, c, d], [b, a, d, c], [b, c, a, d], [b, c, d, a], [b, d, a, c], [b, d, c, a],
      [c, a, b, d], [c, a, d, b], [c, b, a, d], [c, b, d, a], [c, d, a, b], [c, d, b, a],
      [d, a, b, c], [d, a, c, b], [d, b, a, c], [d, b, c, a], [d, c, a, b], [d, c, b, a] ]
  | _ => []

private lemma perm3_cases {α : Type*} [DecidableEq α] {x y z u v w : α}
    (h : [x, y, z].Perm [u, v, w]) :
    [x, y, z] = [u, v, w] ∨ [x, y, z] = [u, w, v] ∨
    [x, y, z] = [v, u, w] ∨ [x, y, z] = [v, w, u] ∨
    [x, y, z] = [w, u, v] ∨ [x, y, z] = [w, v, u] := by
  have hx : x = u ∨ x = v ∨ x = w := by
    have := h.subset (by simp : x ∈ [x, y, z]); simpa using this
  rcases hx with hxu | hxv | hxw
  · rw [hxu] at h ⊢
    have h1 : [y, z].Perm [v, w] := h.cons_inv
    rcases List.perm_pair.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [hxv] at h ⊢
    have h1 : [y, z].Perm [u, w] := (h.trans (List.Perm.swap v u [w])).cons_inv
    rcases List.perm_pair.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [hxw] at h ⊢
    have h1 : [y, z].Perm [u, v] :=
      (h.trans ((List.Perm.swap w v []).cons u |>.trans (List.Perm.swap w u [v]))).cons_inv
    rcases List.perm_pair.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma mem_permsOf4_of_perm {α : Type*} [DecidableEq α] {a b c d : α} {l : List α}
    (h : l.Perm [a, b, c, d]) : l ∈ permsOf4 [a, b, c, d] := by
  have hlen : l.length = 4 := h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have hx : x = a ∨ x = b ∨ x = c ∨ x = d := by
    have := h.subset (by simp : x ∈ [x, y, z, w]); simpa using this
  rcases hx with hxa | hxb | hxc | hxd
  · rw [hxa] at h ⊢
    have h1 : [y, z, w].Perm [b, c, d] := h.cons_inv
    rcases perm3_cases h1 with heq | heq | heq | heq | heq | heq <;>
      simp [permsOf4, heq]
  · rw [hxb] at h ⊢
    have h1 : [y, z, w].Perm [a, c, d] := (h.trans (List.Perm.swap b a [c, d])).cons_inv
    rcases perm3_cases h1 with heq | heq | heq | heq | heq | heq <;>
      simp [permsOf4, heq]
  · rw [hxc] at h ⊢
    have h1 : [y, z, w].Perm [a, b, d] :=
      (h.trans (((List.Perm.swap c b [d]).cons a).trans (List.Perm.swap c a [b, d]))).cons_inv
    rcases perm3_cases h1 with heq | heq | heq | heq | heq | heq <;>
      simp [permsOf4, heq]
  · rw [hxd] at h ⊢
    have h1 : [y, z, w].Perm [a, b, c] :=
      (h.trans ((((List.Perm.swap d c []).cons b).trans (List.Perm.swap d b [c])).cons a
        |>.trans (List.Perm.swap d a [b, c]))).cons_inv
    rcases perm3_cases h1 with heq | heq | heq | heq | heq | heq <;>
      simp [permsOf4, heq]

private def quadForOmit (u : Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  match u with
  | ⟨0, _⟩ => (1, 2, 3, 4)
  | ⟨1, _⟩ => (0, 2, 3, 4)
  | ⟨2, _⟩ => (0, 1, 3, 4)
  | ⟨3, _⟩ => (0, 1, 2, 4)
  | ⟨4, _⟩ => (0, 1, 2, 3)

private def isShift3 (sub rim : List (Fin 5)) : Bool :=
  sub == rim || sub == rim.drop 1 ++ rim.take 1 || sub == rim.drop 2 ++ rim.take 2

private def rotMatchesSignsAt (signs : Fin 5 → Bool) (v : Fin 5) (p : List (Fin 5)) : Bool :=
  (List.finRange 5).all fun u =>
    if u = v then true
    else
      let (a, b, c, d) := quadForOmit u
      let sub := p.filter (fun x => x != u)
      let rim := cyclicAfter (t5RimOrder a b c d (signs u)) v
      isShift3 sub rim

private lemma rotMatchesSignsAt_of_consistent {signs : Fin 5 → Bool} {rot : Fin 5 → List (Fin 5)}
    (h : IsConsistentT5Rotation signs rot) (v : Fin 5) :
    rotMatchesSignsAt signs v (rot v) = true := by
  simp only [rotMatchesSignsAt, List.all_eq_true]
  intro u _
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    have hhelper : ∀ (a b c d : Fin 5), a < b → b < c → c < d →
        u ≠ a → u ≠ b → u ≠ c → u ≠ d →
        isShift3 ((rot v).filter (fun x => x != u))
          (cyclicAfter (t5RimOrder a b c d (signs u)) v) = true := by
      intro a b c d hab hbc hcd hua hub huc hud
      rcases h.2 u v huv a b c d hab hbc hcd hua hub huc hud with ⟨k, hk, heq⟩
      have hfil : List.filter (fun x => x != u) (rot v) =
          List.filter (fun x => decide (x ≠ u)) (rot v) := by
        apply List.filter_congr
        intro x _
        by_cases hxu : x = u <;> simp [hxu]
      rw [hfil, heq]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl <;> simp [isShift3]
    fin_cases u
    · exact hhelper 1 2 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact hhelper 0 2 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact hhelper 0 1 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact hhelper 0 1 2 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact hhelper 0 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)

private def maskToSigns (m : Fin 32) (u : Fin 5) : Bool :=
  (m.1 / (2 ^ u.1)) % 2 == 1

private def boolsToMask (b0 b1 b2 b3 b4 : Bool) : Fin 32 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩

private def signsToMask (signs : Fin 5 → Bool) : Fin 32 :=
  boolsToMask (signs 0) (signs 1) (signs 2) (signs 3) (signs 4)

private lemma maskToSigns_boolsToMask :
    ∀ (b0 b1 b2 b3 b4 : Bool) (u : Fin 5),
      maskToSigns (boolsToMask b0 b1 b2 b3 b4) u =
        match u with
        | ⟨0, _⟩ => b0
        | ⟨1, _⟩ => b1
        | ⟨2, _⟩ => b2
        | ⟨3, _⟩ => b3
        | ⟨4, _⟩ => b4 := by
  decide

private lemma maskToSigns_signsToMask (signs : Fin 5 → Bool) (u : Fin 5) :
    maskToSigns (signsToMask signs) u = signs u := by
  have h := maskToSigns_boolsToMask (signs 0) (signs 1) (signs 2) (signs 3) (signs 4) u
  fin_cases u <;> simpa [signsToMask] using h

private def maskFeasible (m : Fin 32) : Bool :=
  (List.finRange 5).all fun v =>
    (permsOf4 ((List.finRange 5).erase v)).any fun p => rotMatchesSignsAt (maskToSigns m) v p

private lemma maskFeasible_only_extremes :
    ∀ m : Fin 32, maskFeasible m = true → m = ⟨0, by decide⟩ ∨ m = ⟨31, by decide⟩ := by
  decide

private lemma signs_const_of_consistent {signs : Fin 5 → Bool} {rot : Fin 5 → List (Fin 5)}
    (h : IsConsistentT5Rotation signs rot) :
    (∀ u, signs u = false) ∨ (∀ u, signs u = true) := by
  have hm : maskFeasible (signsToMask signs) = true := by
    simp only [maskFeasible, List.all_eq_true, List.any_eq_true]
    intro v _
    refine ⟨rot v, ?_, ?_⟩
    · have hp := h.1 v
      fin_cases v <;> exact mem_permsOf4_of_perm hp
    · have hmatch := rotMatchesSignsAt_of_consistent h v
      have heq : maskToSigns (signsToMask signs) = signs := funext (maskToSigns_signsToMask signs)
      rwa [heq]
  rcases maskFeasible_only_extremes (signsToMask signs) hm with h0 | h31
  · left
    intro u
    rw [← maskToSigns_signsToMask signs u, h0]
    fin_cases u <;> decide
  · right
    intro u
    rw [← maskToSigns_signsToMask signs u, h31]
    fin_cases u <;> decide

/-- Canonical consistent rotation system for `signs = fun _ => true` (`1234, 0234, 0341, 0421, 0321`). -/
def canonicalT5RotTrue : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => [1, 2, 3, 4]
  | ⟨1, _⟩ => [0, 2, 3, 4]
  | ⟨2, _⟩ => [0, 3, 4, 1]
  | ⟨3, _⟩ => [0, 4, 2, 1]
  | ⟨4, _⟩ => [0, 3, 2, 1]

/-- Reversed canonical consistent rotation system for `signs = fun _ => false`. -/
def canonicalT5RotFalse (v : Fin 5) : List (Fin 5) :=
  (canonicalT5RotTrue v).reverse

private lemma eq_quadForOmit {u a b c d : Fin 5}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) :
    (a, b, c, d) = quadForOmit u := by
  have ha := a.2; have hb := b.2; have hc := c.2; have hd := d.2
  have h1 : a.1 < b.1 := hab; have h2 : b.1 < c.1 := hbc; have h3 : c.1 < d.1 := hcd
  rcases u with ⟨u, hu⟩
  have hne1 : u ≠ a.1 := fun h => hua (Fin.ext h)
  have hne2 : u ≠ b.1 := fun h => hub (Fin.ext h)
  have hne3 : u ≠ c.1 := fun h => huc (Fin.ext h)
  have hne4 : u ≠ d.1 := fun h => hud (Fin.ext h)
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases hu' with rfl | rfl | rfl | rfl | rfl
  · simp only [quadForOmit, Prod.mk.injEq, Fin.ext_iff]
    change a.1 = 1 ∧ b.1 = 2 ∧ c.1 = 3 ∧ d.1 = 4; omega
  · simp only [quadForOmit, Prod.mk.injEq, Fin.ext_iff]
    change a.1 = 0 ∧ b.1 = 2 ∧ c.1 = 3 ∧ d.1 = 4; omega
  · simp only [quadForOmit, Prod.mk.injEq, Fin.ext_iff]
    change a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 3 ∧ d.1 = 4; omega
  · simp only [quadForOmit, Prod.mk.injEq, Fin.ext_iff]
    change a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧ d.1 = 4; omega
  · simp only [quadForOmit, Prod.mk.injEq, Fin.ext_iff]
    change a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧ d.1 = 3; omega

private def checkRotConsistentB (rot : Fin 5 → List (Fin 5)) (rev : Bool) : Bool :=
  (List.finRange 5).all fun u =>
    (List.finRange 5).all fun v =>
      if u = v then true
      else
        let (a, b, c, d) := quadForOmit u
        isShift3 ((rot v).filter (fun x => x != u))
          (cyclicAfter (t5RimOrder a b c d rev) v)

private lemma canonicalT5RotTrue_consistent :
    IsConsistentT5Rotation (fun _ => true) canonicalT5RotTrue := by
  constructor
  · intro v; fin_cases v <;> decide
  · intro u v huv a b c d hab hbc hcd hua hub huc hud
    have hcheck : checkRotConsistentB canonicalT5RotTrue true = true := by decide
    simp only [checkRotConsistentB, List.all_eq_true] at hcheck
    have h1 := hcheck u (List.mem_finRange u) v (List.mem_finRange v)
    simp only [huv, ↓reduceIte] at h1
    have hq := eq_quadForOmit hab hbc hcd hua hub huc hud
    rw [← hq] at h1
    simp only [isShift3, Bool.or_eq_true, beq_iff_eq] at h1
    have hfil : List.filter (fun x => decide (x ≠ u)) (canonicalT5RotTrue v) =
        List.filter (fun x => x != u) (canonicalT5RotTrue v) := by
      apply List.filter_congr; intro x _; by_cases hxu : x = u <;> simp [hxu]
    rw [hfil]
    rcases h1 with (heq | heq) | heq
    · exact ⟨0, by decide, by simpa using heq⟩
    · exact ⟨1, by decide, heq⟩
    · exact ⟨2, by decide, heq⟩

private lemma canonicalT5RotFalse_consistent :
    IsConsistentT5Rotation (fun _ => false) canonicalT5RotFalse := by
  constructor
  · intro v; fin_cases v <;> decide
  · intro u v huv a b c d hab hbc hcd hua hub huc hud
    have hcheck : checkRotConsistentB canonicalT5RotFalse false = true := by decide
    simp only [checkRotConsistentB, List.all_eq_true] at hcheck
    have h1 := hcheck u (List.mem_finRange u) v (List.mem_finRange v)
    simp only [huv, ↓reduceIte] at h1
    have hq := eq_quadForOmit hab hbc hcd hua hub huc hud
    rw [← hq] at h1
    simp only [isShift3, Bool.or_eq_true, beq_iff_eq] at h1
    have hfil : List.filter (fun x => decide (x ≠ u)) (canonicalT5RotFalse v) =
        List.filter (fun x => x != u) (canonicalT5RotFalse v) := by
      apply List.filter_congr; intro x _; by_cases hxu : x = u <;> simp [hxu]
    rw [hfil]
    rcases h1 with (heq | heq) | heq
    · exact ⟨0, by decide, by simpa using heq⟩
    · exact ⟨1, by decide, heq⟩
    · exact ⟨2, by decide, heq⟩

private def isShift4 (p q : List (Fin 5)) : Bool :=
  p == q || p == q.drop 1 ++ q.take 1 || p == q.drop 2 ++ q.take 2 || p == q.drop 3 ++ q.take 3

private lemma unique_shift_false :
    ∀ v : Fin 5, ∀ p ∈ permsOf4 ((List.finRange 5).erase v),
      rotMatchesSignsAt (fun _ => false) v p = true →
      isShift4 p (canonicalT5RotFalse v) = true := by
  decide

private lemma unique_shift_true :
    ∀ v : Fin 5, ∀ p ∈ permsOf4 ((List.finRange 5).erase v),
      rotMatchesSignsAt (fun _ => true) v p = true →
      isShift4 p (canonicalT5RotTrue v) = true := by
  decide

private def cyclicShift4 (l : List (Fin 5)) (k : Fin 4) : List (Fin 5) :=
  l.drop k.1 ++ l.take k.1

private lemma shift_of_shift4 {l₁ l₂ : List (Fin 5)} {k : ℕ} (hk : k < 4)
    (hlen : l₂.length = 4) (h12 : isShift4 l₁ l₂ = true) :
    ∃ m : Fin 4, l₁.drop k ++ l₁.take k = cyclicShift4 l₂ m := by
  rcases l₂ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [isShift4, Bool.or_eq_true, beq_iff_eq] at h12
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h12 with ((rfl | rfl) | rfl) | rfl <;> rcases hk' with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The exact 12 surviving cut rows from Section 1 of `proof.md`. -/
def t5SurvivingCutRows : Finset (Fin 5 × List (Fin 5)) :=
  { (0, [1, 2, 3, 4]), (0, [3, 2, 1, 4]), (0, [4, 1, 2, 3]), (0, [4, 3, 2, 1]),
    (1, [0, 4, 3, 2]), (1, [2, 3, 4, 0]),
    (3, [2, 1, 0, 4]), (3, [4, 0, 1, 2]),
    (4, [0, 3, 2, 1]), (4, [0, 1, 2, 3]), (4, [1, 2, 3, 0]), (4, [3, 2, 1, 0]) }

private def noMiddleSpokeB (v : Fin 5) : List (Fin 5) → Bool
  | [a, b, c, d] =>
    !t5CrossesB s(v, b) s(a, c) && !t5CrossesB s(v, b) s(a, d) &&
    !t5CrossesB s(v, c) s(a, d) && !t5CrossesB s(v, c) s(b, d)
  | _ => false

private lemma noMiddleSpokeB_iff (v : Fin 5) (a b c d : Fin 5) :
    noMiddleSpokeB v [a, b, c, d] = true ↔
      ∀ i j k : ℕ, (hi : i < j) → (hj : j < k) → (hk : k < ([a, b, c, d] : List (Fin 5)).length) →
        ¬ standardT5Crosses s(v, ([a, b, c, d] : List (Fin 5))[j]'(Nat.lt_trans hj hk))
          s(([a, b, c, d] : List (Fin 5))[i]'(Nat.lt_trans hi (Nat.lt_trans hj hk)),
            ([a, b, c, d] : List (Fin 5))[k]'hk) := by
  constructor
  · intro h i j k hi hj hk
    simp only [noMiddleSpokeB, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, t5CrossesB_iff] at h
    have h4 : k < 4 := hk
    have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · intro h
    simp only [noMiddleSpokeB, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, t5CrossesB_iff]
    exact ⟨⟨⟨h 0 1 2 (by decide) (by decide) (by simp),
             h 0 1 3 (by decide) (by decide) (by simp)⟩,
             h 0 2 3 (by decide) (by decide) (by simp)⟩,
             h 1 2 3 (by decide) (by decide) (by simp)⟩

private lemma shift_false_surviving_mem :
    ∀ (v : Fin 5) (m : Fin 4),
      noMiddleSpokeB v (cyclicShift4 (canonicalT5RotFalse v) m) = true →
      (v, cyclicShift4 (canonicalT5RotFalse v) m) ∈ t5SurvivingCutRows := by
  decide

private lemma shift_true_surviving_mem :
    ∀ (v : Fin 5) (m : Fin 4),
      noMiddleSpokeB v (cyclicShift4 (canonicalT5RotTrue v) m) = true →
      (v, cyclicShift4 (canonicalT5RotTrue v) m) ∈ t5SurvivingCutRows := by
  decide

private lemma mem_rows_is_shift_and_no_mid :
    ∀ vp ∈ t5SurvivingCutRows,
      ((∃ m : Fin 4, vp.2 = cyclicShift4 (canonicalT5RotFalse vp.1) m) ∨
       (∃ m : Fin 4, vp.2 = cyclicShift4 (canonicalT5RotTrue vp.1) m)) ∧
      noMiddleSpokeB vp.1 vp.2 = true := by
  decide

private def rowSatisfiesLawsB (vp : Fin 5 × List (Fin 5)) : Bool :=
  match vp.2 with
  | [a, b, c, d] =>
    let v := vp.1
    (t5CrossesB s(v, a) s(b, d) == t5CrossesB s(v, a) s(c, d)) &&
    (!(t5CrossesB s(v, a) s(b, c) == t5CrossesB s(v, b) s(c, d)) ||
      (t5CrossesB s(v, a) s(b, d) == t5CrossesB s(v, a) s(b, c))) &&
    (!(t5CrossesB s(v, a) s(b, c) == t5CrossesB s(v, b) s(c, d)) ||
      t5CrossesB s(a, d) s(b, c)) &&
    ((t5CrossesB s(v, a) s(b, c) == t5CrossesB s(v, b) s(c, d)) ||
      t5CrossesB s(a, b) s(c, d))
  | _ => false

private lemma rows_satisfy_laws_bool :
    ∀ vp ∈ t5SurvivingCutRows, rowSatisfiesLawsB vp = true := by
  decide

/-- Auxiliary 1: The two possible constant sign patterns for `T_5` and exact
    characterization of the 12 surviving cut rows (§1). -/
theorem t5_rotations_unique_and_cut_rows :
    (∀ signs rot, IsConsistentT5Rotation signs rot →
      (∀ u, signs u = false) ∨ (∀ u, signs u = true)) ∧
    (∃ rot, IsConsistentT5Rotation (fun _ => false) rot) ∧
    (∃ rot, IsConsistentT5Rotation (fun _ => true) rot) ∧
    (∃ rows : Finset (Fin 5 × List (Fin 5)),
      rows.card = 12 ∧
      (∀ vp : Fin 5 × List (Fin 5), vp ∈ rows ↔ IsT5SurvivingCut vp.1 vp.2) ∧
      ∀ v a b c d : Fin 5, (v, [a, b, c, d]) ∈ rows →
        (standardT5Crosses s(v, a) s(b, d) ↔ standardT5Crosses s(v, a) s(c, d)) ∧
        ((standardT5Crosses s(v, a) s(b, c) ↔ standardT5Crosses s(v, b) s(c, d)) →
          (standardT5Crosses s(v, a) s(b, d) ↔ standardT5Crosses s(v, a) s(b, c))) ∧
        ((standardT5Crosses s(v, a) s(b, c) ↔ standardT5Crosses s(v, b) s(c, d)) →
          standardT5Crosses s(a, d) s(b, c)) ∧
        (¬ (standardT5Crosses s(v, a) s(b, c) ↔ standardT5Crosses s(v, b) s(c, d)) →
          standardT5Crosses s(a, b) s(c, d))) := by
  refine ⟨fun signs rot h => signs_const_of_consistent h,
    ⟨canonicalT5RotFalse, canonicalT5RotFalse_consistent⟩,
    ⟨canonicalT5RotTrue, canonicalT5RotTrue_consistent⟩,
    t5SurvivingCutRows, by decide, ?_, ?_⟩
  · intro ⟨v, p⟩
    dsimp only
    constructor
    · intro hmem
      rcases mem_rows_is_shift_and_no_mid (v, p) hmem with ⟨hsh, hnm⟩
      dsimp only at hsh hnm
      have hlen : p.length = 4 := by
        rcases hsh with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> fin_cases v <;> fin_cases m <;> decide
      rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
      constructor
      · rcases hsh with ⟨m, heq⟩ | ⟨m, heq⟩
        · exact ⟨fun _ => false, canonicalT5RotFalse, m.1, canonicalT5RotFalse_consistent,
            m.2, heq⟩
        · exact ⟨fun _ => true, canonicalT5RotTrue, m.1, canonicalT5RotTrue_consistent,
            m.2, heq⟩
      · exact (noMiddleSpokeB_iff v a b c d).mp hnm
    · rintro ⟨⟨signs, rot, k, hcons, hk, rfl⟩, hnomid⟩
      have hperm := hcons.1 v
      have hmem4 : rot v ∈ permsOf4 ((List.finRange 5).erase v) := by
        fin_cases v <;> exact mem_permsOf4_of_perm hperm
      have hmatch := rotMatchesSignsAt_of_consistent hcons v
      rcases signs_const_of_consistent hcons with hsf | hst
      · have hs_eq : signs = fun _ => false := funext hsf
        rw [hs_eq] at hmatch
        have hsh4 := unique_shift_false v (rot v) hmem4 hmatch
        have hlen_c : (canonicalT5RotFalse v).length = 4 := by fin_cases v <;> decide
        obtain ⟨m, hm⟩ := shift_of_shift4 hk hlen_c hsh4
        rw [hm] at hnomid ⊢
        apply shift_false_surviving_mem v m
        have hlen_m : (cyclicShift4 (canonicalT5RotFalse v) m).length = 4 := by
          fin_cases v <;> fin_cases m <;> decide
        generalize hL : cyclicShift4 (canonicalT5RotFalse v) m = L at hnomid hlen_m ⊢
        rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen_m
        exact (noMiddleSpokeB_iff v a b c d).mpr hnomid
      · have hs_eq : signs = fun _ => true := funext hst
        rw [hs_eq] at hmatch
        have hsh4 := unique_shift_true v (rot v) hmem4 hmatch
        have hlen_c : (canonicalT5RotTrue v).length = 4 := by fin_cases v <;> decide
        obtain ⟨m, hm⟩ := shift_of_shift4 hk hlen_c hsh4
        rw [hm] at hnomid ⊢
        apply shift_true_surviving_mem v m
        have hlen_m : (cyclicShift4 (canonicalT5RotTrue v) m).length = 4 := by
          fin_cases v <;> fin_cases m <;> decide
        generalize hL : cyclicShift4 (canonicalT5RotTrue v) m = L at hnomid hlen_m ⊢
        rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen_m
        exact (noMiddleSpokeB_iff v a b c d).mpr hnomid
  · intro v a b c d hmem
    have hb := rows_satisfy_laws_bool (v, [a, b, c, d]) hmem
    simp only [rowSatisfiesLawsB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hb
    rcases hb with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← t5CrossesB_iff, ← t5CrossesB_iff, h1]
    · intro heq
      have hbeq : t5CrossesB s(v, a) s(b, c) = t5CrossesB s(v, b) s(c, d) := by
        cases hL : t5CrossesB s(v, a) s(b, c) <;> cases hR : t5CrossesB s(v, b) s(c, d)
        · rfl
        · exfalso; exact Bool.false_ne_true
            (hL.symm.trans ((t5CrossesB_iff _ _).mpr (heq.mpr ((t5CrossesB_iff _ _).mp hR))))
        · exfalso; exact Bool.false_ne_true
            (hR.symm.trans ((t5CrossesB_iff _ _).mpr (heq.mp ((t5CrossesB_iff _ _).mp hL))))
        · rfl
      rcases h2 with hne | h2'
      · exact absurd hbeq (by simpa [Bool.eq_false_iff] using hne)
      · rw [← t5CrossesB_iff, ← t5CrossesB_iff, h2']
    · intro heq
      have hbeq : t5CrossesB s(v, a) s(b, c) = t5CrossesB s(v, b) s(c, d) := by
        cases hL : t5CrossesB s(v, a) s(b, c) <;> cases hR : t5CrossesB s(v, b) s(c, d)
        · rfl
        · exfalso; exact Bool.false_ne_true
            (hL.symm.trans ((t5CrossesB_iff _ _).mpr (heq.mpr ((t5CrossesB_iff _ _).mp hR))))
        · exfalso; exact Bool.false_ne_true
            (hR.symm.trans ((t5CrossesB_iff _ _).mpr (heq.mp ((t5CrossesB_iff _ _).mp hL))))
        · rfl
      rcases h3 with hne | h3'
      · exact absurd hbeq (by simpa [Bool.eq_false_iff] using hne)
      · exact (t5CrossesB_iff _ _).mp h3'
    · intro hneq
      rcases h4 with hbeq | h4'
      · exfalso; apply hneq; rw [← t5CrossesB_iff, ← t5CrossesB_iff, hbeq]
      · exact (t5CrossesB_iff _ _).mp h4'

/-- Each consistent rotation is the displayed system or its simultaneous
reversal, up to independent cyclic shifts at the five vertices. -/
theorem t5_rotations_canonical :
    ∃ R : Fin 5 → List (Fin 5),
      R 0 = [1, 2, 3, 4] ∧ R 1 = [0, 2, 3, 4] ∧ R 2 = [0, 3, 4, 1] ∧
      R 3 = [0, 4, 2, 1] ∧ R 4 = [0, 3, 2, 1] ∧
      IsConsistentT5Rotation (fun _ => true) R ∧
      IsConsistentT5Rotation (fun _ => false) (fun v => (R v).reverse) ∧
      ∀ signs rot, IsConsistentT5Rotation signs rot →
        ((∀ u, signs u = false) ∨ (∀ u, signs u = true)) ∧
        ∀ v, ∃ k : Fin 4,
          let L := if signs v then R v else (R v).reverse
          rot v = L.drop k.val ++ L.take k.val := by
  refine ⟨canonicalT5RotTrue, rfl, rfl, rfl, rfl, rfl,
    canonicalT5RotTrue_consistent, canonicalT5RotFalse_consistent, ?_⟩
  intro signs rot hcons
  refine ⟨signs_const_of_consistent hcons, ?_⟩
  intro v
  have hperm := hcons.1 v
  have hmem4 : rot v ∈ permsOf4 ((List.finRange 5).erase v) := by
    fin_cases v <;> exact mem_permsOf4_of_perm hperm
  have hmatch := rotMatchesSignsAt_of_consistent hcons v
  rcases signs_const_of_consistent hcons with hsf | hst
  · have e : signs = fun _ => false := funext hsf
    rw [e] at hmatch ⊢
    obtain ⟨k, hk⟩ := shift_of_shift4 (k := 0) (by decide)
      (show (canonicalT5RotFalse v).length = 4 by fin_cases v <;> decide)
      (unique_shift_false v (rot v) hmem4 hmatch)
    exact ⟨k, by simpa [cyclicShift4, canonicalT5RotFalse] using hk⟩
  · have e : signs = fun _ => true := funext hst
    rw [e] at hmatch ⊢
    obtain ⟨k, hk⟩ := shift_of_shift4 (k := 0) (by decide)
      (show (canonicalT5RotTrue v).length = 4 by fin_cases v <;> decide)
      (unique_shift_true v (rot v) hmem4 hmatch)
    exact ⟨k, by simpa [cyclicShift4] using hk⟩

end GeneralizedTwistedDrawings
