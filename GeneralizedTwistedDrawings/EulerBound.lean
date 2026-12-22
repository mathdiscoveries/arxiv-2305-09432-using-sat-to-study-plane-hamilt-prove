/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.Induction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace GeneralizedTwistedDrawings

/-!
# Optimality Upper Bound (`m ≤ 2n - 3`) and Attainment (`EulerBound.lean`)

Proves Core 2 (`generalized_twisted_max_plane_edges`): for every `n ≥ 3` and every generalized
twisted drawing `D : PolarGTDrawing n`, every plane edge set `E` satisfies `E.card + 3 ≤ 2 * n`,
and this bound is attained by a `2n - 3`-edge polygon triangulation (from Core 1).

## Proof Architecture (Finite Slab-Gap Dual Graph)
1. **Induced sub-drawing restriction (`D.restrict S`):** restricts `D` to any vertex subset `S`,
   allowing an immediate reduction from disconnected `E` to connected plane graphs on `n ≥ 3`.
2. **Cyclic slab decomposition & 1D-IVT ordering:** the `n` rays `θ 0 < … < θ (n - 1)` cut
   `[0, 2π)` into `n` angular slabs with sample angles `α_k` (`α_0 = 0`, `α_k = (θ(k-1)+θ k)/2`).
   In every slab `k`, the active edges `slabActive E k` are strictly ordered by `edgeRadAt`, and
   1D IVT shows non-incident edges preserve their relative order across vertex `k` while left/right
   incident edges sit cleanly between `belowV` and `aboveV`.
3. **Finite dual graph `Gap E` and exact Euler inequality:** `Gap E` is the finite set of vertical
   gaps `(k, g)` (`0 ≤ g ≤ |slabActive E k|`) glued across each vertex `k` by the two-clause rule
   `g ≤ b_k ∧ g' = g` or `b_k + d_L ≤ g ∧ g' + d_L = g + d_R`. For any Eulerian `Γ ⊆ E`, the
   combinatorial above-parity `aboveCount D E Γ p % 2` is invariant under gluing. Inducting on `E`
   via the surjective forgetful homomorphism `π : Gap (insert e E) ↠ Gap E` proves
   `n + F(E) ≥ 1 + C(E) + E.card`.
4. **Even-boundary / odd-pole-face bound:** for connected `E` (`n ≥ 3`), every face `f` has
   Eulerian 1-sided boundary `B_1(f)` (parity of Boolean transitions around each vertex `k`), so
   `sideDeg f ≥ 3`. Every face with `sideDeg f = 3` has odd `|B_1(f)|`; walking up slab `0` (where
   every edge of `E` is active!) flips `(face = f)` an odd number of times, forcing
   `f = face(0, 0)` or `f = face(0, |E|)`. Thus at most 2 faces have `sideDeg = 3`, giving
   `2 * |E| ≥ 4 * F(E) - 2 ≥ 4 * (2 + |E| - n) - 2`, i.e., `|E| + 3 ≤ 2 * n`.
-/

/-! ## 1. Sub-Drawing Restriction `D.restrict` and Graph Connectivity Helpers -/

/-- Restrict a polar generalized twisted drawing `D` to a vertex subset `S : Finset (Fin n)`. -/
noncomputable def PolarGTDrawing.restrict {n : ℕ} (D : PolarGTDrawing n)
    (S : Finset (Fin n)) : PolarGTDrawing S.card :=
  let emb : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  { θ := fun i => D.θ (emb i)
    r := fun i => D.r (emb i)
    θ_pos := fun i => D.θ_pos (emb i)
    θ_lt_two_pi := fun i => D.θ_lt_two_pi (emb i)
    θ_strictMono := D.θ_strictMono.comp emb.strictMono
    r_pos := fun i => D.r_pos (emb i)
    edgeR := fun i j h t => D.edgeR (emb i) (emb j) (emb.strictMono h) t
    edgeR_cont := fun i j h => D.edgeR_cont (emb i) (emb j) (emb.strictMono h)
    edgeR_pos := fun i j h t ht => D.edgeR_pos (emb i) (emb j) (emb.strictMono h) t ht
    edgeR_start := fun i j h => D.edgeR_start (emb i) (emb j) (emb.strictMono h)
    edgeR_end := fun i j h => D.edgeR_end (emb i) (emb j) (emb.strictMono h)
    avoid_vertex := fun i j h k hki hkj =>
      ⟨fun hlt => (D.avoid_vertex (emb i) (emb j) (emb.strictMono h) (emb k)
          (fun he => hki (emb.injective he)) (fun he => hkj (emb.injective he))).1 (emb.strictMono hlt),
       fun hlt => (D.avoid_vertex (emb i) (emb j) (emb.strictMono h) (emb k)
          (fun he => hki (emb.injective he)) (fun he => hkj (emb.injective he))).2 (emb.strictMono hlt)⟩
    adj_disjoint := fun i₁ j₁ h₁ i₂ j₂ h₂ hne hadj α hα ha₁ ha₂ hnot heq =>
      D.adj_disjoint (emb i₁) (emb j₁) (emb.strictMono h₁) (emb i₂) (emb j₂) (emb.strictMono h₂)
        (hne.imp (fun h he => h (emb.injective he)) (fun h he => h (emb.injective he)))
        (by rcases hadj with h | h | h | h <;> simp [h]) α hα ha₁ ha₂ hnot heq
    disjoint_at_most_one := fun i₁ j₁ h₁ i₂ j₂ h₂ d1 d2 d3 d4 =>
      D.disjoint_at_most_one (emb i₁) (emb j₁) (emb.strictMono h₁) (emb i₂) (emb j₂) (emb.strictMono h₂)
        (fun h => d1 (emb.injective h)) (fun h => d2 (emb.injective h))
        (fun h => d3 (emb.injective h)) (fun h => d4 (emb.injective h))
    proper_crossing := fun i₁ j₁ h₁ i₂ j₂ h₂ d1 d2 d3 d4 =>
      let hpc := D.proper_crossing (emb i₁) (emb j₁) (emb.strictMono h₁) (emb i₂) (emb j₂) (emb.strictMono h₂)
        (fun h => d1 (emb.injective h)) (fun h => d2 (emb.injective h))
        (fun h => d3 (emb.injective h)) (fun h => d4 (emb.injective h))
      ⟨hpc.1, fun hlt => hpc.2 (emb.strictMono hlt)⟩
    no_triple_crossing := fun i₁ j₁ h₁ i₂ j₂ h₂ i₃ j₃ h₃ d12 d13 d23 α hα a1 a2 a3 =>
      D.no_triple_crossing (emb i₁) (emb j₁) (emb.strictMono h₁)
        (emb i₂) (emb j₂) (emb.strictMono h₂) (emb i₃) (emb j₃) (emb.strictMono h₃)
        (d12.imp (fun h he => h (emb.injective he)) (fun h he => h (emb.injective he)))
        (d13.imp (fun h he => h (emb.injective he)) (fun h he => h (emb.injective he)))
        (d23.imp (fun h he => h (emb.injective he)) (fun h he => h (emb.injective he)))
        α hα a1 a2 a3 }

private lemma PolarGTDrawing.restrict_crosses_iff {n : ℕ} (D : PolarGTDrawing n)
    (S : Finset (Fin n)) (e₁ e₂ : Sym2 (Fin S.card)) :
    (D.restrict S).crossSystem.crosses e₁ e₂ ↔
      D.crossSystem.crosses (e₁.map (S.orderEmbOfFin rfl)) (e₂.map (S.orderEmbOfFin rfl)) := by
  let emb : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  constructor
  · rintro ⟨i₁, j₁, h₁, i₂, j₂, h₂, he₁, he₂, d1, d2, d3, d4, α, hα, ha₁, ha₂, heq⟩
    exact ⟨emb i₁, emb j₁, emb.strictMono h₁, emb i₂, emb j₂, emb.strictMono h₂,
      by rw [he₁]; rfl, by rw [he₂]; rfl,
      fun h => d1 (emb.injective h), fun h => d2 (emb.injective h),
      fun h => d3 (emb.injective h), fun h => d4 (emb.injective h), α, hα, ha₁, ha₂, heq⟩
  · rintro ⟨a₁, b₁, ha₁, a₂, b₂, ha₂, he₁, he₂, d1, d2, d3, d4, α, hα, act₁, act₂, heq⟩
    induction e₁ using Sym2.ind with
    | _ i₁ j₁ =>
      induction e₂ using Sym2.ind with
      | _ i₂ j₂ =>
        change s(emb i₁, emb j₁) = s(a₁, b₁) at he₁
        change s(emb i₂, emb j₂) = s(a₂, b₂) at he₂
        have h1 : ∃ p₁ q₁ : Fin S.card, p₁ < q₁ ∧ s(i₁, j₁) = s(p₁, q₁) ∧ emb p₁ = a₁ ∧ emb q₁ = b₁ := by
          rw [Sym2.eq_iff] at he₁
          rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨i₁, j₁, emb.strictMono.lt_iff_lt.mp ha₁, rfl, rfl, rfl⟩
          · exact ⟨j₁, i₁, emb.strictMono.lt_iff_lt.mp ha₁, Sym2.eq_swap, rfl, rfl⟩
        have h2 : ∃ p₂ q₂ : Fin S.card, p₂ < q₂ ∧ s(i₂, j₂) = s(p₂, q₂) ∧ emb p₂ = a₂ ∧ emb q₂ = b₂ := by
          rw [Sym2.eq_iff] at he₂
          rcases he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨i₂, j₂, emb.strictMono.lt_iff_lt.mp ha₂, rfl, rfl, rfl⟩
          · exact ⟨j₂, i₂, emb.strictMono.lt_iff_lt.mp ha₂, Sym2.eq_swap, rfl, rfl⟩
        rcases h1 with ⟨p₁, q₁, hpq₁, he₁', rfl, rfl⟩
        rcases h2 with ⟨p₂, q₂, hpq₂, he₂', rfl, rfl⟩
        exact ⟨p₁, q₁, hpq₁, p₂, q₂, hpq₂, he₁', he₂',
          fun h => d1 (congrArg emb h), fun h => d2 (congrArg emb h),
          fun h => d3 (congrArg emb h), fun h => d4 (congrArg emb h), α, hα, act₁, act₂, heq⟩

/-- Undirected adjacency in a simple edge set `E`. -/
private def edgeAdj {n : ℕ} (E : Finset (Sym2 (Fin n))) (u v : Fin n) : Prop :=
  u ≠ v ∧ s(u, v) ∈ E

private lemma edgeAdj_symm {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n}
    (h : edgeAdj E u v) : edgeAdj E v u :=
  ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩

/-- Connectedness relation in `(Fin n, E)`. -/
private def edgeReach {n : ℕ} (E : Finset (Sym2 (Fin n))) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (edgeAdj E)

private lemma edgeReach_symm {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n}
    (h : edgeReach E u v) : edgeReach E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (edgeAdj_symm hab) ih

/-- Connected component of `u` in `(Fin n, E)`. -/
private noncomputable def vertComp {n : ℕ} (E : Finset (Sym2 (Fin n))) (u : Fin n) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter (fun v => edgeReach E u v)

/-- Set of connected components of `(Fin n, E)`. -/
private noncomputable def vertComps {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical exact Finset.univ.image (vertComp E)

private lemma mem_vertComp_iff {n : ℕ} (E : Finset (Sym2 (Fin n))) (u v : Fin n) :
    v ∈ vertComp E u ↔ edgeReach E u v := by
  classical simp [vertComp]

private lemma vertComp_eq_of_reach {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n}
    (h : edgeReach E u v) : vertComp E u = vertComp E v := by
  ext w; simp only [mem_vertComp_iff]
  exact ⟨fun huw => Relation.ReflTransGen.trans (edgeReach_symm h) huw,
         fun hvw => Relation.ReflTransGen.trans h hvw⟩

private lemma vertComps_disjoint {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    Set.PairwiseDisjoint (vertComps E : Set (Finset (Fin n))) id := by
  classical
  intro A hA B hB hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hwA hwB
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨v, _, rfl⟩
  dsimp only [id] at hwA hwB
  rw [mem_vertComp_iff] at hwA hwB
  exact hne (vertComp_eq_of_reach (Relation.ReflTransGen.trans hwA (edgeReach_symm hwB)))

private lemma vertComps_biUnion {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    (vertComps E).biUnion id = Finset.univ := by
  ext u; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨vertComp E u, Finset.mem_image_of_mem _ (Finset.mem_univ u),
    (mem_vertComp_iff E u u).mpr Relation.ReflTransGen.refl⟩

private lemma vertComps_sum_card {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    ∑ C ∈ vertComps E, C.card = n := by
  have h1 := Finset.card_biUnion (vertComps_disjoint E)
  rw [vertComps_biUnion E, Finset.card_univ, Fintype.card_fin] at h1
  exact h1.symm

private lemma vertComps_empty (n : ℕ) : (vertComps (∅ : Finset (Sym2 (Fin n)))).card = n := by
  classical
  have hsing : ∀ u : Fin n, vertComp (∅ : Finset (Sym2 (Fin n))) u = {u} := by
    intro u; ext v; rw [mem_vertComp_iff, Finset.mem_singleton]
    constructor
    · intro h; induction h with
      | refl => rfl
      | tail _ hab => exact absurd hab.2 (Finset.notMem_empty _)
    · rintro rfl; exact Relation.ReflTransGen.refl
  have hinj : Function.Injective (vertComp (∅ : Finset (Sym2 (Fin n)))) := by
    intro u v heq; rw [hsing u, hsing v] at heq; exact Finset.singleton_injective heq
  rw [vertComps, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Adding an edge between vertices in the same component leaves `vertComps` unchanged. -/
private lemma vertComps_insert_same {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n}
    (hr : edgeReach E u v) : vertComps (insert s(u, v) E) = vertComps E := by
  classical
  have hreach_eq : ∀ x y : Fin n, edgeReach (insert s(u, v) E) x y ↔ edgeReach E x y := by
    intro x y; constructor
    · intro h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        apply Relation.ReflTransGen.trans ih
        rcases Finset.mem_insert.mp hab.2 with heq | hmem
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr
          · exact edgeReach_symm hr
        · exact Relation.ReflTransGen.single ⟨hab.1, hmem⟩
    · intro h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih =>
        exact Relation.ReflTransGen.tail ih ⟨hab.1, Finset.mem_insert_of_mem hab.2⟩
  have hcomp_eq : vertComp (insert s(u, v) E) = vertComp E := by
    funext x; ext y; simp only [mem_vertComp_iff, hreach_eq]
  simp only [vertComps, hcomp_eq]

/-- Adding an edge between vertices in different components decreases `(vertComps E).card` by `1`. -/
private lemma vertComps_insert_diff {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n}
    (huv : u ≠ v) (hnot : ¬ edgeReach E u v) :
    (vertComps (insert s(u, v) E)).card + 1 = (vertComps E).card := by
  classical
  let E' := insert s(u, v) E
  have hstep_uv : edgeReach E' u v := Relation.ReflTransGen.single ⟨huv, Finset.mem_insert_self _ _⟩
  have hreach_iff : ∀ x y : Fin n, edgeReach E' x y ↔
      edgeReach E x y ∨ (edgeReach E x u ∧ edgeReach E v y) ∨ (edgeReach E x v ∧ edgeReach E u y) := by
    intro x y; constructor
    · intro h; induction h with
      | refl => exact Or.inl Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        rcases Finset.mem_insert.mp hab.2 with heq | hmem
        · rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · subst a; subst b
            rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inl h1
          · subst a; subst b
            rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
        · have hab' : edgeReach E a b := Relation.ReflTransGen.single ⟨hab.1, hmem⟩
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Relation.ReflTransGen.trans h1 hab')
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.trans h2 hab'⟩)
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.trans h2 hab'⟩)
    · have hmono : ∀ {a b : Fin n}, edgeReach E a b → edgeReach E' a b := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ⟨hstep.1, Finset.mem_insert_of_mem hstep.2⟩
      rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hmono h
      · exact (hmono h1).trans (hstep_uv.trans (hmono h2))
      · exact (hmono h1).trans ((edgeReach_symm hstep_uv).trans (hmono h2))
  -- Map C ∈ vertComps E to its containing component in vertComps E'
  have hcomp_eq : ∀ x : Fin n,
      vertComp E' x = if edgeReach E x u ∨ edgeReach E x v then vertComp E u ∪ vertComp E v else vertComp E x := by
    intro x; split_ifs with hx
    · ext y; simp only [mem_vertComp_iff, Finset.mem_union, hreach_iff]
      constructor
      · rintro (hxy | ⟨_, hvy⟩ | ⟨_, huy⟩)
        · rcases hx with hxu | hxv
          · exact Or.inl (Relation.ReflTransGen.trans (edgeReach_symm hxu) hxy)
          · exact Or.inr (Relation.ReflTransGen.trans (edgeReach_symm hxv) hxy)
        · exact Or.inr hvy
        · exact Or.inl huy
      · rintro (huy | hvy)
        · rcases hx with hxu | hxv
          · exact Or.inl (Relation.ReflTransGen.trans hxu huy)
          · exact Or.inr (Or.inr ⟨hxv, huy⟩)
        · rcases hx with hxu | hxv
          · exact Or.inr (Or.inl ⟨hxu, hvy⟩)
          · exact Or.inl (Relation.ReflTransGen.trans hxv hvy)
    · push Not at hx
      ext y; simp only [mem_vertComp_iff, hreach_iff]
      exact ⟨fun h => by rcases h with h | ⟨h, _⟩ | ⟨h, _⟩; exact h; exact absurd h hx.1; exact absurd h hx.2,
             fun h => Or.inl h⟩
  have hCu_ne_Cv : vertComp E u ≠ vertComp E v := fun h =>
    hnot ((mem_vertComp_iff E u v).mp (h ▸ (mem_vertComp_iff E v v).mpr Relation.ReflTransGen.refl))
  have hCu_mem : vertComp E u ∈ vertComps E := Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hCv_mem : vertComp E v ∈ vertComps E := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  let U := vertComp E u ∪ vertComp E v
  have hU_not_in : U ∉ (vertComps E).erase (vertComp E u) := by
    intro hmem
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hmem).2 with ⟨x, _, hx⟩
    have hu_in : u ∈ vertComp E x := by
      rw [hx]; exact Finset.mem_union_left _ ((mem_vertComp_iff E u u).mpr Relation.ReflTransGen.refl)
    have hv_in : v ∈ vertComp E x := by
      rw [hx]; exact Finset.mem_union_right _ ((mem_vertComp_iff E v v).mpr Relation.ReflTransGen.refl)
    exact hnot (Relation.ReflTransGen.trans (edgeReach_symm ((mem_vertComp_iff E x u).mp hu_in))
      ((mem_vertComp_iff E x v).mp hv_in))
  have hset_eq : vertComps E' = insert U (((vertComps E).erase (vertComp E u)).erase (vertComp E v)) := by
    ext C; simp only [vertComps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hcomp_eq x]; split_ifs with hx
      · exact Or.inl rfl
      · push Not at hx; right
        refine ⟨fun h => hx.2 ((mem_vertComp_iff E x v).mp
            (h ▸ (mem_vertComp_iff E v v).mpr Relation.ReflTransGen.refl)),
          fun h => hx.1 ((mem_vertComp_iff E x u).mp
            (h ▸ (mem_vertComp_iff E u u).mpr Relation.ReflTransGen.refl)), x, rfl⟩
    · rintro (rfl | ⟨hne_v, hne_u, x, rfl⟩)
      · refine ⟨u, ?_⟩
        have huu : edgeReach E u u := Relation.ReflTransGen.refl
        rw [hcomp_eq u]; simp only [huu, true_or, ↓reduceIte]; rfl
      · refine ⟨x, ?_⟩
        have hnxu : ¬ edgeReach E x u := fun h => hne_u (vertComp_eq_of_reach h)
        have hnxv : ¬ edgeReach E x v := fun h => hne_v (vertComp_eq_of_reach h)
        rw [hcomp_eq x]; simp [hnxu, hnxv]
  have hU_not_in2 : U ∉ ((vertComps E).erase (vertComp E u)).erase (vertComp E v) :=
    fun h => hU_not_in (Finset.mem_erase.mp h).2
  have hCv_in_erase : vertComp E v ∈ (vertComps E).erase (vertComp E u) :=
    Finset.mem_erase.mpr ⟨hCu_ne_Cv.symm, hCv_mem⟩
  rw [hset_eq, Finset.card_insert_of_notMem hU_not_in2,
    Finset.card_erase_of_mem hCv_in_erase, Finset.card_erase_of_mem hCu_mem]
  have h2 : 2 ≤ (vertComps E).card := by
    have hsub : ({vertComp E u, vertComp E v} : Finset (Finset (Fin n))) ⊆ vertComps E := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hCu_ne_Cv] at hc; exact hc
  omega

/-- Any path between distinct vertices `u ≠ v` in `E` yields a simple edge subset `P ⊆ E`
    whose degree is odd at `u, v` and even everywhere else (hence `insert s(u, v) P` is Eulerian). -/
private lemma exists_eulerian_cycle_containing {n : ℕ} {E : Finset (Sym2 (Fin n))}
    {u v : Fin n} (huv : u ≠ v) (hnot_in : s(u, v) ∉ E) (hr : edgeReach E u v) :
    ∃ Γ : Finset (Sym2 (Fin n)), Γ ⊆ insert s(u, v) E ∧ s(u, v) ∈ Γ ∧
      ∀ w : Fin n, Even (edgeDegree Γ w) := by
  classical
  -- Induct on `edgeReach E u v` to produce a path subgraph `P ⊆ E` with odd degrees ONLY at `u, v`
  have hpath : ∀ x y : Fin n, edgeReach E x y →
      ∃ P : Finset (Sym2 (Fin n)), P ⊆ E ∧
        ∀ w : Fin n, (Even (edgeDegree P w) ↔ (w = x ↔ w = y)) := by
    intro x y hxy
    induction hxy with
    | refl =>
      refine ⟨∅, Finset.empty_subset _, fun w => ?_⟩
      have h0 : edgeDegree (∅ : Finset (Sym2 (Fin n))) w = 0 := by simp [edgeDegree]
      rw [h0]; simp
    | @tail a b _ hab ih =>
      rcases ih with ⟨P, hPE, hdeg⟩
      -- Toggle edge s(a, b) in P (symmetric difference)!
      let P' : Finset (Sym2 (Fin n)) :=
        if s(a, b) ∈ P then P.erase s(a, b) else insert s(a, b) P
      have hP'E : P' ⊆ E := by
        dsimp only [P']; split_ifs
        · exact (Finset.erase_subset _ _).trans hPE
        · exact Finset.insert_subset hab.2 hPE
      -- Toggling s(a, b) flips parity of edgeDegree ONLY at a and b!
      have hdeg_toggle : ∀ w : Fin n,
          (Even (edgeDegree P' w) ↔ ¬ Even (edgeDegree P w)) ↔ (w = a ∨ w = b) := by
        intro w
        have hstep : ∀ (Q : Finset (Sym2 (Fin n))), s(a, b) ∉ Q →
            edgeDegree (insert s(a, b) Q) w = edgeDegree Q w + (if w = a ∨ w = b then 1 else 0) := by
          intro Q hnotQ
          unfold edgeDegree
          by_cases hwa : w = a
          · subst hwa
            have hfilt : Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ insert s(w, b) Q) =
                insert b (Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ Q)) := by
              ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hzw, hmem⟩; rcases hmem with heq | hmem
                · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact Or.inl h2
                  · exact absurd h2 hzw
                · exact Or.inr ⟨hzw, hmem⟩
              · rintro (rfl | ⟨hzw, hmem⟩)
                · exact ⟨hab.1.symm, Or.inl rfl⟩
                · exact ⟨hzw, Or.inr hmem⟩
            have hnb : b ∉ Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ Q) := by
              simp [hnotQ]
            rw [hfilt, Finset.card_insert_of_notMem hnb]; simp
          · by_cases hwb : w = b
            · subst hwb
              have hfilt : Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ insert s(a, w) Q) =
                  insert a (Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ Q)) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hzw, hmem⟩; rcases hmem with heq | hmem
                  · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
                    · exact absurd h2 hzw
                    · exact Or.inl h2
                  · exact Or.inr ⟨hzw, hmem⟩
                · rintro (rfl | ⟨hzw, hmem⟩)
                  · exact ⟨hab.1, Or.inl Sym2.eq_swap⟩
                  · exact ⟨hzw, Or.inr hmem⟩
              have hna : a ∉ Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ Q) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
                intro _; rw [Sym2.eq_swap]; exact hnotQ
              rw [hfilt, Finset.card_insert_of_notMem hna]; simp
            · have hfilt : Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ insert s(a, b) Q) =
                  Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ Q) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hzw, heq | hmem⟩
                  · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact absurd rfl hwa
                    · exact absurd rfl hwb
                  · exact ⟨hzw, hmem⟩
                · rintro ⟨hzw, hmem⟩; exact ⟨hzw, Or.inr hmem⟩
              rw [hfilt]; simp [hwa, hwb]
        dsimp only [P']
        split_ifs with hmem
        · have h1 := hstep (P.erase s(a, b)) (Finset.notMem_erase _ _)
          rw [Finset.insert_erase hmem] at h1
          by_cases hw : w = a ∨ w = b
          · simp only [hw, ↓reduceIte] at h1
            rw [h1, Nat.even_add_one]; simp only [hw, iff_true]; tauto
          · simp only [hw, ↓reduceIte, add_zero] at h1
            rw [h1]; simp only [hw, iff_false]; tauto
        · have h1 := hstep P hmem
          by_cases hw : w = a ∨ w = b
          · simp only [hw, ↓reduceIte] at h1
            rw [h1, Nat.even_add_one]; simp only [hw]
          · simp only [hw, ↓reduceIte, add_zero] at h1
            rw [h1]; simp only [hw, iff_false]; tauto
      refine ⟨P', hP'E, fun w => ?_⟩
      have hne : ¬ (w = a ∧ w = b) := fun ⟨h1, h2⟩ => hab.1 (h1.symm.trans h2)
      have ht := hdeg_toggle w
      have hd := hdeg w
      tauto
  obtain ⟨P, hPE, hdeg⟩ := hpath u v hr
  refine ⟨insert s(u, v) P, Finset.insert_subset_insert _ hPE, Finset.mem_insert_self _ _, fun w => ?_⟩
  have hnotP : s(u, v) ∉ P := fun h => hnot_in (hPE h)
  have hstep : edgeDegree (insert s(u, v) P) w = edgeDegree P w + (if w = u ∨ w = v then 1 else 0) := by
    unfold edgeDegree
    by_cases hwu : w = u
    · subst hwu
      have hfilt : Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ insert s(w, v) P) =
          insert v (Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ P)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hzw, heq | hmem⟩
          · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl h2
            · exact absurd h1 huv
          · exact Or.inr ⟨hzw, hmem⟩
        · rintro (rfl | ⟨hzw, hmem⟩)
          · exact ⟨huv.symm, Or.inl rfl⟩
          · exact ⟨hzw, Or.inr hmem⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp [hnotP])]; simp
    · by_cases hwv : w = v
      · subst hwv
        have hfilt : Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ insert s(u, w) P) =
            insert u (Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ P)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hzw, heq | hmem⟩
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1.symm huv
              · exact Or.inl h2
            · exact Or.inr ⟨hzw, hmem⟩
          · rintro (rfl | ⟨hzw, hmem⟩)
            · exact ⟨huv, Or.inl Sym2.eq_swap⟩
            · exact ⟨hzw, Or.inr hmem⟩
        rw [hfilt, Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]; intro _; rw [Sym2.eq_swap]; exact hnotP)]; simp
      · have hfilt : Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ insert s(u, v) P) =
            Finset.univ.filter (fun z : Fin n => z ≠ w ∧ s(w, z) ∈ P) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hzw, heq | hmem⟩
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hwu
              · exact absurd rfl hwv
            · exact ⟨hzw, hmem⟩
          · rintro ⟨hzw, hmem⟩; exact ⟨hzw, Or.inr hmem⟩
        rw [hfilt]; simp [hwu, hwv]
  rw [hstep]
  have hd := hdeg w
  by_cases hwu : w = u
  · have hwv : w ≠ v := fun h => huv (hwu.symm.trans h)
    have hor : w = u ∨ w = v := Or.inl hwu
    simp only [hor, ↓reduceIte, Nat.even_add_one]; tauto
  · by_cases hwv : w = v
    · have hor : w = u ∨ w = v := Or.inr hwv
      simp only [hor, ↓reduceIte, Nat.even_add_one]; tauto
    · have hor : ¬ (w = u ∨ w = v) := not_or.mpr ⟨hwu, hwv⟩
      simp only [hor, ↓reduceIte, add_zero]; tauto

/-! ## 2. Cyclic Angular Slabs, Active Edges, and 1D-IVT Ordering -/

/-- Ordered pairs `(i, j)` with `i < j` representing edges of `E`. -/
private def ordEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2 ∧ s(ij.1, ij.2) ∈ E)

private lemma ordEdges_card {n : ℕ} {E : Finset (Sym2 (Fin n))} (hS : IsSimpleEdgeSet E) :
    (ordEdges E).card = E.card := by
  classical
  refine Finset.card_bij (fun ij _ => s(ij.1, ij.2)) ?_ ?_ ?_
  · intro ij hij; exact (Finset.mem_filter.mp hij).2.2
  · intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    have h1 := (Finset.mem_filter.mp hab).2.1
    have h2 := (Finset.mem_filter.mp hcd).2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := fun h => hS s(a, b) he (Sym2.mk_isDiag_iff.mpr h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, Sym2.eq_swap ▸ he⟩, Sym2.eq_swap⟩

/-- Sample angle `α_k ∈ [0, 2π)` inside cyclic slab `k : Fin n`:
    `α_0 = 0`, and `α_k = (θ(k-1) + θ k) / 2` for `k > 0`. -/
private noncomputable def slabAngle {n : ℕ} (D : PolarGTDrawing n) (k : Fin n) : ℝ :=
  if h : k.1 = 0 then 0 else (D.θ ⟨k.1 - 1, by omega⟩ + D.θ k) / 2

private lemma slabAngle_mem_Ico {n : ℕ} (D : PolarGTDrawing n) (k : Fin n) :
    slabAngle D k ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  unfold slabAngle; split_ifs with h
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by linarith [D.θ_pos ⟨k.1 - 1, by omega⟩, D.θ_pos k],
           by linarith [D.θ_lt_two_pi ⟨k.1 - 1, by omega⟩, D.θ_lt_two_pi k]⟩

private lemma slabAngle_lt_θ {n : ℕ} (D : PolarGTDrawing n) (k : Fin n) :
    slabAngle D k < D.θ k := by
  unfold slabAngle; split_ifs with h
  · exact D.θ_pos k
  · have hlt : (⟨k.1 - 1, by omega⟩ : Fin n) < k := by show k.1 - 1 < k.1; omega
    linarith [D.θ_strictMono hlt]

private lemma θ_prev_lt_slabAngle {n : ℕ} (D : PolarGTDrawing n) {k : Fin n} (hk : k.1 ≠ 0) :
    D.θ ⟨k.1 - 1, by omega⟩ < slabAngle D k := by
  simp only [slabAngle, hk, ↓reduceDIte]
  have hlt : (⟨k.1 - 1, by omega⟩ : Fin n) < k := by show k.1 - 1 < k.1; omega
  linarith [D.θ_strictMono hlt]

private lemma slabAngle_ne_θ {n : ℕ} (D : PolarGTDrawing n) (k u : Fin n) :
    slabAngle D k ≠ D.θ u := by
  unfold slabAngle; split_ifs with h
  · exact ne_of_lt (D.θ_pos u)
  · by_cases huk : u.1 < k.1
    · have hle : u ≤ ⟨k.1 - 1, by omega⟩ := by show u.1 ≤ k.1 - 1; omega
      have h1 : D.θ u ≤ D.θ ⟨k.1 - 1, by omega⟩ := D.θ_strictMono.monotone hle
      have hlt : (⟨k.1 - 1, by omega⟩ : Fin n) < k := by show k.1 - 1 < k.1; omega
      linarith [D.θ_strictMono hlt]
    · have hle : k ≤ u := by show k.1 ≤ u.1; omega
      have h1 : D.θ k ≤ D.θ u := D.θ_strictMono.monotone hle
      have hlt : (⟨k.1 - 1, by omega⟩ : Fin n) < k := by show k.1 - 1 < k.1; omega
      linarith [D.θ_strictMono hlt]

private lemma slabAngle_active_iff {n : ℕ} (D : PolarGTDrawing n) (k : Fin n)
    {i j : Fin n} (hij : i < j) :
    (slabAngle D k ≤ D.θ i ∨ D.θ j ≤ slabAngle D k) ↔ (k.1 ≤ i.1 ∨ j.1 < k.1) := by
  constructor
  · rintro (h1 | h2)
    · left; by_contra hgt; push Not at hgt
      have hk0 : k.1 ≠ 0 := by omega
      have hle : i ≤ ⟨k.1 - 1, by omega⟩ := by show i.1 ≤ k.1 - 1; omega
      have := D.θ_strictMono.monotone hle
      linarith [θ_prev_lt_slabAngle D hk0]
    · right; by_contra hge; push Not at hge
      have hle : k ≤ j := by show k.1 ≤ j.1; omega
      have := D.θ_strictMono.monotone hle
      linarith [slabAngle_lt_θ D k]
  · rintro (h1 | h2)
    · left; exact le_of_lt (lt_of_lt_of_le (slabAngle_lt_θ D k) (D.θ_strictMono.monotone (show k ≤ i from h1)))
    · right
      have hk0 : k.1 ≠ 0 := by omega
      have hle : j ≤ ⟨k.1 - 1, by omega⟩ := by show j.1 ≤ k.1 - 1; omega
      exact le_of_lt (lt_of_le_of_lt (D.θ_strictMono.monotone hle) (θ_prev_lt_slabAngle D hk0))

/-- Active ordered edges of `E` in cyclic slab `k`. -/
private def slabActive {n : ℕ} (E : Finset (Sym2 (Fin n))) (k : Fin n) :
    Finset (Fin n × Fin n) :=
  (ordEdges E).filter (fun ij => k.1 ≤ ij.1.1 ∨ ij.2.1 < k.1)

private lemma slabActive_zero {n : ℕ} (hn : 0 < n) (E : Finset (Sym2 (Fin n))) :
    slabActive E ⟨0, hn⟩ = ordEdges E := by
  ext ij; simp [slabActive]

/-- Total radial evaluation of an ordered edge pair `ij` at angle `α`. -/
private noncomputable def edgeRadAt {n : ℕ} (D : PolarGTDrawing n)
    (ij : Fin n × Fin n) (α : ℝ) : ℝ :=
  if h : ij.1 < ij.2 then D.radAt ij.1 ij.2 h α else 0

/-- Two distinct active edges of a plane edge set `E` never coincide at any angle `α ∈ [0, 2π)`
    avoiding all vertices (or at a vertex angle `D.θ k` not shared by both edges). -/
private lemma edgeRadAt_ne_of_plane {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E)
    {e₁ e₂ : Fin n × Fin n} (he₁ : e₁ ∈ ordEdges E) (he₂ : e₂ ∈ ordEdges E) (hne : e₁ ≠ e₂)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (ha₁ : α ≤ D.θ e₁.1 ∨ D.θ e₁.2 ≤ α) (ha₂ : α ≤ D.θ e₂.1 ∨ D.θ e₂.2 ≤ α)
    (hnot_shared : ¬ ((α = D.θ e₁.1 ∨ α = D.θ e₁.2) ∧ (α = D.θ e₂.1 ∨ α = D.θ e₂.2))) :
    edgeRadAt D e₁ α ≠ edgeRadAt D e₂ α := by
  rcases Finset.mem_filter.mp he₁ with ⟨_, h₁, hm₁⟩
  rcases Finset.mem_filter.mp he₂ with ⟨_, h₂, hm₂⟩
  intro heq
  simp only [edgeRadAt, h₁, h₂, ↓reduceDIte] at heq
  by_cases hadj : e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2
  · have hne' : e₁.1 ≠ e₂.1 ∨ e₁.2 ≠ e₂.2 := by
      by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
    exact D.adj_disjoint e₁.1 e₁.2 h₁ e₂.1 e₂.2 h₂ hne' hadj α hα ha₁ ha₂ hnot_shared heq
  · push Not at hadj
    exact hE.2 s(e₁.1, e₁.2) hm₁ s(e₂.1, e₂.2) hm₂
      ⟨e₁.1, e₁.2, h₁, e₂.1, e₂.2, h₂, rfl, rfl, hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2,
       α, hα, ha₁, ha₂, heq⟩

/-- Non-incident active edges at vertex `k` (identical on slab `k` and slab `cycNext k`). -/
private def nonInc {n : ℕ} (E : Finset (Sym2 (Fin n))) (k : Fin n) :
    Finset (Fin n × Fin n) :=
  (slabActive E k).filter (fun e => e.1 ≠ k ∧ e.2 ≠ k)

private def incL {n : ℕ} (E : Finset (Sym2 (Fin n))) (k : Fin n) :
    Finset (Fin n × Fin n) :=
  (ordEdges E).filter (fun e => e.1 = k)

private def incR {n : ℕ} (E : Finset (Sym2 (Fin n))) (k : Fin n) :
    Finset (Fin n × Fin n) :=
  (ordEdges E).filter (fun e => e.2 = k)

private noncomputable def belowV {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (k : Fin n) : Finset (Fin n × Fin n) := by
  classical exact (nonInc E k).filter (fun e => edgeRadAt D e (D.θ k) < D.r k)

private noncomputable def aboveV {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (k : Fin n) : Finset (Fin n × Fin n) := by
  classical exact (nonInc E k).filter (fun e => D.r k < edgeRadAt D e (D.θ k))

private lemma nonInc_eq_next {n : ℕ} (E : Finset (Sym2 (Fin n))) (k : Fin n) :
    nonInc E k = (slabActive E (cycNext k)).filter (fun e => e.1 ≠ k ∧ e.2 ≠ k) := by
  ext ⟨i, j⟩
  simp only [nonInc, slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨hij, hm⟩, hact⟩, hik, hjk⟩
    refine ⟨⟨⟨hij, hm⟩, ?_⟩, hik, hjk⟩
    have hi : i.1 < n := i.2; have hj : j.1 < n := j.2; have hk : k.1 < n := k.2
    have hlt : i.1 < j.1 := hij
    have hni : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
    have hnj : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    by_cases hlast : k.1 + 1 < n
    · simp only [cycNext, hlast, ↓reduceDIte]; omega
    · simp only [cycNext, hlast, ↓reduceDIte]; omega
  · rintro ⟨⟨⟨hij, hm⟩, hact⟩, hik, hjk⟩
    refine ⟨⟨⟨hij, hm⟩, ?_⟩, hik, hjk⟩
    have hi : i.1 < n := i.2; have hj : j.1 < n := j.2; have hk : k.1 < n := k.2
    have hlt : i.1 < j.1 := hij
    have hni : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
    have hnj : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    by_cases hlast : k.1 + 1 < n
    · simp only [cycNext, hlast, ↓reduceDIte] at hact; omega
    · simp only [cycNext, hlast, ↓reduceDIte] at hact; omega

private lemma nonInc_radAt_ne_r {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {k : Fin n} {e : Fin n × Fin n} (he : e ∈ nonInc E k) :
    edgeRadAt D e (D.θ k) ≠ D.r k := by
  simp only [nonInc, slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨⟨hij, _⟩, hact⟩, h1, h2⟩
  simp only [edgeRadAt, hij, ↓reduceDIte, PolarGTDrawing.radAt]
  rcases hact with hki | hjk
  · have hlt : k < e.1 := lt_of_le_of_ne hki h1.symm
    simp only [le_of_lt (D.θ_strictMono hlt), ↓reduceIte]
    exact (D.avoid_vertex e.1 e.2 hij k h1.symm h2.symm).1 hlt
  · have hlt : e.2 < k := hjk
    have hnot : ¬ D.θ k ≤ D.θ e.1 := not_le.mpr (D.θ_strictMono (lt_trans hij hlt))
    simp only [hnot, ↓reduceIte]
    exact (D.avoid_vertex e.1 e.2 hij k h1.symm h2.symm).2 hlt

private lemma slabActive_partition_left {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (k : Fin n) :
    slabActive E k = belowV D E k ∪ incL E k ∪ aboveV D E k := by
  classical
  ext ⟨i, j⟩
  simp only [slabActive, belowV, aboveV, nonInc, incL, ordEdges, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hij, hm⟩, hact⟩
    by_cases hik : i = k
    · exact Or.inl (Or.inr ⟨⟨hij, hm⟩, hik⟩)
    · have hjk : j ≠ k := by
        intro h; subst h; have hlt : i.1 < j.1 := hij; omega
      have hmem_non : (i, j) ∈ nonInc E k := by
        simp only [nonInc, slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨⟨hij, hm⟩, hact⟩, hik, hjk⟩
      rcases lt_or_gt_of_ne (nonInc_radAt_ne_r D hmem_non) with hlt | hgt
      · exact Or.inl (Or.inl ⟨⟨⟨⟨hij, hm⟩, hact⟩, hik, hjk⟩, hlt⟩)
      · exact Or.inr ⟨⟨⟨⟨hij, hm⟩, hact⟩, hik, hjk⟩, hgt⟩
  · rintro ((⟨⟨⟨⟨hij, hm⟩, hact⟩, _, _⟩, _⟩ | ⟨⟨hij, hm⟩, rfl⟩) | ⟨⟨⟨⟨hij, hm⟩, hact⟩, _, _⟩, _⟩)
    · exact ⟨⟨hij, hm⟩, hact⟩
    · exact ⟨⟨hij, hm⟩, Or.inl le_rfl⟩
    · exact ⟨⟨hij, hm⟩, hact⟩

private lemma slabActive_partition_right {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (k : Fin n) :
    slabActive E (cycNext k) = belowV D E k ∪ incR E k ∪ aboveV D E k := by
  classical
  ext ⟨i, j⟩
  have hmem_non_iff : (i, j) ∈ nonInc E k ↔
      (i, j) ∈ slabActive E (cycNext k) ∧ i ≠ k ∧ j ≠ k := by
    rw [nonInc_eq_next, Finset.mem_filter]
  simp only [belowV, aboveV, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hact
    by_cases hjk : j = k
    · left; right
      simp only [incR, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hact).1, hjk⟩
    · have hik : i ≠ k := by
        intro h; subst h
        rcases Finset.mem_filter.mp hact with ⟨hord, hor⟩
        have hij : i.1 < j.1 := (Finset.mem_filter.mp hord).2.1
        have hj : j.1 < n := j.2
        have hlast : i.1 + 1 < n := by omega
        simp only [cycNext, hlast, ↓reduceDIte] at hor; omega
      have hnon : (i, j) ∈ nonInc E k := hmem_non_iff.mpr ⟨hact, hik, hjk⟩
      rcases lt_or_gt_of_ne (nonInc_radAt_ne_r D hnon) with hlt | hgt
      · exact Or.inl (Or.inl ⟨hnon, hlt⟩)
      · exact Or.inr ⟨hnon, hgt⟩
  · rintro ((⟨hnon, _⟩ | hR) | ⟨hnon, _⟩)
    · exact (hmem_non_iff.mp hnon).1
    · simp only [incR, slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
      rcases hR with ⟨⟨hij, hm⟩, rfl⟩
      refine ⟨⟨hij, hm⟩, ?_⟩
      by_cases hlast : j.1 + 1 < n
      · simp only [cycNext, hlast, ↓reduceDIte]; right; omega
      · simp only [cycNext, hlast, ↓reduceDIte]; left; omega
    · exact (hmem_non_iff.mp hnon).1

/-- Continuous radial parameterization of an edge `e ∈ slabActive E k` on `[α_k, θ k]`. -/
private noncomputable def leftEdgeFn {n : ℕ} (D : PolarGTDrawing n) (k : Fin n)
    (e : Fin n × Fin n) (t : ℝ) : ℝ :=
  if h : e.1 < e.2 then
    if k.1 ≤ e.1.1 then D.edgeR e.1 e.2 h (t + 2 * Real.pi) else D.edgeR e.1 e.2 h t
  else 0

private lemma leftEdgeFn_eq_radAt {n : ℕ} (D : PolarGTDrawing n) (k : Fin n)
    {E : Finset (Sym2 (Fin n))} {e : Fin n × Fin n} (he : e ∈ slabActive E k)
    {t : ℝ} (ht : t ∈ Set.Icc (slabAngle D k) (D.θ k)) :
    leftEdgeFn D k e t = edgeRadAt D e t := by
  simp only [slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨hij, _⟩, hact⟩
  simp only [leftEdgeFn, edgeRadAt, hij, ↓reduceDIte, PolarGTDrawing.radAt]
  by_cases hki : k.1 ≤ e.1.1
  · have hle : t ≤ D.θ e.1 := le_trans ht.2 (D.θ_strictMono.monotone (show k ≤ e.1 from hki))
    simp [hki, hle]
  · have hjk : e.2.1 < k.1 := hact.resolve_left hki
    have hk0 : k.1 ≠ 0 := by omega
    have hlt_e1 : e.1 < ⟨k.1 - 1, by omega⟩ := by
      have hlt : e.1.1 < e.2.1 := hij; show e.1.1 < k.1 - 1; omega
    have hnot : ¬ t ≤ D.θ e.1 := not_le.mpr
      (lt_of_lt_of_le (lt_trans (D.θ_strictMono hlt_e1) (θ_prev_lt_slabAngle D hk0)) ht.1)
    simp [hki, hnot]

private lemma leftEdgeFn_cont {n : ℕ} (D : PolarGTDrawing n) (k : Fin n)
    {E : Finset (Sym2 (Fin n))} {e : Fin n × Fin n} (he : e ∈ slabActive E k) :
    ContinuousOn (leftEdgeFn D k e) (Set.Icc (slabAngle D k) (D.θ k)) := by
  simp only [slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨hij, _⟩, hact⟩
  unfold leftEdgeFn
  simp only [hij, ↓reduceDIte]
  split_ifs with hki
  · exact (D.edgeR_cont e.1 e.2 hij).comp (continuousOn_id.add continuousOn_const)
      (fun t ht => ⟨by linarith [ht.1, (slabAngle_mem_Ico D k).1, D.θ_lt_two_pi e.2],
        by linarith [ht.2, D.θ_strictMono.monotone (show k ≤ e.1 from hki)]⟩)
  · have hjk : e.2.1 < k.1 := hact.resolve_left hki
    have hk0 : k.1 ≠ 0 := by omega
    exact (D.edgeR_cont e.1 e.2 hij).mono (fun t ht =>
      ⟨le_of_lt (lt_of_le_of_lt (D.θ_strictMono.monotone (show e.2 ≤ ⟨k.1 - 1, by omega⟩ by show e.2.1 ≤ k.1 - 1; omega))
          (lt_of_lt_of_le (θ_prev_lt_slabAngle D hk0) ht.1)),
       by linarith [ht.2, D.θ_lt_two_pi k, D.θ_pos e.1]⟩)

/-- Left-side IVT order preservation: on `[α_k, θ k]`, any two edges active in slab `k` that do
    not both touch vertex `k` preserve their strict radial order from `α_k` to `θ k`. -/
private lemma left_order_iff {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n)
    {e₁ e₂ : Fin n × Fin n} (he₁ : e₁ ∈ slabActive E k) (he₂ : e₂ ∈ slabActive E k)
    (hne : e₁ ≠ e₂) (hnot_both : ¬ (e₁.1 = k ∧ e₂.1 = k)) :
    edgeRadAt D e₁ (slabAngle D k) < edgeRadAt D e₂ (slabAngle D k) ↔
      edgeRadAt D e₁ (D.θ k) < edgeRadAt D e₂ (D.θ k) := by
  have h1 := leftEdgeFn_cont D k he₁
  have h2 := leftEdgeFn_cont D k he₂
  have hlt_a : slabAngle D k < D.θ k := slabAngle_lt_θ D k
  have hne_all : ∀ t ∈ Set.Icc (slabAngle D k) (D.θ k), leftEdgeFn D k e₁ t ≠ leftEdgeFn D k e₂ t := by
    intro t ht
    rw [leftEdgeFn_eq_radAt D k he₁ ht, leftEdgeFn_eq_radAt D k he₂ ht]
    have ht_Ico : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨le_trans (slabAngle_mem_Ico D k).1 ht.1, lt_of_le_of_lt ht.2 (D.θ_lt_two_pi k)⟩
    have hact_t : ∀ e ∈ slabActive E k, t ≤ D.θ e.1 ∨ D.θ e.2 ≤ t := by
      intro e he
      simp only [slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he.2 with hki | hjk
      · exact Or.inl (le_trans ht.2 (D.θ_strictMono.monotone (show k ≤ e.1 from hki)))
      · have hk0 : k.1 ≠ 0 := by omega
        exact Or.inr (le_of_lt (lt_of_le_of_lt
          (D.θ_strictMono.monotone (show e.2 ≤ ⟨k.1 - 1, by omega⟩ by show e.2.1 ≤ k.1 - 1; omega))
          (lt_of_lt_of_le (θ_prev_lt_slabAngle D hk0) ht.1)))
    have hnot_sh : ¬ ((t = D.θ e₁.1 ∨ t = D.θ e₁.2) ∧ (t = D.θ e₂.1 ∨ t = D.θ e₂.2)) := by
      rintro ⟨ht1, ht2⟩
      have htu : ∀ u : Fin n, t = D.θ u → u = k := by
        intro u htu; by_contra huk
        rcases lt_or_gt_of_ne huk with hlt | hgt
        · have hk0 : k.1 ≠ 0 := by have : u.1 < k.1 := hlt; omega
          have hle : u ≤ ⟨k.1 - 1, by omega⟩ := by have : u.1 < k.1 := hlt; show u.1 ≤ k.1 - 1; omega
          linarith [D.θ_strictMono.monotone hle, θ_prev_lt_slabAngle D hk0, ht.1]
        · linarith [D.θ_strictMono hgt, ht.2]
      have h1k : e₁.1 = k := by
        rcases ht1 with h | h
        · exact htu _ h
        · exfalso; have hk2 := htu _ h
          have ha := (Finset.mem_filter.mp he₁).2
          have hij : e₁.1.1 < e₁.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1
          rw [hk2] at hij; omega
      have h2k : e₂.1 = k := by
        rcases ht2 with h | h
        · exact htu _ h
        · exfalso; have hk2 := htu _ h
          have ha := (Finset.mem_filter.mp he₂).2
          have hij : e₂.1.1 < e₂.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1
          rw [hk2] at hij; omega
      exact hnot_both ⟨h1k, h2k⟩
    exact edgeRadAt_ne_of_plane D hE (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne
      ht_Ico (hact_t e₁ he₁) (hact_t e₂ he₂) hnot_sh
  have hcont_sub : ContinuousOn (fun t => leftEdgeFn D k e₁ t - leftEdgeFn D k e₂ t)
      (Set.Icc (slabAngle D k) (D.θ k)) := h1.sub h2
  have hL1 := leftEdgeFn_eq_radAt D k he₁ ⟨le_rfl, le_of_lt hlt_a⟩
  have hL2 := leftEdgeFn_eq_radAt D k he₂ ⟨le_rfl, le_of_lt hlt_a⟩
  have hR1 := leftEdgeFn_eq_radAt D k he₁ ⟨le_of_lt hlt_a, le_rfl⟩
  have hR2 := leftEdgeFn_eq_radAt D k he₂ ⟨le_of_lt hlt_a, le_rfl⟩
  constructor
  · intro hlt; by_contra hge; push Not at hge
    have hmem : (0 : ℝ) ∈ Set.Icc (leftEdgeFn D k e₁ (slabAngle D k) - leftEdgeFn D k e₂ (slabAngle D k))
        (leftEdgeFn D k e₁ (D.θ k) - leftEdgeFn D k e₂ (D.θ k)) :=
      ⟨by rw [hL1, hL2]; linarith, by rw [hR1, hR2]; linarith⟩
    rcases intermediate_value_Icc (le_of_lt hlt_a) hcont_sub hmem with ⟨t, ht, h0⟩
    exact hne_all t ht (sub_eq_zero.mp h0)
  · intro hlt; by_contra hge; push Not at hge
    have hmem : (0 : ℝ) ∈ Set.Icc (leftEdgeFn D k e₁ (D.θ k) - leftEdgeFn D k e₂ (D.θ k))
        (leftEdgeFn D k e₁ (slabAngle D k) - leftEdgeFn D k e₂ (slabAngle D k)) :=
      ⟨by rw [hR1, hR2]; linarith, by rw [hL1, hL2]; linarith⟩
    rcases intermediate_value_Icc' (le_of_lt hlt_a) hcont_sub hmem with ⟨t, ht, h0⟩
    exact hne_all t ht (sub_eq_zero.mp h0)

/-- Right endpoint angle `β_k` of the half-slab `[θ k, β_k]` (`α_{k+1}` if `k + 1 < n`, else `2π`). -/
private noncomputable def rightEndAngle {n : ℕ} (D : PolarGTDrawing n) (k : Fin n) : ℝ :=
  if k.1 + 1 < n then slabAngle D (cycNext k) else 2 * Real.pi

private lemma θ_lt_rightEndAngle {n : ℕ} (D : PolarGTDrawing n) (k : Fin n) :
    D.θ k < rightEndAngle D k := by
  unfold rightEndAngle; split_ifs with h
  · have h0 : (cycNext k).1 ≠ 0 := by simp only [cycNext, h, ↓reduceDIte]; omega
    have hprev : (⟨(cycNext k).1 - 1, by omega⟩ : Fin n) = k := by
      apply Fin.ext; simp only [cycNext, h, ↓reduceDIte]; omega
    simpa [hprev] using θ_prev_lt_slabAngle D h0
  · exact D.θ_lt_two_pi k

/-- Continuous radial parameterization of an edge `e ∈ slabActive E (cycNext k)` on `[θ k, β_k]`. -/
private noncomputable def rightEdgeFn {n : ℕ} (D : PolarGTDrawing n) (k : Fin n)
    (e : Fin n × Fin n) (t : ℝ) : ℝ :=
  if h : e.1 < e.2 then
    if k.1 + 1 ≤ e.1.1 then D.edgeR e.1 e.2 h (t + 2 * Real.pi) else D.edgeR e.1 e.2 h t
  else 0

private lemma rightEdgeFn_at_start {n : ℕ} (D : PolarGTDrawing n) (k : Fin n)
    {E : Finset (Sym2 (Fin n))} {e : Fin n × Fin n} (he : e ∈ slabActive E (cycNext k)) :
    rightEdgeFn D k e (D.θ k) = edgeRadAt D e (D.θ k) := by
  simp only [slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨hij, _⟩, hact⟩
  simp only [rightEdgeFn, edgeRadAt, hij, ↓reduceDIte, PolarGTDrawing.radAt]
  by_cases hki : k.1 + 1 ≤ e.1.1
  · have hle : D.θ k ≤ D.θ e.1 := D.θ_strictMono.monotone (show k ≤ e.1 by show k.1 ≤ e.1.1; omega)
    simp [hki, hle]
  · have hlt_i : e.1 < k := by
      have hi : e.1.1 < n := e.1.2; have hj : e.2.1 < n := e.2.2; have hk : k.1 < n := k.2
      have h1 : e.1.1 < e.2.1 := hij
      by_cases hlast : k.1 + 1 < n
      · simp only [cycNext, hlast, ↓reduceDIte] at hact; show e.1.1 < k.1; omega
      · show e.1.1 < k.1; omega
    have hnot : ¬ D.θ k ≤ D.θ e.1 := not_le.mpr (D.θ_strictMono hlt_i)
    simp [hki, hnot]

private lemma rightEdgeFn_at_end {n : ℕ} (D : PolarGTDrawing n) (k : Fin n)
    {E : Finset (Sym2 (Fin n))} {e : Fin n × Fin n} (he : e ∈ slabActive E (cycNext k)) :
    rightEdgeFn D k e (rightEndAngle D k) = edgeRadAt D e (slabAngle D (cycNext k)) := by
  simp only [slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨hij, _⟩, hact⟩
  simp only [rightEdgeFn, edgeRadAt, hij, ↓reduceDIte, PolarGTDrawing.radAt, rightEndAngle]
  by_cases hlast : k.1 + 1 < n
  · simp only [hlast, ↓reduceIte]
    simp only [cycNext, hlast, ↓reduceDIte] at hact
    by_cases hki : k.1 + 1 ≤ e.1.1
    · have hle : slabAngle D (cycNext k) ≤ D.θ e.1 :=
        le_of_lt (lt_of_lt_of_le (slabAngle_lt_θ D (cycNext k))
          (D.θ_strictMono.monotone (show cycNext k ≤ e.1 by
            change (cycNext k).1 ≤ e.1.1; simp only [cycNext, hlast, ↓reduceDIte]; exact hki)))
      simp [hki, hle]
    · have hjk : e.2.1 < k.1 + 1 := hact.resolve_left hki
      have h0 : (cycNext k).1 ≠ 0 := by simp only [cycNext, hlast, ↓reduceDIte]; omega
      have hle_prev : e.1 ≤ ⟨(cycNext k).1 - 1, by omega⟩ := by
        have : e.1.1 < e.2.1 := hij
        change e.1.1 ≤ (cycNext k).1 - 1; simp only [cycNext, hlast, ↓reduceDIte]; omega
      have hnot : ¬ slabAngle D (cycNext k) ≤ D.θ e.1 :=
        not_le.mpr (lt_of_le_of_lt (D.θ_strictMono.monotone hle_prev) (θ_prev_lt_slabAngle D h0))
      simp [hki, hnot]
  · simp only [hlast, ↓reduceIte]
    have hnot_ki : ¬ k.1 + 1 ≤ e.1.1 := by have := e.1.2; omega
    have hα0 : slabAngle D (cycNext k) = 0 := by
      have h0 : (cycNext k).1 = 0 := by simp only [cycNext, hlast, ↓reduceDIte]
      simp only [slabAngle, h0, ↓reduceDIte]
    rw [hα0]
    simp [hnot_ki, le_of_lt (D.θ_pos e.1)]

private lemma rightEdgeFn_cont {n : ℕ} (D : PolarGTDrawing n) (k : Fin n)
    {E : Finset (Sym2 (Fin n))} {e : Fin n × Fin n} (he : e ∈ slabActive E (cycNext k)) :
    ContinuousOn (rightEdgeFn D k e) (Set.Icc (D.θ k) (rightEndAngle D k)) := by
  simp only [slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨hij, _⟩, hact⟩
  unfold rightEdgeFn; simp only [hij, ↓reduceDIte]
  split_ifs with hki
  · have hlast : k.1 + 1 < n := by have := e.1.2; omega
    have hβ_le : rightEndAngle D k ≤ D.θ e.1 := by
      simp only [rightEndAngle, hlast, ↓reduceIte]
      exact le_of_lt (lt_of_lt_of_le (slabAngle_lt_θ D (cycNext k))
        (D.θ_strictMono.monotone (show cycNext k ≤ e.1 by
          change (cycNext k).1 ≤ e.1.1; simp only [cycNext, hlast, ↓reduceDIte]; exact hki)))
    exact (D.edgeR_cont e.1 e.2 hij).comp (continuousOn_id.add continuousOn_const)
      (fun t ht => ⟨by linarith [ht.1, D.θ_pos k, D.θ_lt_two_pi e.2], by linarith [ht.2]⟩)
  · have hj_le : e.2 ≤ k := by
      have hk := k.2; have hj := e.2.2
      by_cases hlast : k.1 + 1 < n
      · simp only [cycNext, hlast, ↓reduceDIte] at hact; show e.2.1 ≤ k.1; omega
      · show e.2.1 ≤ k.1; omega
    have hβ_le : rightEndAngle D k ≤ 2 * Real.pi := by
      unfold rightEndAngle; split_ifs
      · exact le_of_lt (slabAngle_mem_Ico D (cycNext k)).2
      · exact le_rfl
    exact (D.edgeR_cont e.1 e.2 hij).mono (fun t ht =>
      ⟨le_trans (D.θ_strictMono.monotone hj_le) ht.1, by linarith [ht.2, D.θ_pos e.1]⟩)

/-- Right-side IVT order preservation: on `[θ k, β_k]`, any two edges active in slab `cycNext k`
    that do not both touch vertex `k` preserve their strict radial order from `θ k` to `α_{cycNext k}`. -/
private lemma right_order_iff {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n)
    {e₁ e₂ : Fin n × Fin n} (he₁ : e₁ ∈ slabActive E (cycNext k)) (he₂ : e₂ ∈ slabActive E (cycNext k))
    (hne : e₁ ≠ e₂) (hnot_both : ¬ (e₁.2 = k ∧ e₂.2 = k)) :
    edgeRadAt D e₁ (D.θ k) < edgeRadAt D e₂ (D.θ k) ↔
      edgeRadAt D e₁ (slabAngle D (cycNext k)) < edgeRadAt D e₂ (slabAngle D (cycNext k)) := by
  have h1 := rightEdgeFn_cont D k he₁
  have h2 := rightEdgeFn_cont D k he₂
  have hlt_b : D.θ k < rightEndAngle D k := θ_lt_rightEndAngle D k
  have hne_all : ∀ t ∈ Set.Icc (D.θ k) (rightEndAngle D k),
      rightEdgeFn D k e₁ t ≠ rightEdgeFn D k e₂ t := by
    intro t ht
    by_cases ht_end : t = rightEndAngle D k
    · subst ht_end
      rw [rightEdgeFn_at_end D k he₁, rightEdgeFn_at_end D k he₂]
      exact edgeRadAt_ne_of_plane D hE (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne
        (slabAngle_mem_Ico D (cycNext k))
        ((slabAngle_active_iff D (cycNext k) (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1).mpr
          (Finset.mem_filter.mp he₁).2)
        ((slabAngle_active_iff D (cycNext k) (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1).mpr
          (Finset.mem_filter.mp he₂).2)
        (fun ⟨hA, _⟩ => by rcases hA with h | h <;> exact slabAngle_ne_θ D (cycNext k) _ h)
    · have ht_lt : t < rightEndAngle D k := lt_of_le_of_ne ht.2 ht_end
      have ht_Ico : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        refine ⟨le_trans (le_of_lt (D.θ_pos k)) ht.1, ?_⟩
        unfold rightEndAngle at ht_lt; split_ifs at ht_lt
        · exact lt_trans ht_lt (slabAngle_mem_Ico D (cycNext k)).2
        · exact ht_lt
      have heq_rad : ∀ e ∈ slabActive E (cycNext k),
          rightEdgeFn D k e t = edgeRadAt D e t ∧ (t ≤ D.θ e.1 ∨ D.θ e.2 ≤ t) := by
        intro e he
        simp only [slabActive, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨hij, _⟩, hact⟩
        simp only [rightEdgeFn, edgeRadAt, hij, ↓reduceDIte, PolarGTDrawing.radAt]
        by_cases hki : k.1 + 1 ≤ e.1.1
        · have hlast : k.1 + 1 < n := by have := e.1.2; omega
          have hβ_lt : rightEndAngle D k < D.θ e.1 := by
            simp only [rightEndAngle, hlast, ↓reduceIte]
            exact lt_of_lt_of_le (slabAngle_lt_θ D (cycNext k))
              (D.θ_strictMono.monotone (show cycNext k ≤ e.1 by
                change (cycNext k).1 ≤ e.1.1; simp only [cycNext, hlast, ↓reduceDIte]; exact hki))
          have hle : t ≤ D.θ e.1 := le_of_lt (lt_trans ht_lt hβ_lt)
          exact ⟨by simp [hki, hle], Or.inl hle⟩
        · have hj_le : e.2 ≤ k := by
            have hk := k.2; have hj := e.2.2
            by_cases hlast : k.1 + 1 < n
            · simp only [cycNext, hlast, ↓reduceDIte] at hact; show e.2.1 ≤ k.1; omega
            · show e.2.1 ≤ k.1; omega
          have hi_lt : e.1 < k := lt_of_lt_of_le hij hj_le
          have hnot : ¬ t ≤ D.θ e.1 := not_le.mpr (lt_of_lt_of_le (D.θ_strictMono hi_lt) ht.1)
          exact ⟨by simp [hki, hnot], Or.inr (le_trans (D.θ_strictMono.monotone hj_le) ht.1)⟩
      rw [(heq_rad e₁ he₁).1, (heq_rad e₂ he₂).1]
      have hnot_sh : ¬ ((t = D.θ e₁.1 ∨ t = D.θ e₁.2) ∧ (t = D.θ e₂.1 ∨ t = D.θ e₂.2)) := by
        rintro ⟨ht1, ht2⟩
        have htu : ∀ u : Fin n, t = D.θ u → u = k := by
          intro u htu; by_contra huk
          rcases lt_or_gt_of_ne huk with hlt | hgt
          · linarith [D.θ_strictMono hlt, ht.1]
          · have hlast : k.1 + 1 < n := by have : k.1 < u.1 := hgt; have := u.2; omega
            have hβ_lt : rightEndAngle D k < D.θ u := by
              simp only [rightEndAngle, hlast, ↓reduceIte]
              exact lt_of_lt_of_le (slabAngle_lt_θ D (cycNext k))
                (D.θ_strictMono.monotone (show cycNext k ≤ u by
                  change (cycNext k).1 ≤ u.1; simp only [cycNext, hlast, ↓reduceDIte]
                  have : k.1 < u.1 := hgt; omega))
            linarith
        have h1k : e₁.2 = k := by
          rcases ht1 with h | h
          · exfalso; have hk1 := htu _ h
            have ha := (Finset.mem_filter.mp he₁).2
            have hij : e₁.1.1 < e₁.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1
            have hj := e₁.2.2; rw [hk1] at hij
            have hlast : k.1 + 1 < n := by omega
            simp only [cycNext, hlast, ↓reduceDIte, hk1] at ha; omega
          · exact htu _ h
        have h2k : e₂.2 = k := by
          rcases ht2 with h | h
          · exfalso; have hk1 := htu _ h
            have ha := (Finset.mem_filter.mp he₂).2
            have hij : e₂.1.1 < e₂.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1
            have hj := e₂.2.2; rw [hk1] at hij
            have hlast : k.1 + 1 < n := by omega
            simp only [cycNext, hlast, ↓reduceDIte, hk1] at ha; omega
          · exact htu _ h
        exact hnot_both ⟨h1k, h2k⟩
      exact edgeRadAt_ne_of_plane D hE (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne
        ht_Ico (heq_rad e₁ he₁).2 (heq_rad e₂ he₂).2 hnot_sh
  have hcont_sub : ContinuousOn (fun t => rightEdgeFn D k e₁ t - rightEdgeFn D k e₂ t)
      (Set.Icc (D.θ k) (rightEndAngle D k)) := h1.sub h2
  have hL1 := rightEdgeFn_at_start D k he₁
  have hL2 := rightEdgeFn_at_start D k he₂
  have hR1 := rightEdgeFn_at_end D k he₁
  have hR2 := rightEdgeFn_at_end D k he₂
  constructor
  · intro hlt; by_contra hge; push Not at hge
    have hmem : (0 : ℝ) ∈ Set.Icc (rightEdgeFn D k e₁ (D.θ k) - rightEdgeFn D k e₂ (D.θ k))
        (rightEdgeFn D k e₁ (rightEndAngle D k) - rightEdgeFn D k e₂ (rightEndAngle D k)) :=
      ⟨by rw [hL1, hL2]; linarith, by rw [hR1, hR2]; linarith⟩
    rcases intermediate_value_Icc (le_of_lt hlt_b) hcont_sub hmem with ⟨t, ht, h0⟩
    exact hne_all t ht (sub_eq_zero.mp h0)
  · intro hlt; by_contra hge; push Not at hge
    have hmem : (0 : ℝ) ∈ Set.Icc (rightEdgeFn D k e₁ (rightEndAngle D k) - rightEdgeFn D k e₂ (rightEndAngle D k))
        (rightEdgeFn D k e₁ (D.θ k) - rightEdgeFn D k e₂ (D.θ k)) :=
      ⟨by rw [hR1, hR2]; linarith, by rw [hL1, hL2]; linarith⟩
    rcases intermediate_value_Icc' (le_of_lt hlt_b) hcont_sub hmem with ⟨t, ht, h0⟩
    exact hne_all t ht (sub_eq_zero.mp h0)

private lemma incL_radAt_eq_r {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {k : Fin n} {e : Fin n × Fin n} (he : e ∈ incL E k) :
    edgeRadAt D e (D.θ k) = D.r k := by
  simp only [incL, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨hij, _⟩, rfl⟩
  simp [edgeRadAt, hij, PolarGTDrawing.radAt, D.edgeR_end]

private lemma incR_radAt_eq_r {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {k : Fin n} {e : Fin n × Fin n} (he : e ∈ incR E k) :
    edgeRadAt D e (D.θ k) = D.r k := by
  simp only [incR, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨hij, _⟩, rfl⟩
  have hnot : ¬ D.θ e.2 ≤ D.θ e.1 := not_le.mpr (D.θ_strictMono hij)
  simp [edgeRadAt, hij, PolarGTDrawing.radAt, hnot, D.edgeR_start]

/-! ## 3. Vertical Rank, Finite Dual Graph `Gap E`, and Euler's Inequality -/

/-- 0-indexed vertical rank of an active edge `e` in slab `k` (`0 ≤ rank < |slabActive E k|`). -/
private noncomputable def edgeRank {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (k : Fin n) (e : Fin n × Fin n) : ℕ := by
  classical
  exact ((slabActive E k).filter (fun e' => edgeRadAt D e' (slabAngle D k) < edgeRadAt D e (slabAngle D k))).card

private lemma edgeRank_lt {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {k : Fin n} {e : Fin n × Fin n} (he : e ∈ slabActive E k) :
    edgeRank D E k e < (slabActive E k).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨e, he, by simp⟩

private lemma edgeRank_lt_iff {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n)
    {e₁ e₂ : Fin n × Fin n} (he₁ : e₁ ∈ slabActive E k) (he₂ : e₂ ∈ slabActive E k) :
    edgeRank D E k e₁ < edgeRank D E k e₂ ↔
      edgeRadAt D e₁ (slabAngle D k) < edgeRadAt D e₂ (slabAngle D k) := by
  classical
  have hmono : ∀ a b, a ∈ slabActive E k → b ∈ slabActive E k →
      edgeRadAt D a (slabAngle D k) < edgeRadAt D b (slabAngle D k) →
      edgeRank D E k a < edgeRank D E k b := by
    intro a b ha hb hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, by simp⟩
    · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
  constructor
  · intro hlt; by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hne : e₁ ≠ e₂ := fun h => by subst h; exact lt_irrefl _ hlt
      exact edgeRadAt_ne_of_plane D hE (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne
        (slabAngle_mem_Ico D k)
        ((slabAngle_active_iff D k (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1).mpr (Finset.mem_filter.mp he₁).2)
        ((slabAngle_active_iff D k (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1).mpr (Finset.mem_filter.mp he₂).2)
        (fun ⟨hA, _⟩ => by rcases hA with h | h <;> exact slabAngle_ne_θ D k _ h) heq.symm
    · exact lt_asymm hlt (hmono e₂ e₁ he₂ he₁ hgt)
  · exact hmono e₁ e₂ he₁ he₂

private lemma edgeRank_injOn {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n) :
    Set.InjOn (edgeRank D E k) (slabActive E k : Set (Fin n × Fin n)) := by
  intro e₁ he₁ e₂ he₂ heq
  by_contra hne
  have hne_r := edgeRadAt_ne_of_plane D hE
    (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne
    (slabAngle_mem_Ico D k)
    ((slabAngle_active_iff D k (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1).mpr (Finset.mem_filter.mp he₁).2)
    ((slabAngle_active_iff D k (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1).mpr (Finset.mem_filter.mp he₂).2)
    (fun ⟨hA, _⟩ => by rcases hA with h | h <;> exact slabAngle_ne_θ D k _ h)
  rcases lt_or_gt_of_ne hne_r with h | h
  · exact ne_of_lt ((edgeRank_lt_iff D hE k he₁ he₂).mpr h) heq
  · exact ne_of_gt ((edgeRank_lt_iff D hE k he₂ he₁).mpr h) heq

private lemma edgeRank_surj {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n)
    {r : ℕ} (hr : r < (slabActive E k).card) :
    ∃ e ∈ slabActive E k, edgeRank D E k e = r := by
  classical
  have him : (slabActive E k).image (edgeRank D E k) = Finset.range (slabActive E k).card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      exact Finset.mem_range.mpr (edgeRank_lt D he)
    · rw [Finset.card_range, Finset.card_image_of_injOn (edgeRank_injOn D hE k)]
  have hmem : r ∈ (slabActive E k).image (edgeRank D E k) := by rw [him]; exact Finset.mem_range.mpr hr
  exact Finset.mem_image.mp hmem

/-- Block-order laws for `edgeRank` across vertex `k` (`belowV < incL/incR < aboveV`). -/
private lemma rank_belowV_eq {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n)
    {e : Fin n × Fin n} (he : e ∈ belowV D E k) :
    edgeRank D E k e < (belowV D E k).card ∧
    edgeRank D E (cycNext k) e = edgeRank D E k e := by
  classical
  have he_non : e ∈ nonInc E k := (Finset.mem_filter.mp he).1
  have he_lt_r : edgeRadAt D e (D.θ k) < D.r k := (Finset.mem_filter.mp he).2
  have he_L : e ∈ slabActive E k := (Finset.mem_filter.mp he_non).1
  have he_R : e ∈ slabActive E (cycNext k) := (Finset.mem_filter.mp (nonInc_eq_next E k ▸ he_non)).1
  have he_n1 : e.1 ≠ k := (Finset.mem_filter.mp he_non).2.1
  have he_n2 : e.2 ≠ k := (Finset.mem_filter.mp he_non).2.2
  have hfilt_L : (slabActive E k).filter (fun e' => edgeRadAt D e' (slabAngle D k) < edgeRadAt D e (slabAngle D k)) =
      (belowV D E k).filter (fun e' => edgeRadAt D e' (D.θ k) < edgeRadAt D e (D.θ k)) := by
    ext e'; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he', hlt⟩
      have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt_k := (left_order_iff D hE k he' he_L hne (fun ⟨_, h⟩ => he_n1 h)).mp hlt
      rw [slabActive_partition_left D E k] at he'
      simp only [Finset.mem_union] at he'
      rcases he' with (hb | hL) | ha
      · exact ⟨hb, hlt_k⟩
      · linarith [incL_radAt_eq_r D hL]
      · linarith [(Finset.mem_filter.mp ha).2]
    · rintro ⟨hb, hlt_k⟩
      have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt_k
      have he'_L : e' ∈ slabActive E k := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      exact ⟨he'_L, (left_order_iff D hE k he'_L he_L hne (fun ⟨_, h⟩ => he_n1 h)).mpr hlt_k⟩
  have hfilt_R : (slabActive E (cycNext k)).filter
      (fun e' => edgeRadAt D e' (slabAngle D (cycNext k)) < edgeRadAt D e (slabAngle D (cycNext k))) =
      (belowV D E k).filter (fun e' => edgeRadAt D e' (D.θ k) < edgeRadAt D e (D.θ k)) := by
    ext e'; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he', hlt⟩
      have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt_k := (right_order_iff D hE k he' he_R hne (fun ⟨_, h⟩ => he_n2 h)).mpr hlt
      rw [slabActive_partition_right D E k] at he'
      simp only [Finset.mem_union] at he'
      rcases he' with (hb | hR) | ha
      · exact ⟨hb, hlt_k⟩
      · linarith [incR_radAt_eq_r D hR]
      · linarith [(Finset.mem_filter.mp ha).2]
    · rintro ⟨hb, hlt_k⟩
      have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt_k
      have he'_R : e' ∈ slabActive E (cycNext k) :=
        (Finset.mem_filter.mp (nonInc_eq_next E k ▸ (Finset.mem_filter.mp hb).1)).1
      exact ⟨he'_R, (right_order_iff D hE k he'_R he_R hne (fun ⟨_, h⟩ => he_n2 h)).mp hlt_k⟩
  refine ⟨?_, ?_⟩
  · unfold edgeRank; rw [hfilt_L]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨e, he, by simp⟩
  · unfold edgeRank; rw [hfilt_R, hfilt_L]

private lemma rank_incL_bounds {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n)
    {e : Fin n × Fin n} (he : e ∈ incL E k) :
    (belowV D E k).card ≤ edgeRank D E k e ∧ edgeRank D E k e < (belowV D E k).card + (incL E k).card := by
  classical
  have he_L : e ∈ slabActive E k := by
    rw [slabActive_partition_left D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
  have he_r : edgeRadAt D e (D.θ k) = D.r k := incL_radAt_eq_r D he
  have hsub1 : belowV D E k ⊆ (slabActive E k).filter
      (fun e' => edgeRadAt D e' (slabAngle D k) < edgeRadAt D e (slabAngle D k)) := by
    intro e' he'
    have he'_non := (Finset.mem_filter.mp he').1
    have he'_L : e' ∈ slabActive E k := (Finset.mem_filter.mp he'_non).1
    have hne : e' ≠ e := fun h => by subst h; exact (Finset.mem_filter.mp he'_non).2.1 (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨he'_L, (left_order_iff D hE k he'_L he_L hne
      (fun ⟨h1, _⟩ => (Finset.mem_filter.mp he'_non).2.1 h1)).mpr ?_⟩
    rw [he_r]; exact (Finset.mem_filter.mp he').2
  have hsub2 : (slabActive E k).filter
      (fun e' => edgeRadAt D e' (slabAngle D k) < edgeRadAt D e (slabAngle D k)) ⊆
      (belowV D E k ∪ incL E k).erase e := by
    intro e' he'
    rcases Finset.mem_filter.mp he' with ⟨he'_L, hlt⟩
    have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
    refine Finset.mem_erase.mpr ⟨hne, ?_⟩
    rw [slabActive_partition_left D E k] at he'_L
    simp only [Finset.mem_union] at he'_L ⊢
    rcases he'_L with (hb | hL) | ha
    · exact Or.inl hb
    · exact Or.inr hL
    · exfalso
      have he'_non := (Finset.mem_filter.mp ha).1
      have hlt_k := (left_order_iff D hE k (Finset.mem_filter.mp he'_non).1 he_L hne
        (fun ⟨h1, _⟩ => (Finset.mem_filter.mp he'_non).2.1 h1)).mp hlt
      linarith [(Finset.mem_filter.mp ha).2, he_r]
  have hdisj : Disjoint (belowV D E k) (incL E k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1 (Finset.mem_filter.mp hx2).2
  have h1 := Finset.card_le_card hsub1
  have h2 := Finset.card_le_card hsub2
  rw [Finset.card_erase_of_mem (Finset.mem_union_right _ he), Finset.card_union_of_disjoint hdisj] at h2
  have hpos : 0 < (belowV D E k).card + (incL E k).card := by
    have : 0 < (incL E k).card := Finset.card_pos.mpr ⟨e, he⟩; omega
  exact ⟨h1, by unfold edgeRank; omega⟩

private lemma rank_incR_bounds {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n)
    {e : Fin n × Fin n} (he : e ∈ incR E k) :
    (belowV D E k).card ≤ edgeRank D E (cycNext k) e ∧
    edgeRank D E (cycNext k) e < (belowV D E k).card + (incR E k).card := by
  classical
  have he_R : e ∈ slabActive E (cycNext k) := by
    rw [slabActive_partition_right D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
  have he_r : edgeRadAt D e (D.θ k) = D.r k := incR_radAt_eq_r D he
  have hsub1 : belowV D E k ⊆ (slabActive E (cycNext k)).filter
      (fun e' => edgeRadAt D e' (slabAngle D (cycNext k)) < edgeRadAt D e (slabAngle D (cycNext k))) := by
    intro e' he'
    have he'_non := (Finset.mem_filter.mp he').1
    have he'_R : e' ∈ slabActive E (cycNext k) := (Finset.mem_filter.mp (nonInc_eq_next E k ▸ he'_non)).1
    have hne : e' ≠ e := fun h => by subst h; exact (Finset.mem_filter.mp he'_non).2.2 (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨he'_R, (right_order_iff D hE k he'_R he_R hne
      (fun ⟨h1, _⟩ => (Finset.mem_filter.mp he'_non).2.2 h1)).mp ?_⟩
    rw [he_r]; exact (Finset.mem_filter.mp he').2
  have hsub2 : (slabActive E (cycNext k)).filter
      (fun e' => edgeRadAt D e' (slabAngle D (cycNext k)) < edgeRadAt D e (slabAngle D (cycNext k))) ⊆
      (belowV D E k ∪ incR E k).erase e := by
    intro e' he'
    rcases Finset.mem_filter.mp he' with ⟨he'_R, hlt⟩
    have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
    refine Finset.mem_erase.mpr ⟨hne, ?_⟩
    rw [slabActive_partition_right D E k] at he'_R
    simp only [Finset.mem_union] at he'_R ⊢
    rcases he'_R with (hb | hR) | ha
    · exact Or.inl hb
    · exact Or.inr hR
    · exfalso
      have he'_non := (Finset.mem_filter.mp ha).1
      have hlt_k := (right_order_iff D hE k (Finset.mem_filter.mp (nonInc_eq_next E k ▸ he'_non)).1 he_R hne
        (fun ⟨h1, _⟩ => (Finset.mem_filter.mp he'_non).2.2 h1)).mpr hlt
      linarith [(Finset.mem_filter.mp ha).2, he_r]
  have hdisj : Disjoint (belowV D E k) (incR E k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.2 (Finset.mem_filter.mp hx2).2
  have h1 := Finset.card_le_card hsub1
  have h2 := Finset.card_le_card hsub2
  rw [Finset.card_erase_of_mem (Finset.mem_union_right _ he), Finset.card_union_of_disjoint hdisj] at h2
  have hpos : 0 < (belowV D E k).card + (incR E k).card := by
    have : 0 < (incR E k).card := Finset.card_pos.mpr ⟨e, he⟩; omega
  exact ⟨h1, by unfold edgeRank; omega⟩

private lemma rank_aboveV_eq {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (k : Fin n)
    {e : Fin n × Fin n} (he : e ∈ aboveV D E k) :
    (belowV D E k).card + (incL E k).card ≤ edgeRank D E k e ∧
    (belowV D E k).card + (incR E k).card ≤ edgeRank D E (cycNext k) e ∧
    edgeRank D E k e + (incR E k).card = edgeRank D E (cycNext k) e + (incL E k).card := by
  classical
  have he_non : e ∈ nonInc E k := (Finset.mem_filter.mp he).1
  have he_gt_r : D.r k < edgeRadAt D e (D.θ k) := (Finset.mem_filter.mp he).2
  have he_L : e ∈ slabActive E k := (Finset.mem_filter.mp he_non).1
  have he_R : e ∈ slabActive E (cycNext k) := (Finset.mem_filter.mp (nonInc_eq_next E k ▸ he_non)).1
  have he_n1 : e.1 ≠ k := (Finset.mem_filter.mp he_non).2.1
  have he_n2 : e.2 ≠ k := (Finset.mem_filter.mp he_non).2.2
  let A_lt := (aboveV D E k).filter (fun e' => edgeRadAt D e' (D.θ k) < edgeRadAt D e (D.θ k))
  have hfilt_L : (slabActive E k).filter (fun e' => edgeRadAt D e' (slabAngle D k) < edgeRadAt D e (slabAngle D k)) =
      belowV D E k ∪ incL E k ∪ A_lt := by
    ext e'; simp only [Finset.mem_filter, Finset.mem_union, A_lt]
    constructor
    · rintro ⟨he', hlt⟩
      have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt_k := (left_order_iff D hE k he' he_L hne (fun ⟨_, h⟩ => he_n1 h)).mp hlt
      rw [slabActive_partition_left D E k] at he'; simp only [Finset.mem_union] at he'
      rcases he' with (hb | hL) | ha
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hL)
      · exact Or.inr ⟨ha, hlt_k⟩
    · rintro ((hb | hL) | ⟨ha, hlt_k⟩)
      · have he'_L : e' ∈ slabActive E k := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
        have hne : e' ≠ e := fun h => by subst h; linarith [(Finset.mem_filter.mp hb).2]
        exact ⟨he'_L, (left_order_iff D hE k he'_L he_L hne (fun ⟨_, h⟩ => he_n1 h)).mpr
          (lt_trans (Finset.mem_filter.mp hb).2 he_gt_r)⟩
      · have he'_L : e' ∈ slabActive E k := by
          rw [slabActive_partition_left D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
        have hne : e' ≠ e := fun h => by subst h; exact he_n1 (Finset.mem_filter.mp hL).2
        exact ⟨he'_L, (left_order_iff D hE k he'_L he_L hne (fun ⟨_, h⟩ => he_n1 h)).mpr
          (by rw [incL_radAt_eq_r D hL]; exact he_gt_r)⟩
      · have he'_L : e' ∈ slabActive E k := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt_k
        exact ⟨he'_L, (left_order_iff D hE k he'_L he_L hne (fun ⟨_, h⟩ => he_n1 h)).mpr hlt_k⟩
  have hfilt_R : (slabActive E (cycNext k)).filter
      (fun e' => edgeRadAt D e' (slabAngle D (cycNext k)) < edgeRadAt D e (slabAngle D (cycNext k))) =
      belowV D E k ∪ incR E k ∪ A_lt := by
    ext e'; simp only [Finset.mem_filter, Finset.mem_union, A_lt]
    constructor
    · rintro ⟨he', hlt⟩
      have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt_k := (right_order_iff D hE k he' he_R hne (fun ⟨_, h⟩ => he_n2 h)).mpr hlt
      rw [slabActive_partition_right D E k] at he'; simp only [Finset.mem_union] at he'
      rcases he' with (hb | hR) | ha
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hR)
      · exact Or.inr ⟨ha, hlt_k⟩
    · rintro ((hb | hR) | ⟨ha, hlt_k⟩)
      · have he'_R : e' ∈ slabActive E (cycNext k) :=
          (Finset.mem_filter.mp (nonInc_eq_next E k ▸ (Finset.mem_filter.mp hb).1)).1
        have hne : e' ≠ e := fun h => by subst h; linarith [(Finset.mem_filter.mp hb).2]
        exact ⟨he'_R, (right_order_iff D hE k he'_R he_R hne (fun ⟨_, h⟩ => he_n2 h)).mp
          (lt_trans (Finset.mem_filter.mp hb).2 he_gt_r)⟩
      · have he'_R : e' ∈ slabActive E (cycNext k) := by
          rw [slabActive_partition_right D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
        have hne : e' ≠ e := fun h => by subst h; exact he_n2 (Finset.mem_filter.mp hR).2
        exact ⟨he'_R, (right_order_iff D hE k he'_R he_R hne (fun ⟨_, h⟩ => he_n2 h)).mp
          (by rw [incR_radAt_eq_r D hR]; exact he_gt_r)⟩
      · have he'_R : e' ∈ slabActive E (cycNext k) :=
          (Finset.mem_filter.mp (nonInc_eq_next E k ▸ (Finset.mem_filter.mp ha).1)).1
        have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt_k
        exact ⟨he'_R, (right_order_iff D hE k he'_R he_R hne (fun ⟨_, h⟩ => he_n2 h)).mp hlt_k⟩
  have hd_bL : Disjoint (belowV D E k) (incL E k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1 (Finset.mem_filter.mp hx2).2
  have hd_bR : Disjoint (belowV D E k) (incR E k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.2 (Finset.mem_filter.mp hx2).2
  have hd_bLA : Disjoint (belowV D E k ∪ incL E k) A_lt := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxa : D.r k < edgeRadAt D x (D.θ k) := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
    rcases Finset.mem_union.mp hx1 with hb | hL
    · linarith [(Finset.mem_filter.mp hb).2]
    · linarith [incL_radAt_eq_r D hL]
  have hd_bRA : Disjoint (belowV D E k ∪ incR E k) A_lt := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxa : D.r k < edgeRadAt D x (D.θ k) := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
    rcases Finset.mem_union.mp hx1 with hb | hR
    · linarith [(Finset.mem_filter.mp hb).2]
    · linarith [incR_radAt_eq_r D hR]
  have hL_card : edgeRank D E k e = (belowV D E k).card + (incL E k).card + A_lt.card := by
    unfold edgeRank; rw [hfilt_L, Finset.card_union_of_disjoint hd_bLA, Finset.card_union_of_disjoint hd_bL]
  have hR_card : edgeRank D E (cycNext k) e = (belowV D E k).card + (incR E k).card + A_lt.card := by
    unfold edgeRank; rw [hfilt_R, Finset.card_union_of_disjoint hd_bRA, Finset.card_union_of_disjoint hd_bR]
  omega

private lemma slabActive_card_partition {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (k : Fin n) :
    (slabActive E k).card = (belowV D E k).card + (incL E k).card + (aboveV D E k).card ∧
    (slabActive E (cycNext k)).card = (belowV D E k).card + (incR E k).card + (aboveV D E k).card := by
  classical
  have hd_bL : Disjoint (belowV D E k) (incL E k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1 (Finset.mem_filter.mp hx2).2
  have hd_bR : Disjoint (belowV D E k) (incR E k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.2 (Finset.mem_filter.mp hx2).2
  have hd_bLA : Disjoint (belowV D E k ∪ incL E k) (aboveV D E k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxa : D.r k < edgeRadAt D x (D.θ k) := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_union.mp hx1 with hb | hL
    · linarith [(Finset.mem_filter.mp hb).2]
    · linarith [incL_radAt_eq_r D hL]
  have hd_bRA : Disjoint (belowV D E k ∪ incR E k) (aboveV D E k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxa : D.r k < edgeRadAt D x (D.θ k) := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_union.mp hx1 with hb | hR
    · linarith [(Finset.mem_filter.mp hb).2]
    · linarith [incR_radAt_eq_r D hR]
  constructor
  · rw [slabActive_partition_left D E k, Finset.card_union_of_disjoint hd_bLA,
      Finset.card_union_of_disjoint hd_bL]
  · rw [slabActive_partition_right D E k, Finset.card_union_of_disjoint hd_bRA,
      Finset.card_union_of_disjoint hd_bR]

/-- Finite set of slab-gaps `(k, g)` with `0 ≤ g ≤ |slabActive E k|`. -/
private def Gap {n : ℕ} (E : Finset (Sym2 (Fin n))) : Type :=
  { p : Fin n × ℕ // p.2 ≤ (slabActive E p.1).card }

private noncomputable instance {n : ℕ} (E : Finset (Sym2 (Fin n))) : Fintype (Gap E) := by
  classical
  let U : Finset (Fin n × ℕ) := Finset.univ.biUnion (fun k =>
    (Finset.range ((slabActive E k).card + 1)).image (fun g => (k, g)))
  refine ⟨Finset.subtype (fun p : Fin n × ℕ => p.2 ≤ (slabActive E p.1).card) U, ?_⟩
  intro ⟨⟨k, g⟩, hg⟩
  change (⟨(k, g), hg⟩ : Gap E) ∈ Finset.subtype (fun p : Fin n × ℕ => p.2 ≤ (slabActive E p.1).card) U
  simp only [Finset.mem_subtype, U, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  exact ⟨k, g, Nat.lt_succ_of_le hg, rfl, rfl⟩

/-- Directed gluing across vertex `k` from slab `k` to slab `cycNext k`. -/
private def glueForward {n : ℕ} (D : PolarGTDrawing n) (E : Finset (Sym2 (Fin n)))
    (p q : Gap E) : Prop :=
  let k := p.1.1
  q.1.1 = cycNext k ∧
  ((p.1.2 ≤ (belowV D E k).card ∧ q.1.2 = p.1.2) ∨
   ((belowV D E k).card + (incL E k).card ≤ p.1.2 ∧
    q.1.2 + (incL E k).card = p.1.2 + (incR E k).card))

private def glueStep {n : ℕ} (D : PolarGTDrawing n) (E : Finset (Sym2 (Fin n)))
    (p q : Gap E) : Prop :=
  glueForward D E p q ∨ glueForward D E q p

private def gapEquiv {n : ℕ} (D : PolarGTDrawing n) (E : Finset (Sym2 (Fin n))) :
    Gap E → Gap E → Prop :=
  Relation.ReflTransGen (glueStep D E)

private lemma gapEquiv_symm {n : ℕ} {D : PolarGTDrawing n} {E : Finset (Sym2 (Fin n))}
    {p q : Gap E} (h : gapEquiv D E p q) : gapEquiv D E q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Face (connected component in `Gap E`) of a gap `p`. -/
private noncomputable def gapFace {n : ℕ} (D : PolarGTDrawing n) (E : Finset (Sym2 (Fin n)))
    (p : Gap E) : Finset (Gap E) := by
  classical exact Finset.univ.filter (fun q => gapEquiv D E p q)

/-- Set of all faces (connected components of `Gap E`). -/
private noncomputable def faceSet {n : ℕ} (D : PolarGTDrawing n) (E : Finset (Sym2 (Fin n))) :
    Finset (Finset (Gap E)) := by
  classical exact Finset.univ.image (gapFace D E)

private lemma gapFace_eq_of_equiv {n : ℕ} {D : PolarGTDrawing n} {E : Finset (Sym2 (Fin n))}
    {p q : Gap E} (h : gapEquiv D E p q) : gapFace D E p = gapFace D E q := by
  classical
  ext r; simp only [gapFace, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hpr => Relation.ReflTransGen.trans (gapEquiv_symm h) hpr,
         fun hqr => Relation.ReflTransGen.trans h hqr⟩

private lemma gapFace_eq_iff {n : ℕ} {D : PolarGTDrawing n} {E : Finset (Sym2 (Fin n))}
    {p q : Gap E} : gapFace D E p = gapFace D E q ↔ gapEquiv D E p q := by
  classical
  refine ⟨fun h => ?_, gapFace_eq_of_equiv⟩
  have hq : q ∈ gapFace D E q := by
    simp only [gapFace, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  rw [← h] at hq
  exact (Finset.mem_filter.mp hq).2

/-- Number of edges of `Γ ⊆ E` active in slab `p.1.1` sitting above gap `p.1.2`. -/
private noncomputable def gapAboveCount {n : ℕ} (D : PolarGTDrawing n)
    (E Γ : Finset (Sym2 (Fin n))) (p : Gap E) : ℕ := by
  classical
  exact ((slabActive E p.1.1).filter (fun e => s(e.1, e.2) ∈ Γ ∧ p.1.2 ≤ edgeRank D E p.1.1 e)).card

private lemma incL_incR_degree {n : ℕ} {E Γ : Finset (Sym2 (Fin n))} (hΓ : Γ ⊆ E) (k : Fin n) :
    ((incL E k).filter (fun e => s(e.1, e.2) ∈ Γ)).card +
    ((incR E k).filter (fun e => s(e.1, e.2) ∈ Γ)).card = edgeDegree Γ k := by
  classical
  unfold edgeDegree
  let S_L := Finset.univ.filter (fun u : Fin n => k < u ∧ s(k, u) ∈ Γ)
  let S_R := Finset.univ.filter (fun u : Fin n => u < k ∧ s(k, u) ∈ Γ)
  have hL_card : ((incL E k).filter (fun e => s(e.1, e.2) ∈ Γ)).card = S_L.card := by
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro ⟨i, j⟩ h; simp only [incL, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases h with ⟨⟨⟨hij, _⟩, rfl⟩, hm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hm⟩
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      exact Prod.ext (ha1.trans ha2.symm) heq
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨_, hku, hm⟩
      exact ⟨(k, u), (by simp only [incL, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨⟨⟨hku, hΓ hm⟩, trivial⟩, hm⟩), rfl⟩
  have hR_card : ((incR E k).filter (fun e => s(e.1, e.2) ∈ Γ)).card = S_R.card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro ⟨i, j⟩ h; simp only [incR, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases h with ⟨⟨⟨hij, _⟩, rfl⟩, hm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, Sym2.eq_swap ▸ hm⟩
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      exact Prod.ext heq (ha1.trans ha2.symm)
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨_, huk, hm⟩
      exact ⟨(u, k), (by simp only [incR, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨⟨⟨huk, hΓ (Sym2.eq_swap ▸ hm)⟩, trivial⟩, Sym2.eq_swap ▸ hm⟩), rfl⟩
  have hdisj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hunion : S_L ∪ S_R = Finset.univ.filter (fun u : Fin n => u ≠ k ∧ s(k, u) ∈ Γ) := by
    ext u; simp only [S_L, S_R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, m⟩ | ⟨h, m⟩)
      · exact ⟨ne_of_gt h, m⟩
      · exact ⟨ne_of_lt h, m⟩
    · rintro ⟨hne, m⟩; rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨h, m⟩
      · exact Or.inl ⟨h, m⟩
  rw [hL_card, hR_card, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Combinatorial invariance of `gapAboveCount % 2` for any Eulerian subgraph `Γ ⊆ E`. -/
private lemma gapAboveCount_mod_two_eq {n : ℕ} (D : PolarGTDrawing n)
    {E Γ : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E) (hΓ : Γ ⊆ E)
    (hEul : ∀ u : Fin n, Even (edgeDegree Γ u)) {p q : Gap E} (h : gapEquiv D E p q) :
    gapAboveCount D E Γ p % 2 = gapAboveCount D E Γ q % 2 := by
  classical
  have hfwd : ∀ a b : Gap E, glueForward D E a b →
      gapAboveCount D E Γ a % 2 = gapAboveCount D E Γ b % 2 := by
    intro ⟨⟨k, g⟩, hg⟩ ⟨⟨k', g'⟩, hg'⟩ ⟨hk', hcases⟩
    dsimp only at hk' hcases; subst hk'
    have hdisj_L : Disjoint ((belowV D E k).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g ≤ edgeRank D E k e))
        ((incL E k).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g ≤ edgeRank D E k e)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1).2.1
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
    have hdisj_R : Disjoint ((belowV D E k).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g' ≤ edgeRank D E (cycNext k) e))
        ((incR E k).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g' ≤ edgeRank D E (cycNext k) e)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
    rcases hcases with ⟨hgb, hgg'⟩ | ⟨hga, hg_shift⟩
    · subst g'
      -- On both sides: belowV-with-rank≥g, ALL of incL (resp. incR), and ALL of aboveV!
      let B_g := (belowV D E k).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g ≤ edgeRank D E k e)
      let A_all := (aboveV D E k).filter (fun e => s(e.1, e.2) ∈ Γ)
      let L_all := (incL E k).filter (fun e => s(e.1, e.2) ∈ Γ)
      let R_all := (incR E k).filter (fun e => s(e.1, e.2) ∈ Γ)
      have hL_eq : (slabActive E k).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g ≤ edgeRank D E k e) =
          B_g ∪ L_all ∪ A_all := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union, B_g, L_all, A_all]
        rw [slabActive_partition_left D E k]; simp only [Finset.mem_union]
        constructor
        · rintro ⟨(hb | hL) | ha, hm, hr⟩
          · exact Or.inl (Or.inl ⟨hb, hm, hr⟩)
          · exact Or.inl (Or.inr ⟨hL, hm⟩)
          · exact Or.inr ⟨ha, hm⟩
        · rintro ((⟨hb, hm, hr⟩ | ⟨hL, hm⟩) | ⟨ha, hm⟩)
          · exact ⟨Or.inl (Or.inl hb), hm, hr⟩
          · exact ⟨Or.inl (Or.inr hL), hm, le_trans hgb (rank_incL_bounds D hE k hL).1⟩
          · exact ⟨Or.inr ha, hm, le_trans hgb (le_trans (Nat.le_add_right _ _) (rank_aboveV_eq D hE k ha).1)⟩
      have hR_eq : (slabActive E (cycNext k)).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g ≤ edgeRank D E (cycNext k) e) =
          B_g ∪ R_all ∪ A_all := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union, B_g, R_all, A_all]
        rw [slabActive_partition_right D E k]; simp only [Finset.mem_union]
        constructor
        · rintro ⟨(hb | hR) | ha, hm, hr⟩
          · rw [(rank_belowV_eq D hE k hb).2] at hr; exact Or.inl (Or.inl ⟨hb, hm, hr⟩)
          · exact Or.inl (Or.inr ⟨hR, hm⟩)
          · exact Or.inr ⟨ha, hm⟩
        · rintro ((⟨hb, hm, hr⟩ | ⟨hR, hm⟩) | ⟨ha, hm⟩)
          · exact ⟨Or.inl (Or.inl hb), hm, by rw [(rank_belowV_eq D hE k hb).2]; exact hr⟩
          · exact ⟨Or.inl (Or.inr hR), hm, le_trans hgb (rank_incR_bounds D hE k hR).1⟩
          · exact ⟨Or.inr ha, hm, le_trans hgb (le_trans (Nat.le_add_right _ _) (rank_aboveV_eq D hE k ha).2.1)⟩
      have hd1 : Disjoint B_g L_all := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hd2 : Disjoint B_g R_all := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hd3 : Disjoint (B_g ∪ L_all) A_all := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have hxa := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        rcases Finset.mem_union.mp h1 with hb | hL
        · linarith [(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2]
        · linarith [incL_radAt_eq_r D (Finset.mem_filter.mp hL).1]
      have hd4 : Disjoint (B_g ∪ R_all) A_all := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have hxa := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        rcases Finset.mem_union.mp h1 with hb | hR
        · linarith [(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2]
        · linarith [incR_radAt_eq_r D (Finset.mem_filter.mp hR).1]
      have hcL : gapAboveCount D E Γ ⟨(k, g), hg⟩ = B_g.card + L_all.card + A_all.card := by
        unfold gapAboveCount; rw [hL_eq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1]
      have hcR : gapAboveCount D E Γ ⟨(cycNext k, g), hg'⟩ = B_g.card + R_all.card + A_all.card := by
        unfold gapAboveCount; rw [hR_eq, Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd2]
      obtain ⟨m, hm⟩ := hEul k
      have hsum : L_all.card + R_all.card = edgeDegree Γ k := incL_incR_degree hΓ k
      rw [hcL, hcR]; omega
    · -- Only aboveV edges can have rank ≥ g (resp. ≥ g'), and they match identically!
      have heq_set : (slabActive E k).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g ≤ edgeRank D E k e) =
          (slabActive E (cycNext k)).filter (fun e => s(e.1, e.2) ∈ Γ ∧ g' ≤ edgeRank D E (cycNext k) e) := by
        ext e; simp only [Finset.mem_filter]
        rw [slabActive_partition_left D E k, slabActive_partition_right D E k]
        simp only [Finset.mem_union]
        constructor
        · rintro ⟨(hb | hL) | ha, hm, hr⟩
          · have := (rank_belowV_eq D hE k hb).1; omega
          · have := (rank_incL_bounds D hE k hL).2; omega
          · have hsh := (rank_aboveV_eq D hE k ha).2.2
            exact ⟨Or.inr ha, hm, by omega⟩
        · rintro ⟨(hb | hR) | ha, hm, hr⟩
          · have := (rank_belowV_eq D hE k hb).1; have := (rank_belowV_eq D hE k hb).2; omega
          · have := (rank_incR_bounds D hE k hR).2; omega
          · have hsh := (rank_aboveV_eq D hE k ha).2.2
            exact ⟨Or.inr ha, hm, by omega⟩
      unfold gapAboveCount; rw [heq_set]
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with hf | hb
    · exact ih.trans (hfwd _ _ hf)
    · exact ih.trans (hfwd _ _ hb).symm

/-- Forgetful map `π : Gap (insert e₀ E) → Gap E` merging the two gaps around `e₀`. -/
private noncomputable def forgetGap {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {u v : Fin n} (huv : u < v) (hnot : s(u, v) ∉ E)
    (p : Gap (insert s(u, v) E)) : Gap E := by
  classical
  let E' := insert s(u, v) E
  rcases p with ⟨⟨k, g⟩, hg⟩
  dsimp only at hg
  refine if hact : (u, v) ∈ slabActive E' k then
      ⟨(k, if g ≤ edgeRank D E' k (u, v) then g else g - 1), ?_⟩
    else ⟨(k, g), ?_⟩
  · have hsub : slabActive E' k = insert (u, v) (slabActive E k) := by
      ext ⟨a, b⟩; simp only [slabActive, ordEdges, E', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, heq | hm⟩, ha⟩
        · rcases Sym2.eq_iff.mp heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · exact Or.inl ⟨ha', hb'⟩
          · subst a; subst b; exact absurd (lt_trans hab huv) (lt_irrefl _)
        · exact Or.inr ⟨⟨hab, hm⟩, ha⟩
      · rintro (⟨rfl, rfl⟩ | ⟨⟨hab, hm⟩, ha⟩)
        · exact ⟨⟨huv, Or.inl rfl⟩, (Finset.mem_filter.mp hact).2⟩
        · exact ⟨⟨hab, Or.inr hm⟩, ha⟩
    have hnot_act : (u, v) ∉ slabActive E k := fun h => hnot (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2
    have hcard : (slabActive E' k).card = (slabActive E k).card + 1 := by
      rw [hsub, Finset.card_insert_of_notMem hnot_act]
    have hlt := edgeRank_lt D hact
    dsimp only [E'] at hcard hlt ⊢; split_ifs <;> omega
  · have heq : slabActive E' k = slabActive E k := by
      ext ⟨a, b⟩; simp only [slabActive, ordEdges, E', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨hab, heq | hm⟩, ha⟩
        · rcases Sym2.eq_iff.mp heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · subst a; subst b
            exact absurd (show (u, v) ∈ slabActive E' k by
              simp only [slabActive, ordEdges, E', Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]; exact ⟨⟨huv, Or.inl trivial⟩, ha⟩) hact
          · subst a; subst b; exact absurd (lt_trans hab huv) (lt_irrefl _)
        · exact ⟨⟨hab, hm⟩, ha⟩
      · rintro ⟨⟨hab, hm⟩, ha⟩; exact ⟨⟨hab, Or.inr hm⟩, ha⟩
    dsimp only; rw [← heq]; exact hg

private lemma forgetGap_val_of_mem {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {u v : Fin n} (huv : u < v) (hnot : s(u, v) ∉ E)
    (p : Gap (insert s(u, v) E)) (hact : (u, v) ∈ slabActive (insert s(u, v) E) p.1.1) :
    (forgetGap D huv hnot p).1 =
      (p.1.1, if p.1.2 ≤ edgeRank D (insert s(u, v) E) p.1.1 (u, v) then p.1.2 else p.1.2 - 1) := by
  classical rcases p with ⟨⟨k, g⟩, hg⟩; simp only [forgetGap, hact, ↓reduceDIte]

private lemma forgetGap_val_of_notMem {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {u v : Fin n} (huv : u < v) (hnot : s(u, v) ∉ E)
    (p : Gap (insert s(u, v) E)) (hact : (u, v) ∉ slabActive (insert s(u, v) E) p.1.1) :
    (forgetGap D huv hnot p).1 = (p.1.1, p.1.2) := by
  classical rcases p with ⟨⟨k, g⟩, hg⟩; simp only [forgetGap, hact, ↓reduceDIte]

private lemma forgetGap_surj {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {u v : Fin n} (huv : u < v) (hnot : s(u, v) ∉ E) :
    Function.Surjective (forgetGap D huv hnot) := by
  classical
  intro ⟨⟨k, g⟩, hg⟩
  let E' := insert s(u, v) E
  have hsub : slabActive E k ⊆ slabActive E' k := by
    intro x hx; simp only [slabActive, ordEdges, E', Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert] at hx ⊢
    exact ⟨⟨hx.1.1, Or.inr hx.1.2⟩, hx.2⟩
  have hle_card : (slabActive E k).card ≤ (slabActive E' k).card := Finset.card_le_card hsub
  by_cases hact : (u, v) ∈ slabActive E' k
  · have hnot_act : (u, v) ∉ slabActive E k := fun h => hnot (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2
    have hcard : (slabActive E' k).card = (slabActive E k).card + 1 := by
      have heq : slabActive E' k = insert (u, v) (slabActive E k) := by
        ext ⟨a, b⟩; simp only [slabActive, ordEdges, E', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hab, heq | hm⟩, ha⟩
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd (lt_trans hab huv) (lt_irrefl _)
          · exact Or.inr ⟨⟨hab, hm⟩, ha⟩
        · rintro (⟨rfl, rfl⟩ | ⟨⟨hab, hm⟩, ha⟩)
          · exact ⟨⟨huv, Or.inl rfl⟩, (Finset.mem_filter.mp hact).2⟩
          · exact ⟨⟨hab, Or.inr hm⟩, ha⟩
      rw [heq, Finset.card_insert_of_notMem hnot_act]
    by_cases hle : g ≤ edgeRank D E' k (u, v)
    · refine ⟨⟨(k, g), le_trans hg hle_card⟩, ?_⟩
      apply Subtype.ext; simp [forgetGap, E', hact, hle]
    · refine ⟨⟨(k, g + 1), by dsimp only [E'] at hcard hg ⊢; omega⟩, ?_⟩
      apply Subtype.ext
      have hnot_le : ¬ g + 1 ≤ edgeRank D E' k (u, v) := by omega
      simp [forgetGap, E', hact, hnot_le]
  · refine ⟨⟨(k, g), le_trans hg hle_card⟩, ?_⟩
    apply Subtype.ext; simp [forgetGap, E', hact]

private lemma forgetGap_glueForward {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {u v : Fin n} (huv : u < v) (hnot : s(u, v) ∉ E)
    (hE' : IsPlaneEdgeSet D.crossSystem (insert s(u, v) E))
    {p q : Gap (insert s(u, v) E)} (h : glueForward D (insert s(u, v) E) p q) :
    glueForward D E (forgetGap D huv hnot p) (forgetGap D huv hnot q) := by
  classical
  let E' := insert s(u, v) E
  rcases p with ⟨⟨k, g⟩, hg⟩; rcases q with ⟨⟨k', g'⟩, hg'⟩
  rcases h with ⟨hk', hcases⟩; dsimp only at hk' hcases; subst hk'
  have hord_eq : ordEdges E' = insert (u, v) (ordEdges E) := by
    ext ⟨a, b⟩; simp only [ordEdges, E', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, heq | hm⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd (lt_trans hab huv) (lt_irrefl _)
      · exact Or.inr ⟨hab, hm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hab, hm⟩)
      · exact ⟨huv, Or.inl rfl⟩
      · exact ⟨hab, Or.inr hm⟩
  have hnot_ord : (u, v) ∉ ordEdges E := fun h => hnot (Finset.mem_filter.mp h).2.2
  have hnot_incL : (u, v) ∉ incL E k := fun h => hnot_ord (Finset.mem_filter.mp h).1
  have hnot_incR : (u, v) ∉ incR E k := fun h => hnot_ord (Finset.mem_filter.mp h).1
  have hnot_bV : (u, v) ∉ belowV D E k := fun h =>
    hnot_ord (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
  have hnot_aV : (u, v) ∉ aboveV D E k := fun h =>
    hnot_ord (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
  have hL_eq : incL E' k = if u = k then insert (u, v) (incL E k) else incL E k := by
    split_ifs with hu
    · ext x; simp only [incL, hord_eq, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hm, hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hx⟩
      · rintro (rfl | ⟨hm, hx⟩)
        · exact ⟨Or.inl rfl, hu⟩
        · exact ⟨Or.inr hm, hx⟩
    · ext x; simp only [incL, hord_eq, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hm, hx⟩
        · exact absurd hx hu
        · exact ⟨hm, hx⟩
      · rintro ⟨hm, hx⟩; exact ⟨Or.inr hm, hx⟩
  have hR_eq : incR E' k = if v = k then insert (u, v) (incR E k) else incR E k := by
    split_ifs with hv
    · ext x; simp only [incR, hord_eq, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hm, hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hx⟩
      · rintro (rfl | ⟨hm, hx⟩)
        · exact ⟨Or.inl rfl, hv⟩
        · exact ⟨Or.inr hm, hx⟩
    · ext x; simp only [incR, hord_eq, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hm, hx⟩
        · exact absurd hx hv
        · exact ⟨hm, hx⟩
      · rintro ⟨hm, hx⟩; exact ⟨Or.inr hm, hx⟩
  have hb_eq : belowV D E' k =
      if (u, v) ∈ belowV D E' k then insert (u, v) (belowV D E k) else belowV D E k := by
    split_ifs with hb
    · ext x; simp only [belowV, nonInc, slabActive, hord_eq, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨⟨⟨rfl | hm, ha⟩, hn⟩, hr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨⟨hm, ha⟩, hn⟩, hr⟩
      · rintro (rfl | ⟨⟨⟨hm, ha⟩, hn⟩, hr⟩)
        · simp only [belowV, nonInc, slabActive, hord_eq, Finset.mem_filter, Finset.mem_insert] at hb
          simpa using hb
        · exact ⟨⟨⟨Or.inr hm, ha⟩, hn⟩, hr⟩
    · ext x; simp only [belowV, nonInc, slabActive, hord_eq, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨⟨⟨rfl | hm, ha⟩, hn⟩, hr⟩
        · exfalso; apply hb
          simp only [belowV, nonInc, slabActive, hord_eq, Finset.mem_filter, Finset.mem_insert]
          exact ⟨⟨⟨Or.inl trivial, ha⟩, hn⟩, hr⟩
        · exact ⟨⟨⟨hm, ha⟩, hn⟩, hr⟩
      · rintro ⟨⟨⟨hm, ha⟩, hn⟩, hr⟩; exact ⟨⟨⟨Or.inr hm, ha⟩, hn⟩, hr⟩
  -- Five disjoint cases for (u, v) at vertex k: incL, incR, belowV, aboveV, or inactive on both slabs!
  by_cases h_inL : (u, v) ∈ incL E' k
  · have hu_k : u = k := (Finset.mem_filter.mp h_inL).2
    have hv_ne : v ≠ k := fun h => ne_of_lt huv (hu_k.trans h.symm)
    have hact_L : (u, v) ∈ slabActive E' k := by
      rw [slabActive_partition_left D E' k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ h_inL)
    have hact_R : (u, v) ∉ slabActive E' (cycNext k) := by
      intro hmem; rw [slabActive_partition_right D E' k] at hmem
      simp only [Finset.mem_union] at hmem
      rcases hmem with (hb | hR) | ha
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1 hu_k
      · exact hv_ne (Finset.mem_filter.mp hR).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1 hu_k
    have hnb : (u, v) ∉ belowV D E' k := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1 hu_k
    have hcL : (incL E' k).card = (incL E k).card + 1 := by
      rw [hL_eq]; split_ifs
      exact Finset.card_insert_of_notMem hnot_incL
    have hcR : (incR E' k).card = (incR E k).card := by rw [hR_eq]; simp only [hv_ne, ↓reduceIte]
    have hcb : (belowV D E' k).card = (belowV D E k).card := by rw [hb_eq]; simp only [hnb, ↓reduceIte]
    have hrk := rank_incL_bounds D hE' k h_inL
    dsimp only [glueForward]
    rw [forgetGap_val_of_mem D huv hnot ⟨(k, g), hg⟩ hact_L,
        forgetGap_val_of_notMem D huv hnot ⟨(cycNext k, g'), hg'⟩ hact_R]
    dsimp only
    refine ⟨rfl, ?_⟩
    dsimp only [E'] at hrk hcL hcR hcb hcases
    rcases hcases with ⟨hgb, hgg'⟩ | ⟨hga, hsh⟩
    · have hle : g ≤ edgeRank D (insert s(u, v) E) k (u, v) := by omega
      left; simp only [hle, ↓reduceIte]; omega
    · have hgt : ¬ g ≤ edgeRank D (insert s(u, v) E) k (u, v) := by omega
      right; simp only [hgt, ↓reduceIte]; omega
  · by_cases h_inR : (u, v) ∈ incR E' k
    · have hv_k : v = k := (Finset.mem_filter.mp h_inR).2
      have hu_ne : u ≠ k := fun h => ne_of_lt huv (h.trans hv_k.symm)
      have hact_R : (u, v) ∈ slabActive E' (cycNext k) := by
        rw [slabActive_partition_right D E' k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ h_inR)
      have hact_L : (u, v) ∉ slabActive E' k := by
        intro hmem; rw [slabActive_partition_left D E' k] at hmem
        simp only [Finset.mem_union] at hmem
        rcases hmem with (hb | hL) | ha
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.2 hv_k
        · exact hu_ne (Finset.mem_filter.mp hL).2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2 hv_k
      have hnb : (u, v) ∉ belowV D E' k := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2 hv_k
      have hcL : (incL E' k).card = (incL E k).card := by rw [hL_eq]; simp only [hu_ne, ↓reduceIte]
      have hcR : (incR E' k).card = (incR E k).card + 1 := by
        rw [hR_eq]; split_ifs
        exact Finset.card_insert_of_notMem hnot_incR
      have hcb : (belowV D E' k).card = (belowV D E k).card := by rw [hb_eq]; simp only [hnb, ↓reduceIte]
      have hrk := rank_incR_bounds D hE' k h_inR
      dsimp only [glueForward]
      rw [forgetGap_val_of_notMem D huv hnot ⟨(k, g), hg⟩ hact_L,
          forgetGap_val_of_mem D huv hnot ⟨(cycNext k, g'), hg'⟩ hact_R]
      dsimp only
      refine ⟨rfl, ?_⟩
      dsimp only [E'] at hrk hcL hcR hcb hcases
      rcases hcases with ⟨hgb, hgg'⟩ | ⟨hga, hsh⟩
      · have hle : g' ≤ edgeRank D (insert s(u, v) E) (cycNext k) (u, v) := by omega
        left; simp only [hle, ↓reduceIte]; omega
      · have hgt : ¬ g' ≤ edgeRank D (insert s(u, v) E) (cycNext k) (u, v) := by omega
        right; simp only [hgt, ↓reduceIte]; omega
    · have hu_ne : u ≠ k := fun h => h_inL (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, Finset.mem_insert_self _ _⟩, h⟩)
      have hv_ne : v ≠ k := fun h => h_inR (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, Finset.mem_insert_self _ _⟩, h⟩)
      have hcL : (incL E' k).card = (incL E k).card := by rw [hL_eq]; simp only [hu_ne, ↓reduceIte]
      have hcR : (incR E' k).card = (incR E k).card := by rw [hR_eq]; simp only [hv_ne, ↓reduceIte]
      by_cases h_bV : (u, v) ∈ belowV D E' k
      · have hnon := (Finset.mem_filter.mp h_bV).1
        have hact_L : (u, v) ∈ slabActive E' k := (Finset.mem_filter.mp hnon).1
        have hact_R : (u, v) ∈ slabActive E' (cycNext k) := (Finset.mem_filter.mp (nonInc_eq_next E' k ▸ hnon)).1
        have hcb : (belowV D E' k).card = (belowV D E k).card + 1 := by
          rw [hb_eq]; split_ifs
          exact Finset.card_insert_of_notMem hnot_bV
        have hrk := rank_belowV_eq D hE' k h_bV
        dsimp only [glueForward]
        rw [forgetGap_val_of_mem D huv hnot ⟨(k, g), hg⟩ hact_L,
            forgetGap_val_of_mem D huv hnot ⟨(cycNext k, g'), hg'⟩ hact_R]
        dsimp only
        refine ⟨rfl, ?_⟩
        dsimp only [E'] at hrk hcL hcR hcb hcases
        rcases hcases with ⟨hgb, hgg'⟩ | ⟨hga, hsh⟩
        · left; subst g'
          rw [hrk.2]; split_ifs <;> omega
        · right
          have h1 : ¬ g ≤ edgeRank D (insert s(u, v) E) k (u, v) := by omega
          have h2 : ¬ g' ≤ edgeRank D (insert s(u, v) E) (cycNext k) (u, v) := by omega
          simp only [h1, h2, ↓reduceIte]; omega
      · have hcb : (belowV D E' k).card = (belowV D E k).card := by rw [hb_eq]; simp only [h_bV, ↓reduceIte]
        by_cases h_aV : (u, v) ∈ aboveV D E' k
        · have hnon := (Finset.mem_filter.mp h_aV).1
          have hact_L : (u, v) ∈ slabActive E' k := (Finset.mem_filter.mp hnon).1
          have hact_R : (u, v) ∈ slabActive E' (cycNext k) := (Finset.mem_filter.mp (nonInc_eq_next E' k ▸ hnon)).1
          have hrk := rank_aboveV_eq D hE' k h_aV
          dsimp only [glueForward]
          rw [forgetGap_val_of_mem D huv hnot ⟨(k, g), hg⟩ hact_L,
              forgetGap_val_of_mem D huv hnot ⟨(cycNext k, g'), hg'⟩ hact_R]
          dsimp only
          refine ⟨rfl, ?_⟩
          dsimp only [E'] at hrk hcL hcR hcb hcases
          rcases hcases with ⟨hgb, hgg'⟩ | ⟨hga, hsh⟩
          · left
            have h1 : g ≤ edgeRank D (insert s(u, v) E) k (u, v) := by omega
            have h2 : g' ≤ edgeRank D (insert s(u, v) E) (cycNext k) (u, v) := by omega
            simp only [h1, h2, ↓reduceIte]; omega
          · right
            have hiff : g ≤ edgeRank D (insert s(u, v) E) k (u, v) ↔
                g' ≤ edgeRank D (insert s(u, v) E) (cycNext k) (u, v) := by omega
            by_cases h1 : g ≤ edgeRank D (insert s(u, v) E) k (u, v)
            · have h2 := hiff.mp h1
              simp only [h1, h2, ↓reduceIte]; omega
            · have h2 : ¬ g' ≤ edgeRank D (insert s(u, v) E) (cycNext k) (u, v) := mt hiff.mpr h1
              simp only [h1, h2, ↓reduceIte]; omega
        · -- Inactive on BOTH slabs k and cycNext k!
          have hact_L : (u, v) ∉ slabActive E' k := by
            intro hm; rw [slabActive_partition_left D E' k] at hm
            simp only [Finset.mem_union] at hm
            rcases hm with (h | h) | h <;> first | exact h_bV h | exact h_inL h | exact h_aV h
          have hact_R : (u, v) ∉ slabActive E' (cycNext k) := by
            intro hm; rw [slabActive_partition_right D E' k] at hm
            simp only [Finset.mem_union] at hm
            rcases hm with (h | h) | h <;> first | exact h_bV h | exact h_inR h | exact h_aV h
          dsimp only [glueForward]
          rw [forgetGap_val_of_notMem D huv hnot ⟨(k, g), hg⟩ hact_L,
              forgetGap_val_of_notMem D huv hnot ⟨(cycNext k, g'), hg'⟩ hact_R]
          dsimp only
          refine ⟨rfl, ?_⟩
          change (g ≤ (belowV D E' k).card ∧ g' = g) ∨
            ((belowV D E' k).card + (incL E' k).card ≤ g ∧ g' + (incL E' k).card = g + (incR E' k).card) at hcases
          rcases hcases with ⟨hgb, hgg'⟩ | ⟨hga, hsh⟩
          · left; omega
          · right; omega

private lemma forgetGap_equiv {n : ℕ} (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {u v : Fin n} (huv : u < v) (hnot : s(u, v) ∉ E)
    (hE' : IsPlaneEdgeSet D.crossSystem (insert s(u, v) E))
    {p q : Gap (insert s(u, v) E)} (h : gapEquiv D (insert s(u, v) E) p q) :
    gapEquiv D E (forgetGap D huv hnot p) (forgetGap D huv hnot q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    apply Relation.ReflTransGen.tail ih
    rcases hstep with hf | hb
    · exact Or.inl (forgetGap_glueForward D huv hnot hE' hf)
    · exact Or.inr (forgetGap_glueForward D huv hnot hE' hb)

/-- Induced surjection `Faces(insert e₀ E) ↠ Faces(E)` (and strict increase `+ 1` on a cycle edge!). -/
private lemma faceSet_insert_le {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} {u v : Fin n} (huv : u < v) (hnot : s(u, v) ∉ E)
    (hE' : IsPlaneEdgeSet D.crossSystem (insert s(u, v) E)) :
    (faceSet D E).card ≤ (faceSet D (insert s(u, v) E)).card ∧
    (edgeReach E u v → (faceSet D E).card + 1 ≤ (faceSet D (insert s(u, v) E)).card) := by
  classical
  let E' := insert s(u, v) E
  let π := forgetGap D huv hnot
  -- Define map φ : Finset (Gap E') → Finset (Gap E) sending gapFace D E' p ↦ gapFace D E (π p)!
  have hrep : ∀ F ∈ faceSet D E', ∃ p : Gap E', gapFace D E' p = F := fun F hF =>
    let ⟨p, _, hp⟩ := Finset.mem_image.mp hF; ⟨p, hp⟩
  let φ : Finset (Gap E') → Finset (Gap E) := fun F =>
    if h : F ∈ faceSet D E' then gapFace D E (π (Classical.choose (hrep F h))) else ∅
  have hφ_eq : ∀ p : Gap E', φ (gapFace D E' p) = gapFace D E (π p) := by
    intro p
    have hm : gapFace D E' p ∈ faceSet D E' := Finset.mem_image_of_mem _ (Finset.mem_univ p)
    simp only [φ, hm, ↓reduceDIte]
    have hch := Classical.choose_spec (hrep (gapFace D E' p) hm)
    exact gapFace_eq_of_equiv (forgetGap_equiv D huv hnot hE' (gapFace_eq_iff.mp hch))
  have him_eq : (faceSet D E').image φ = faceSet D E := by
    ext G; simp only [Finset.mem_image, faceSet, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; rw [hφ_eq p]; exact ⟨π p, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨p, rfl⟩ := forgetGap_surj D huv hnot q
      exact ⟨gapFace D E' p, ⟨p, rfl⟩, hφ_eq p⟩
  refine ⟨by rw [← him_eq]; exact Finset.card_image_le, fun hreach => ?_⟩
  -- For a cycle edge s(u, v): build Eulerian cycle Γ ⊆ E' containing s(u, v), then show
  -- the two gaps around (u, v) in slab 0 lie in DIFFERENT faces of E' but map to the SAME face of E!
  obtain ⟨Γ, hΓ_sub, huv_Γ, hEul⟩ := exists_eulerian_cycle_containing (ne_of_lt huv) hnot hreach
  let k0 : Fin n := ⟨0, hn⟩
  have huv_act : (u, v) ∈ slabActive E' k0 := by
    rw [slabActive_zero hn E']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, Finset.mem_insert_self _ _⟩
  let r0 := edgeRank D E' k0 (u, v)
  have hr0_lt : r0 < (slabActive E' k0).card := edgeRank_lt D huv_act
  let p_lo : Gap E' := ⟨(k0, r0), le_of_lt hr0_lt⟩
  let p_hi : Gap E' := ⟨(k0, r0 + 1), hr0_lt⟩
  have hπ_eq : π p_lo = π p_hi := by
    apply Subtype.ext
    rw [forgetGap_val_of_mem D huv hnot p_lo huv_act, forgetGap_val_of_mem D huv hnot p_hi huv_act]
    dsimp only [p_lo, p_hi, r0]
    have hnot_le : ¬ edgeRank D E' k0 (u, v) + 1 ≤ edgeRank D E' k0 (u, v) := by omega
    simp only [show edgeRank D E' k0 (u, v) ≤ edgeRank D (insert s(u, v) E) k0 (u, v) from le_rfl,
      show ¬ edgeRank D E' k0 (u, v) + 1 ≤ edgeRank D (insert s(u, v) E) k0 (u, v) from hnot_le,
      ↓reduceIte, Nat.add_sub_cancel]
  have hφ_same : φ (gapFace D E' p_lo) = φ (gapFace D E' p_hi) := by
    rw [hφ_eq p_lo, hφ_eq p_hi, hπ_eq]
  have hcnt_step : gapAboveCount D E' Γ p_lo = gapAboveCount D E' Γ p_hi + 1 := by
    unfold gapAboveCount
    have hfilt : (slabActive E' k0).filter (fun e => s(e.1, e.2) ∈ Γ ∧ r0 ≤ edgeRank D E' k0 e) =
        insert (u, v) ((slabActive E' k0).filter (fun e => s(e.1, e.2) ∈ Γ ∧ r0 + 1 ≤ edgeRank D E' k0 e)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨he, hm, hr⟩
        rcases eq_or_lt_of_le hr with heq | hlt
        · exact Or.inl (edgeRank_injOn D hE' k0 he huv_act heq.symm)
        · exact Or.inr ⟨he, hm, hlt⟩
      · rintro (rfl | ⟨he, hm, hr⟩)
        · exact ⟨huv_act, huv_Γ, le_rfl⟩
        · exact ⟨he, hm, by omega⟩
    have hnot_hi : (u, v) ∉ (slabActive E' k0).filter (fun e => s(e.1, e.2) ∈ Γ ∧ r0 + 1 ≤ edgeRank D E' k0 e) := by
      simp [r0]
    rw [hfilt, Finset.card_insert_of_notMem hnot_hi]
  have hF_ne : gapFace D E' p_lo ≠ gapFace D E' p_hi := by
    intro heq
    have hmod := gapAboveCount_mod_two_eq D hE' hΓ_sub hEul (gapFace_eq_iff.mp heq)
    dsimp only [E'] at hcnt_step
    rw [hcnt_step] at hmod; omega
  have hmem_lo : gapFace D E' p_lo ∈ faceSet D E' := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hmem_hi : gapFace D E' p_hi ∈ faceSet D E' := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have him_erase : ((faceSet D E').erase (gapFace D E' p_hi)).image φ = faceSet D E := by
    rw [← him_eq]; ext G; simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨F, ⟨_, hF⟩, rfl⟩; exact ⟨F, hF, rfl⟩
    · rintro ⟨F, hF, rfl⟩
      by_cases hFeq : F = gapFace D E' p_hi
      · subst hFeq; exact ⟨gapFace D E' p_lo, ⟨hF_ne, hmem_lo⟩, hφ_same⟩
      · exact ⟨F, ⟨hFeq, hF⟩, rfl⟩
  have hle := Finset.card_image_le (f := φ) (s := (faceSet D E').erase (gapFace D E' p_hi))
  rw [him_erase, Finset.card_erase_of_mem hmem_hi] at hle
  have hpos : 0 < (faceSet D E').card := Finset.card_pos.mpr ⟨_, hmem_hi⟩
  dsimp only [E'] at hle hpos
  omega

/-- Exact Euler inequality on `Gap E`: `n + (faceSet D E).card ≥ 1 + (vertComps E).card + E.card`. -/
private lemma euler_ineq {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (hE : IsPlaneEdgeSet D.crossSystem E) :
    1 + (vertComps E).card + E.card ≤ n + (faceSet D E).card := by
  classical
  induction E using Finset.induction with
  | empty =>
    rw [vertComps_empty n, Finset.card_empty]
    have h1 : 1 ≤ (faceSet D ∅).card := by
      refine Finset.card_pos.mpr ⟨gapFace D ∅ ⟨(⟨0, hn⟩, 0), Nat.zero_le _⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    omega
  | @insert e E hnot ih =>
    have hE_sub : IsPlaneEdgeSet D.crossSystem E :=
      ⟨fun x hx => hE.1 x (Finset.mem_insert_of_mem hx),
       fun x hx y hy => hE.2 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)⟩
    have hih := ih hE_sub
    induction e using Sym2.ind with
    | _ a b =>
      have hab_ne : a ≠ b := fun h => hE.1 s(a, b) (Finset.mem_insert_self _ _) (Sym2.mk_isDiag_iff.mpr h)
      have hord : ∃ u v : Fin n, u < v ∧ s(a, b) = s(u, v) := by
        rcases lt_or_gt_of_ne hab_ne with h | h
        · exact ⟨a, b, h, rfl⟩
        · exact ⟨b, a, h, Sym2.eq_swap⟩
      rcases hord with ⟨u, v, huv, heq⟩
      rw [heq] at hnot hE ⊢
      rw [Finset.card_insert_of_notMem hnot]
      obtain ⟨hF_le, hF_inc⟩ := faceSet_insert_le hn D huv hnot hE
      by_cases hr : edgeReach E u v
      · rw [vertComps_insert_same hr]
        have := hF_inc hr; omega
      · have hc := vertComps_insert_diff (ne_of_lt huv) hr
        omega

/-! ## 4. Edge-Side Incidence, Eulerian 1-Sided Face Boundary, and Connected Upper Bound -/

/-- The face immediately below edge `e` (read in slab `0`, where every edge of `E` is active). -/
private noncomputable def faceBelow {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (e : Fin n × Fin n) : Finset (Gap E) :=
  if h : e ∈ ordEdges E then
    gapFace D E ⟨(⟨0, hn⟩, edgeRank D E ⟨0, hn⟩ e),
      le_of_lt (edgeRank_lt D (by rw [slabActive_zero hn E]; exact h))⟩
  else ∅

/-- The face immediately above edge `e` (read in slab `0`). -/
private noncomputable def faceAbove {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (e : Fin n × Fin n) : Finset (Gap E) :=
  if h : e ∈ ordEdges E then
    gapFace D E ⟨(⟨0, hn⟩, edgeRank D E ⟨0, hn⟩ e + 1),
      edgeRank_lt D (by rw [slabActive_zero hn E]; exact h)⟩
  else ∅

/-- Every active slab `k` of `e` agrees with `faceBelow e` below `e` and `faceAbove e` above `e`. -/
private lemma faceBelow_above_at_slab {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E)
    {e : Fin n × Fin n} {k : Fin n} (he : e ∈ slabActive E k) :
    gapFace D E ⟨(k, edgeRank D E k e), le_of_lt (edgeRank_lt D he)⟩ = faceBelow hn D E e ∧
    gapFace D E ⟨(k, edgeRank D E k e + 1), edgeRank_lt D he⟩ = faceAbove hn D E e := by
  have he_ord : e ∈ ordEdges E := (Finset.mem_filter.mp he).1
  have he_act : k.1 ≤ e.1.1 ∨ e.2.1 < k.1 := (Finset.mem_filter.mp he).2
  have hstep : ∀ (t : Fin n) (ht : e ∈ nonInc E t),
      gapFace D E ⟨(t, edgeRank D E t e), le_of_lt (edgeRank_lt D (Finset.mem_filter.mp ht).1)⟩ =
      gapFace D E ⟨(cycNext t, edgeRank D E (cycNext t) e),
        le_of_lt (edgeRank_lt D (Finset.mem_filter.mp (nonInc_eq_next E t ▸ ht)).1)⟩ ∧
      gapFace D E ⟨(t, edgeRank D E t e + 1), edgeRank_lt D (Finset.mem_filter.mp ht).1⟩ =
      gapFace D E ⟨(cycNext t, edgeRank D E (cycNext t) e + 1),
        edgeRank_lt D (Finset.mem_filter.mp (nonInc_eq_next E t ▸ ht)).1⟩ := by
    intro t ht
    rcases lt_or_gt_of_ne (nonInc_radAt_ne_r D ht) with hlt | hgt
    · have hb : e ∈ belowV D E t := by classical exact Finset.mem_filter.mpr ⟨ht, hlt⟩
      have hrk := rank_belowV_eq D hE t hb
      refine ⟨gapFace_eq_of_equiv (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inl ⟨le_of_lt hrk.1, hrk.2⟩⟩)),
              gapFace_eq_of_equiv (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inl ⟨hrk.1, by dsimp; omega⟩⟩))⟩
    · have ha : e ∈ aboveV D E t := by classical exact Finset.mem_filter.mpr ⟨ht, hgt⟩
      have hrk := rank_aboveV_eq D hE t ha
      refine ⟨gapFace_eq_of_equiv (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr ⟨hrk.1, by dsimp; omega⟩⟩)),
              gapFace_eq_of_equiv (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩))⟩
  -- Walk from k to 0: backward (if k ≤ e.1) or forward (if e.2 < k)!
  rcases he_act with hki | hjk
  · -- Induct on k.1: step t → t + 1 for t < k ≤ e.1 < e.2 (so t ∉ {e.1, e.2}!)
    suffices ∀ m : ℕ, (hm : m < n) → m ≤ e.1.1 →
        (he_m : e ∈ slabActive E ⟨m, hm⟩) →
        gapFace D E ⟨(⟨m, hm⟩, edgeRank D E ⟨m, hm⟩ e), le_of_lt (edgeRank_lt D he_m)⟩ = faceBelow hn D E e ∧
        gapFace D E ⟨(⟨m, hm⟩, edgeRank D E ⟨m, hm⟩ e + 1), edgeRank_lt D he_m⟩ = faceAbove hn D E e by
      exact this k.1 k.2 hki he
    intro m; induction m with
    | zero =>
      intro _ _ _
      simp [faceBelow, faceAbove, he_ord]
    | succ m ih =>
      intro hm hle he_m
      have hm0 : m < n := by omega
      have hle0 : m ≤ e.1.1 := by omega
      have he_0 : e ∈ slabActive E ⟨m, hm0⟩ := Finset.mem_filter.mpr ⟨he_ord, Or.inl hle0⟩
      have hij : e.1.1 < e.2.1 := (Finset.mem_filter.mp he_ord).2.1
      have hnon : e ∈ nonInc E ⟨m, hm0⟩ := Finset.mem_filter.mpr
        ⟨he_0, ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩⟩
      have hcn : cycNext ⟨m, hm0⟩ = ⟨m + 1, hm⟩ := by apply Fin.ext; simp only [cycNext, hm, ↓reduceDIte]
      have hst := hstep ⟨m, hm0⟩ hnon
      have hih := ih hm0 hle0 he_0
      have hst1 : gapFace D E ⟨(⟨m + 1, hm⟩, edgeRank D E ⟨m + 1, hm⟩ e), le_of_lt (edgeRank_lt D he_m)⟩ =
          gapFace D E ⟨(⟨m, hm0⟩, edgeRank D E ⟨m, hm0⟩ e), le_of_lt (edgeRank_lt D he_0)⟩ := by
        simpa [hcn] using hst.1.symm
      have hst2 : gapFace D E ⟨(⟨m + 1, hm⟩, edgeRank D E ⟨m + 1, hm⟩ e + 1), edgeRank_lt D he_m⟩ =
          gapFace D E ⟨(⟨m, hm0⟩, edgeRank D E ⟨m, hm0⟩ e + 1), edgeRank_lt D he_0⟩ := by
        simpa [hcn] using hst.2.symm
      exact ⟨hst1.trans hih.1, hst2.trans hih.2⟩
  · -- Induct on d = n - k.1: step k → cycNext k for e.1 < e.2 < k (so k ∉ {e.1, e.2}!)
    suffices ∀ d : ℕ, ∀ k' : Fin n, n - k'.1 = d → e.2.1 < k'.1 →
        (he' : e ∈ slabActive E k') →
        gapFace D E ⟨(k', edgeRank D E k' e), le_of_lt (edgeRank_lt D he')⟩ = faceBelow hn D E e ∧
        gapFace D E ⟨(k', edgeRank D E k' e + 1), edgeRank_lt D he'⟩ = faceAbove hn D E e by
      exact this (n - k.1) k rfl hjk he
    intro d; induction d with
    | zero => intro k' hd; have := k'.2; omega
    | succ d ih =>
      intro k' hd hlt he'
      have hij : e.1.1 < e.2.1 := (Finset.mem_filter.mp he_ord).2.1
      have hnon : e ∈ nonInc E k' := Finset.mem_filter.mpr
        ⟨he', ⟨fun h => by have := congrArg Fin.val h; omega,
               fun h => by have := congrArg Fin.val h; omega⟩⟩
      have hst := hstep k' hnon
      by_cases hlast : k'.1 + 1 = n
      · have hnot_lt : ¬ k'.1 + 1 < n := by omega
        have hcn : cycNext k' = ⟨0, hn⟩ := by apply Fin.ext; simp only [cycNext, hnot_lt, ↓reduceDIte]
        refine ⟨hst.1.trans ?_, hst.2.trans ?_⟩ <;> simp [faceBelow, faceAbove, he_ord, hcn]
      · have hlt_n : k'.1 + 1 < n := by have := k'.2; omega
        have hcn : (cycNext k').1 = k'.1 + 1 := by simp only [cycNext, hlt_n, ↓reduceDIte]
        have he_nx : e ∈ slabActive E (cycNext k') :=
          Finset.mem_filter.mpr ⟨he_ord, Or.inr (by omega)⟩
        have hih := ih (cycNext k') (by omega) (by omega) he_nx
        exact ⟨hst.1.trans hih.1, hst.2.trans hih.2⟩

/-- Number of half-edges (edge-sides) incident to face `f` (`= |B_1(f)| + 2 * |B_2(f)|`). -/
private noncomputable def sideDeg {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (f : Finset (Gap E)) : ℕ := by
  classical
  exact ((ordEdges E).filter (fun e => faceBelow hn D E e = f)).card +
        ((ordEdges E).filter (fun e => faceAbove hn D E e = f)).card

/-- 1-sided boundary edges of face `f`: edges of `E` with `f` on EXACTLY ONE side. -/
private noncomputable def faceBdry1 {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (f : Finset (Gap E)) : Finset (Sym2 (Fin n)) := by
  classical
  exact ((ordEdges E).filter (fun e =>
    (faceBelow hn D E e = f) ≠ (faceAbove hn D E e = f))).image (fun e => s(e.1, e.2))

/-- 2-sided boundary edges of face `f`: edges of `E` with `f` on BOTH sides. -/
private noncomputable def faceBdry2 {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (f : Finset (Gap E)) : Finset (Fin n × Fin n) := by
  classical
  exact (ordEdges E).filter (fun e => faceBelow hn D E e = f ∧ faceAbove hn D E e = f)

private lemma sideDeg_sum {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hS : IsSimpleEdgeSet E) :
    ∑ f ∈ faceSet D E, sideDeg hn D E f = 2 * E.card := by
  classical
  unfold sideDeg
  rw [Finset.sum_add_distrib]
  have h1 : ∑ f ∈ faceSet D E, ((ordEdges E).filter (fun e => faceBelow hn D E e = f)).card = (ordEdges E).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := faceBelow hn D E)]
    intro e he
    have he' : e ∈ ordEdges E := he
    simp only [Finset.mem_coe, faceBelow, he', ↓reduceDIte, faceSet]
    exact Finset.mem_image_of_mem (gapFace D E) (Finset.mem_univ _)
  have h2 : ∑ f ∈ faceSet D E, ((ordEdges E).filter (fun e => faceAbove hn D E e = f)).card = (ordEdges E).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := faceAbove hn D E)]
    intro e he
    have he' : e ∈ ordEdges E := he
    simp only [Finset.mem_coe, faceAbove, he', ↓reduceDIte, faceSet]
    exact Finset.mem_image_of_mem (gapFace D E) (Finset.mem_univ _)
  rw [h1, h2, ordEdges_card hS]; omega

private lemma sideDeg_eq_bdry {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (f : Finset (Gap E)) :
    sideDeg hn D E f = (faceBdry1 hn D E f).card + 2 * (faceBdry2 hn D E f).card := by
  classical
  have hinj : Set.InjOn (fun e : Fin n × Fin n => s(e.1, e.2))
      ((ordEdges E).filter (fun e => (faceBelow hn D E e = f) ≠ (faceAbove hn D E e = f)) : Set (Fin n × Fin n)) := by
    intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hcd).1).2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  have hc1 : (faceBdry1 hn D E f).card =
      ((ordEdges E).filter (fun e => (faceBelow hn D E e = f) ≠ (faceAbove hn D E e = f))).card :=
    Finset.card_image_of_injOn hinj
  rw [hc1]; unfold sideDeg faceBdry2
  let S_lo := (ordEdges E).filter (fun e => faceBelow hn D E e = f ∧ faceAbove hn D E e ≠ f)
  let S_hi := (ordEdges E).filter (fun e => faceBelow hn D E e ≠ f ∧ faceAbove hn D E e = f)
  let S_2 := (ordEdges E).filter (fun e => faceBelow hn D E e = f ∧ faceAbove hn D E e = f)
  have hlo : (ordEdges E).filter (fun e => faceBelow hn D E e = f) = S_lo ∪ S_2 := by
    ext e; simp only [S_lo, S_2, Finset.mem_union, Finset.mem_filter]; tauto
  have hhi : (ordEdges E).filter (fun e => faceAbove hn D E e = f) = S_hi ∪ S_2 := by
    ext e; simp only [S_hi, S_2, Finset.mem_union, Finset.mem_filter]; tauto
  have h1 : (ordEdges E).filter (fun e => (faceBelow hn D E e = f) ≠ (faceAbove hn D E e = f)) = S_lo ∪ S_hi := by
    ext e; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, ne_eq, eq_iff_iff]; tauto
  have hd1 : Disjoint S_lo S_2 := by rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hd2 : Disjoint S_hi S_2 := by rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hd3 : Disjoint S_lo S_hi := by rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hS2_eq : (ordEdges E).filter (fun e => faceBelow hn D E e = f ∧ faceAbove hn D E e = f) = S_2 := rfl
  rw [hlo, hhi, h1, hS2_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd3]; omega

/-- Counting transitions in a finite sequence of Booleans `a : ℕ → Bool` on `[lo, lo + len]`. -/
private lemma bool_flips_parity (a : ℕ → Bool) (lo len : ℕ) :
    ((Finset.range len).filter (fun r => a (lo + r) ≠ a (lo + r + 1))).card % 2 =
      if a lo = a (lo + len) then 0 else 1 := by
  classical
  induction len with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hadd : lo + (m + 1) = lo + m + 1 := by omega
    rw [hadd]
    by_cases hne : a (lo + m) ≠ a (lo + m + 1)
    · have hnm : m ∉ (Finset.range m).filter (fun r => a (lo + r) ≠ a (lo + r + 1)) := by simp
      simp only [eq_true hne, ↓reduceIte, Finset.card_insert_of_notMem hnm]
      split_ifs at ih ⊢ with h1 h2 h2
      · exact absurd (h2.symm.trans h1) hne
      · omega
      · omega
      · exfalso; revert h1 h2 hne; cases a lo <;> cases a (lo + m) <;> cases a (lo + m + 1) <;> decide
    · simp only [eq_false hne, ↓reduceIte]
      have heq : a (lo + m) = a (lo + m + 1) := not_ne_iff.mp hne
      rw [← heq]; exact ih

/-- The 1-sided boundary `faceBdry1 hn D E f` of EVERY face `f` is Eulerian! -/
private lemma faceBdry1_eulerian {n : ℕ} (hn : 0 < n) (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E)
    (f : Finset (Gap E)) (k : Fin n) :
    Even (edgeDegree (faceBdry1 hn D E f) k) := by
  classical
  have hsub : faceBdry1 hn D E f ⊆ E := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
  rw [← incL_incR_degree hsub k]
  let b := (belowV D E k).card
  let dL := (incL E k).card
  let dR := (incR E k).card
  have hpart := slabActive_card_partition D E k
  -- Boolean indicators on the left gaps [b .. b + dL] and right gaps [b .. b + dR]!
  let aL : ℕ → Bool := fun g =>
    if hg : g ≤ (slabActive E k).card then decide (gapFace D E ⟨(k, g), hg⟩ = f) else false
  let aR : ℕ → Bool := fun g =>
    if hg : g ≤ (slabActive E (cycNext k)).card then decide (gapFace D E ⟨(cycNext k, g), hg⟩ = f) else false
  -- Endpoints match by gluing across vertex k!
  have hbot : aL b = aR b := by
    have h1 : b ≤ (slabActive E k).card := by omega
    have h2 : b ≤ (slabActive E (cycNext k)).card := by omega
    simp only [aL, aR, h1, h2, ↓reduceDIte]
    have heq := gapFace_eq_of_equiv (Relation.ReflTransGen.single
      (Or.inl (show glueForward D E ⟨(k, b), h1⟩ ⟨(cycNext k, b), h2⟩ from ⟨rfl, Or.inl ⟨le_rfl, rfl⟩⟩)))
    rw [heq]
  have htop : aL (b + dL) = aR (b + dR) := by
    have h1 : b + dL ≤ (slabActive E k).card := by omega
    have h2 : b + dR ≤ (slabActive E (cycNext k)).card := by omega
    simp only [aL, aR, h1, h2, ↓reduceDIte]
    have heq := gapFace_eq_of_equiv (Relation.ReflTransGen.single
      (Or.inl (show glueForward D E ⟨(k, b + dL), h1⟩ ⟨(cycNext k, b + dR), h2⟩ from
        ⟨rfl, Or.inr ⟨le_rfl, by dsimp [b, dL, dR]; omega⟩⟩)))
    rw [heq]
  -- Bijection between (incL E k ∩ faceBdry1) and flips of aL on [b .. b + dL]!
  have hL_flips : ((incL E k).filter (fun e => s(e.1, e.2) ∈ faceBdry1 hn D E f)).card =
      ((Finset.range dL).filter (fun r => aL (b + r) ≠ aL (b + r + 1))).card := by
    refine Finset.card_bij (fun e _ => edgeRank D E k e - b) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hL, hmem⟩
      have he_act : e ∈ slabActive E k := by
        rw [slabActive_partition_left D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
      have hbd := rank_incL_bounds D hE k hL
      have h1 : b + (edgeRank D E k e - b) = edgeRank D E k e := by omega
      have hlt := edgeRank_lt D he_act
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [aL, h1, le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceDIte]
      have hba := faceBelow_above_at_slab hn D hE he_act
      rw [hba.1, hba.2]
      rcases Finset.mem_image.mp hmem with ⟨e', he', heq⟩
      have hne_sides : (faceBelow hn D E e = f) ≠ (faceAbove hn D E e = f) := by
        have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.1
        have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2.1
        rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have : e' = e := Prod.ext h1' h2'; rw [← this]; exact (Finset.mem_filter.mp he').2
        · exfalso; rw [← h1', ← h2'] at he1; exact lt_asymm he1 he2
      intro hd; exact hne_sides (propext (by simpa using congrArg (· = true) hd))
    · intro e₁ h1 e₂ h2 heq
      have hL1 := (Finset.mem_filter.mp h1).1; have hL2 := (Finset.mem_filter.mp h2).1
      have ha1 : e₁ ∈ slabActive E k := by rw [slabActive_partition_left D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hL1)
      have ha2 : e₂ ∈ slabActive E k := by rw [slabActive_partition_left D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hL2)
      have hb1 := rank_incL_bounds D hE k hL1; have hb2 := rank_incL_bounds D hE k hL2
      exact edgeRank_injOn D hE k ha1 ha2 (by omega)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_lt, hflip⟩
      rw [Finset.mem_range] at hr_lt
      obtain ⟨e, he_act, he_rk⟩ := edgeRank_surj D hE k (r := b + r) (by omega)
      have hL : e ∈ incL E k := by
        rw [slabActive_partition_left D E k] at he_act; simp only [Finset.mem_union] at he_act
        rcases he_act with (hb | hL) | ha
        · have := (rank_belowV_eq D hE k hb).1; omega
        · exact hL
        · have := (rank_aboveV_eq D hE k ha).1; omega
      have hlt := edgeRank_lt D he_act
      simp only [aL, ← he_rk, le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceDIte] at hflip
      have hba := faceBelow_above_at_slab hn D hE he_act
      rw [hba.1, hba.2] at hflip
      have hne_s : (faceBelow hn D E e = f) ≠ (faceAbove hn D E e = f) := by
        intro heq; apply hflip; simp [heq]
      refine ⟨e, Finset.mem_filter.mpr ⟨hL, Finset.mem_image.mpr
        ⟨e, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, hne_s⟩, rfl⟩⟩, by omega⟩
  -- Bijection between (incR E k ∩ faceBdry1) and flips of aR on [b .. b + dR]!
  have hR_flips : ((incR E k).filter (fun e => s(e.1, e.2) ∈ faceBdry1 hn D E f)).card =
      ((Finset.range dR).filter (fun r => aR (b + r) ≠ aR (b + r + 1))).card := by
    refine Finset.card_bij (fun e _ => edgeRank D E (cycNext k) e - b) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hR, hmem⟩
      have he_act : e ∈ slabActive E (cycNext k) := by
        rw [slabActive_partition_right D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
      have hbd := rank_incR_bounds D hE k hR
      have h1 : b + (edgeRank D E (cycNext k) e - b) = edgeRank D E (cycNext k) e := by omega
      have hlt := edgeRank_lt D he_act
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [aR, h1, le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceDIte]
      have hba := faceBelow_above_at_slab hn D hE he_act
      rw [hba.1, hba.2]
      rcases Finset.mem_image.mp hmem with ⟨e', he', heq⟩
      have hne_sides : (faceBelow hn D E e = f) ≠ (faceAbove hn D E e = f) := by
        have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2.1
        have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2.1
        rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have : e' = e := Prod.ext h1' h2'; rw [← this]; exact (Finset.mem_filter.mp he').2
        · exfalso; rw [← h1', ← h2'] at he1; exact lt_asymm he1 he2
      intro hd; exact hne_sides (propext (by simpa using congrArg (· = true) hd))
    · intro e₁ h1 e₂ h2 heq
      have hR1 := (Finset.mem_filter.mp h1).1; have hR2 := (Finset.mem_filter.mp h2).1
      have ha1 : e₁ ∈ slabActive E (cycNext k) := by rw [slabActive_partition_right D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hR1)
      have ha2 : e₂ ∈ slabActive E (cycNext k) := by rw [slabActive_partition_right D E k]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hR2)
      have hb1 := rank_incR_bounds D hE k hR1; have hb2 := rank_incR_bounds D hE k hR2
      exact edgeRank_injOn D hE (cycNext k) ha1 ha2 (by omega)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_lt, hflip⟩
      rw [Finset.mem_range] at hr_lt
      obtain ⟨e, he_act, he_rk⟩ := edgeRank_surj D hE (cycNext k) (r := b + r) (by omega)
      have hR : e ∈ incR E k := by
        rw [slabActive_partition_right D E k] at he_act; simp only [Finset.mem_union] at he_act
        rcases he_act with (hb | hR) | ha
        · have := (rank_belowV_eq D hE k hb).1; have := (rank_belowV_eq D hE k hb).2; omega
        · exact hR
        · have := (rank_aboveV_eq D hE k ha).2.1; omega
      have hlt := edgeRank_lt D he_act
      simp only [aR, ← he_rk, le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceDIte] at hflip
      have hba := faceBelow_above_at_slab hn D hE he_act
      rw [hba.1, hba.2] at hflip
      have hne_s : (faceBelow hn D E e = f) ≠ (faceAbove hn D E e = f) := by
        intro heq; apply hflip; simp [heq]
      refine ⟨e, Finset.mem_filter.mpr ⟨hR, Finset.mem_image.mpr
        ⟨e, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, hne_s⟩, rfl⟩⟩, by omega⟩
  rw [hL_flips, hR_flips]
  have hpL := bool_flips_parity aL b dL
  have hpR := bool_flips_parity aR b dR
  rw [hbot, htop] at hpL
  rw [Nat.even_iff]; omega

/-- No simple Eulerian graph can have 1 or 2 edges! -/
private lemma simple_eulerian_card_ne_one_two {n : ℕ} {Γ : Finset (Sym2 (Fin n))}
    (hS : IsSimpleEdgeSet Γ) (hEul : ∀ u : Fin n, Even (edgeDegree Γ u)) :
    Γ.card ≠ 1 ∧ Γ.card ≠ 2 := by
  classical
  have h1 : Γ.card ≠ 1 := by
    intro hc1
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hS s(a, b) (Finset.mem_singleton_self _) (Sym2.mk_isDiag_iff.mpr h)
      have hd : edgeDegree ({s(a, b)} : Finset (Sym2 (Fin n))) a = 1 := by
        unfold edgeDegree
        have hfilt : Finset.univ.filter (fun u : Fin n => u ≠ a ∧ s(a, u) ∈ ({s(a, b)} : Finset (Sym2 (Fin n)))) = {b} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨hua, h2 | ⟨_, h2⟩⟩
            · exact h2
            · exact absurd h2 hua
          · rintro rfl; exact ⟨hab.symm, Or.inl rfl⟩
        rw [hfilt, Finset.card_singleton]
      have hev := hEul a; rw [hd] at hev; exact absurd hev (by decide)
  have h2 : Γ.card ≠ 2 := by
    intro hc2
    obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hc2
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := fun h => hS s(a, b) (by simp) (Sym2.mk_isDiag_iff.mpr h)
        have hcd : c ≠ d := fun h => hS s(c, d) (by simp) (Sym2.mk_isDiag_iff.mpr h)
        -- Some endpoint of s(a, b) does NOT lie in s(c, d) (otherwise s(a, b) = s(c, d)!)
        have hex : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) := by
          by_contra h; push Not at h
          rcases lt_or_gt_of_ne hab with _ | _ <;>
            by_cases hac : a = c <;> by_cases had : a = d <;> by_cases hbc : b = c <;> by_cases hbd : b = d <;>
            first | exact hne (by subst_vars; rfl) | exact hne (by subst_vars; exact Sym2.eq_swap) |
              exact hab (by subst_vars; rfl) | exact hcd (by subst_vars; rfl) | tauto
        have hdeg1 : ∀ x y : Fin n, x ≠ y → x ≠ c → x ≠ d →
            s(x, y) = s(a, b) → edgeDegree ({s(a, b), s(c, d)} : Finset (Sym2 (Fin n))) x = 1 := by
          intro x y hxy hxc hxd hxy_eq
          unfold edgeDegree
          have hfilt : Finset.univ.filter (fun u : Fin n => u ≠ x ∧ s(x, u) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 (Fin n)))) = {y} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, ← hxy_eq, Sym2.eq_iff]
            constructor
            · rintro ⟨hux, (h2 | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)⟩
              · exact h2
              · exact absurd h2 hux
              · exact absurd h1 hxc
              · exact absurd h1 hxd
            · rintro rfl; exact ⟨hxy.symm, Or.inl (Or.inl rfl)⟩
          rw [hfilt, Finset.card_singleton]
        rcases hex with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have hev := hEul a; rw [hdeg1 a b hab h1' h2' rfl] at hev; exact absurd hev (by decide)
        · have hev := hEul b; rw [hdeg1 b a hab.symm h1' h2' Sym2.eq_swap] at hev; exact absurd hev (by decide)
  exact ⟨h1, h2⟩

/-- Every face of a connected plane edge set `E` on `n ≥ 3` vertices has `sideDeg ≥ 3`,
    and every face with `sideDeg = 3` equals either the `.origin` face `(0, 0)` or the `.infinity` face `(0, |E|)`. -/
private lemma connected_face_sideDeg_and_poles {n : ℕ} (hn : 3 ≤ n) (D : PolarGTDrawing n)
    {E : Finset (Sym2 (Fin n))} (hE : IsPlaneEdgeSet D.crossSystem E)
    (hconn : ∀ u v : Fin n, edgeReach E u v) :
    ∀ f ∈ faceSet D E,
      3 ≤ sideDeg (by omega : 0 < n) D E f ∧
      (sideDeg (by omega : 0 < n) D E f = 3 →
        f = gapFace D E ⟨(⟨0, by omega⟩, 0), Nat.zero_le _⟩ ∨
        f = gapFace D E ⟨(⟨0, by omega⟩, (slabActive E ⟨0, by omega⟩).card), le_rfl⟩) := by
  classical
  have hn0 : 0 < n := by omega
  have hE_ge2 : 2 ≤ E.card := by
    by_contra hlt; push Not at hlt
    have hcomp1 : (vertComps E).card = 1 := by
      have heq : vertComps E = {Finset.univ} := by
        ext C; simp only [vertComps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨u, rfl⟩; ext v; simp [mem_vertComp_iff, hconn u v]
        · rintro rfl; refine ⟨⟨0, hn0⟩, ?_⟩; ext v; simp [mem_vertComp_iff, hconn ⟨0, hn0⟩ v]
      rw [heq, Finset.card_singleton]
    have hlb : n ≤ (vertComps E).card + E.card := by
      clear hcomp1 hconn hlt
      induction E using Finset.induction with
      | empty => rw [vertComps_empty, Finset.card_empty]; omega
      | @insert e E' hnot ih =>
        have hE'_s : IsPlaneEdgeSet D.crossSystem E' :=
          ⟨fun x hx => hE.1 x (Finset.mem_insert_of_mem hx),
           fun x hx y hy => hE.2 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)⟩
        have hih := ih hE'_s
        rw [Finset.card_insert_of_notMem hnot]
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h => hE.1 s(a, b) (Finset.mem_insert_self _ _) (Sym2.mk_isDiag_iff.mpr h)
          by_cases hr : edgeReach E' a b
          · rw [vertComps_insert_same hr]; omega
          · have := vertComps_insert_diff hab hr; omega
    omega
  let k0 : Fin n := ⟨0, hn0⟩
  let fO := gapFace D E ⟨(k0, 0), Nat.zero_le _⟩
  let fZ := gapFace D E ⟨(k0, (slabActive E k0).card), le_rfl⟩
  intro f hf
  have hB1_simple : IsSimpleEdgeSet (faceBdry1 hn0 D E f) := fun e he =>
    hE.1 e (let ⟨x, hx, hxeq⟩ := Finset.mem_image.mp he; hxeq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2)
  have hB1_ne12 := simple_eulerian_card_ne_one_two hB1_simple (faceBdry1_eulerian hn0 D hE f)
  have hsd := sideDeg_eq_bdry hn0 D E f
  -- Every face f ∈ faceSet D E has sideDeg ≥ 1!
  have hsd_pos : 1 ≤ sideDeg hn0 D E f := by
    rcases Finset.mem_image.mp hf with ⟨⟨⟨k, g⟩, hg⟩, _, rfl⟩
    -- Walk forward from k if slabActive E k = ∅ until reaching a non-empty slab (at worst slab 0!)
    have hex_nonempty : ∃ (k' : Fin n) (g' : ℕ) (hg' : g' ≤ (slabActive E k').card),
        0 < (slabActive E k').card ∧ gapEquiv D E ⟨(k, g), hg⟩ ⟨(k', g'), hg'⟩ := by
      suffices ∀ d : ℕ, ∀ (k₁ : Fin n) (g₁ : ℕ) (hg₁ : g₁ ≤ (slabActive E k₁).card),
          (if k₁.1 = 0 then 0 else n - k₁.1) = d →
          ∃ (k' : Fin n) (g' : ℕ) (hg' : g' ≤ (slabActive E k').card),
            0 < (slabActive E k').card ∧ gapEquiv D E ⟨(k₁, g₁), hg₁⟩ ⟨(k', g'), hg'⟩ by
        exact this _ k g hg rfl
      intro d; induction d with
      | zero =>
        intro k₁ g₁ hg₁ hd
        have hk0 : k₁.1 = 0 := by split_ifs at hd with h; exact h; have := k₁.2; omega
        have hk_eq : k₁ = k0 := Fin.ext hk0
        have hpos : 0 < (slabActive E k₁).card := by
          rw [hk_eq, slabActive_zero hn0 E, ordEdges_card hE.1]; omega
        exact ⟨k₁, g₁, hg₁, hpos, Relation.ReflTransGen.refl⟩
      | succ d ih =>
        intro k₁ g₁ hg₁ hd
        by_cases hpos : 0 < (slabActive E k₁).card
        · exact ⟨k₁, g₁, hg₁, hpos, Relation.ReflTransGen.refl⟩
        · have h0 : (slabActive E k₁).card = 0 := by omega
          have hg0 : g₁ = 0 := by omega
          subst hg0
          have hstep : glueForward D E ⟨(k₁, 0), hg₁⟩ ⟨(cycNext k₁, 0), Nat.zero_le _⟩ :=
            ⟨rfl, Or.inl ⟨Nat.zero_le _, rfl⟩⟩
          have hk1_ne0 : k₁.1 ≠ 0 := fun h0 => by simp only [h0, ↓reduceIte] at hd; omega
          have hd' : (if (cycNext k₁).1 = 0 then 0 else n - (cycNext k₁).1) = d := by
            simp only [hk1_ne0, ↓reduceIte] at hd
            by_cases hlast : k₁.1 + 1 = n
            · have hnot_lt : ¬ k₁.1 + 1 < n := by omega
              have hcn : (cycNext k₁).1 = 0 := by simp only [cycNext, hnot_lt, ↓reduceDIte]
              simp only [hcn, ↓reduceIte]; omega
            · have hlt : k₁.1 + 1 < n := by have := k₁.2; omega
              have hcn : (cycNext k₁).1 = k₁.1 + 1 := by simp only [cycNext, hlt, ↓reduceDIte]
              have hne0 : ¬ k₁.1 + 1 = 0 := by omega
              simp only [hcn, hne0, ↓reduceIte]; omega
          obtain ⟨k', g', hg', hp', heq'⟩ := ih (cycNext k₁) 0 (Nat.zero_le _) hd'
          exact ⟨k', g', hg', hp', Relation.ReflTransGen.head (Or.inl hstep) heq'⟩
    obtain ⟨k', g', hg', hpos, heq⟩ := hex_nonempty
    have hface_eq := gapFace_eq_of_equiv heq
    rw [hface_eq]
    by_cases hg_lt : g' < (slabActive E k').card
    · obtain ⟨e, he_act, he_rk⟩ := edgeRank_surj D hE k' hg_lt
      have hba := faceBelow_above_at_slab hn0 D hE he_act
      have hmem : e ∈ (ordEdges E).filter (fun x => faceBelow hn0 D E x = gapFace D E ⟨(k', g'), hg'⟩) := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he_act).1, ?_⟩
        rw [← hba.1]; congr 1; apply Subtype.ext; exact Prod.ext rfl he_rk
      unfold sideDeg; have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
    · have hg_pos : 0 < g' := by omega
      obtain ⟨e, he_act, he_rk⟩ := edgeRank_surj D hE k' (r := g' - 1) (by omega)
      have hba := faceBelow_above_at_slab hn0 D hE he_act
      have hmem : e ∈ (ordEdges E).filter (fun x => faceAbove hn0 D E x = gapFace D E ⟨(k', g'), hg'⟩) := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he_act).1, ?_⟩
        rw [← hba.2]; congr 1; apply Subtype.ext; exact Prod.ext rfl (by change edgeRank D E k' e + 1 = g'; omega)
      unfold sideDeg; have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
  -- Boolean sequence along slab 0: a0(g) := decide (gapFace (0, g) = f)!
  let m0 := (slabActive E k0).card
  have hm0_eq : m0 = E.card := by dsimp only [m0]; rw [slabActive_zero hn0 E, ordEdges_card hE.1]
  let a0 : ℕ → Bool := fun g =>
    if hg : g ≤ m0 then decide (gapFace D E ⟨(k0, g), hg⟩ = f) else false
  have hflips0 : (faceBdry1 hn0 D E f).card =
      ((Finset.range m0).filter (fun r => a0 r ≠ a0 (r + 1))).card := by
    have hinj : Set.InjOn (fun e : Fin n × Fin n => s(e.1, e.2))
        ((ordEdges E).filter (fun e => (faceBelow hn0 D E e = f) ≠ (faceAbove hn0 D E e = f)) : Set (Fin n × Fin n)) := by
      intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hcd).1).2.1
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    unfold faceBdry1; rw [Finset.card_image_of_injOn hinj]
    refine Finset.card_bij (fun e _ => edgeRank D E k0 e) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he_ord, hne_s⟩
      have he_act : e ∈ slabActive E k0 := by rw [slabActive_zero hn0 E]; exact he_ord
      have hlt : edgeRank D E k0 e < m0 := edgeRank_lt D he_act
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
      simp only [a0, le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceDIte]
      have hba := faceBelow_above_at_slab hn0 D hE he_act
      rw [hba.1, hba.2]
      intro hd; exact hne_s (propext (by simpa using congrArg (· = true) hd))
    · intro e₁ h1 e₂ h2 heq
      have ha1 : e₁ ∈ slabActive E k0 := by rw [slabActive_zero hn0 E]; exact (Finset.mem_filter.mp h1).1
      have ha2 : e₂ ∈ slabActive E k0 := by rw [slabActive_zero hn0 E]; exact (Finset.mem_filter.mp h2).1
      exact edgeRank_injOn D hE k0 ha1 ha2 heq
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_lt, hflip⟩
      rw [Finset.mem_range] at hr_lt
      obtain ⟨e, he_act, he_rk⟩ := edgeRank_surj D hE k0 hr_lt
      have he_ord : e ∈ ordEdges E := (Finset.mem_filter.mp he_act).1
      have hlt : edgeRank D E k0 e < m0 := edgeRank_lt D he_act
      simp only [a0, ← he_rk, le_of_lt hlt, Nat.succ_le_of_lt hlt, ↓reduceDIte] at hflip
      have hba := faceBelow_above_at_slab hn0 D hE he_act
      rw [hba.1, hba.2] at hflip
      exact ⟨e, Finset.mem_filter.mpr ⟨he_ord, fun heq => hflip (by simp [heq])⟩, he_rk⟩
  -- Part 1: 3 ≤ sideDeg f!
  have hge3 : 3 ≤ sideDeg hn0 D E f := by
    by_cases h0 : (faceBdry1 hn0 D E f).card = 0
    · -- No flips on slab 0 => a0 is CONSTANT on [0 .. m0]!
      have hno_flip : ∀ r < m0, a0 r = a0 (r + 1) := by
        intro r hr; by_contra hne
        have hmem : r ∈ (Finset.range m0).filter (fun r => a0 r ≠ a0 (r + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hne⟩
        have hpos : 0 < ((Finset.range m0).filter (fun r => a0 r ≠ a0 (r + 1))).card :=
          Finset.card_pos.mpr ⟨r, hmem⟩
        omega
      have ha0_const : ∀ g ≤ m0, a0 g = a0 0 := by
        intro g; induction g with
        | zero => intro _; rfl
        | succ g ih => intro hg; rw [← hno_flip g (by omega), ih (by omega)]
      -- Since sideDeg ≥ 1 and |B_1| = 0, |B_2| ≥ 1, so some e₀ ∈ B_2 has faceBelow = f => a0(rank e₀) = true!
      have hB2_pos : 0 < (faceBdry2 hn0 D E f).card := by omega
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hB2_pos
      have he₀_ord : e₀ ∈ ordEdges E := (Finset.mem_filter.mp he₀).1
      have he₀_act : e₀ ∈ slabActive E k0 := by rw [slabActive_zero hn0 E]; exact he₀_ord
      have hr0_lt : edgeRank D E k0 e₀ < m0 := edgeRank_lt D he₀_act
      have ha0_e0 : a0 (edgeRank D E k0 e₀) = true := by
        simp only [a0, le_of_lt hr0_lt, ↓reduceDIte]
        have hba := faceBelow_above_at_slab hn0 D hE he₀_act
        rw [hba.1, (Finset.mem_filter.mp he₀).2.1]; exact decide_eq_true rfl
      have ha0_true : ∀ (g : ℕ) (hg : g ≤ m0), gapFace D E ⟨(k0, g), by dsimp only [m0] at hg; exact hg⟩ = f := by
        intro g hg
        have h1 : a0 g = true := (ha0_const g hg).trans ((ha0_const _ (le_of_lt hr0_lt)).symm.trans ha0_e0)
        simp only [a0, hg, ↓reduceDIte, decide_eq_true_eq] at h1; exact h1
      -- Hence EVERY edge of ordEdges E lies in faceBdry2 => |B_2| = |E| ≥ 2 => sideDeg ≥ 4!
      have hB2_all : faceBdry2 hn0 D E f = ordEdges E := by
        ext e; simp only [faceBdry2, Finset.mem_filter, and_iff_left_iff_imp]
        intro he_ord
        have he_act : e ∈ slabActive E k0 := by rw [slabActive_zero hn0 E]; exact he_ord
        have hlt := edgeRank_lt D he_act
        have hba := faceBelow_above_at_slab hn0 D hE he_act
        exact ⟨hba.1.symm.trans (ha0_true _ (le_of_lt hlt)), hba.2.symm.trans (ha0_true _ hlt)⟩
      rw [hsd, h0, hB2_all, ordEdges_card hE.1]; omega
    · -- |B_1| ≥ 3 since |B_1| ≠ 0, 1, 2!
      omega
  refine ⟨hge3, fun hsd3 => ?_⟩
  -- Part 2: sideDeg f = 3 => |B_1(f)| is ODD => a0 0 ≠ a0 m0 => f = fO ∨ f = fZ!
  have hodd : (faceBdry1 hn0 D E f).card % 2 = 1 := by omega
  have hp := bool_flips_parity a0 0 m0
  simp only [zero_add] at hp
  rw [← hflips0, hodd] at hp
  have hne0m : a0 0 ≠ a0 m0 := by
    intro heq; simp only [heq, ↓reduceIte] at hp; omega
  have h0_eq : a0 0 = decide (fO = f) := by simp [a0, fO]
  have hm_eq : a0 m0 = decide (fZ = f) := by simp [a0, fZ, m0]
  rw [h0_eq, hm_eq] at hne0m
  by_cases h1 : fO = f
  · exact Or.inl h1.symm
  · by_cases h2 : fZ = f
    · exact Or.inr h2.symm
    · simp [h1, h2] at hne0m

/-- Connected upper bound: any connected plane edge set `E` on `n ≥ 3` vertices satisfies `E.card + 3 ≤ 2 * n`. -/
private lemma connected_plane_edges_le {n : ℕ} (hn : 3 ≤ n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (hE : IsPlaneEdgeSet D.crossSystem E)
    (hconn : ∀ u v : Fin n, edgeReach E u v) :
    E.card + 3 ≤ 2 * n := by
  classical
  have hn0 : 0 < n := by omega
  let k0 : Fin n := ⟨0, hn0⟩
  let fO := gapFace D E ⟨(k0, 0), Nat.zero_le _⟩
  let fZ := gapFace D E ⟨(k0, (slabActive E k0).card), le_rfl⟩
  have hcomp1 : (vertComps E).card = 1 := by
    have heq : vertComps E = {Finset.univ} := by
      ext C; simp only [vertComps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl⟩; ext v; simp [mem_vertComp_iff, hconn u v]
      · rintro rfl; refine ⟨k0, ?_⟩; ext v; simp [mem_vertComp_iff, hconn k0 v]
    rw [heq, Finset.card_singleton]
  have heuler := euler_ineq hn0 D E hE
  rw [hcomp1] at heuler
  have hfaces := connected_face_sideDeg_and_poles hn D hE hconn
  let triFaces := (faceSet D E).filter (fun f => sideDeg hn0 D E f = 3)
  let bigFaces := (faceSet D E).filter (fun f => sideDeg hn0 D E f ≠ 3)
  have htri_sub : triFaces ⊆ {fO, fZ} := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfm, hsd3⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (hfaces f hfm).2 hsd3
  have htri_le2 : triFaces.card ≤ 2 :=
    (Finset.card_le_card htri_sub).trans (Finset.card_le_two)
  have hdisj : Disjoint triFaces bigFaces := by
    rw [Finset.disjoint_left]; intro f h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : triFaces ∪ bigFaces = faceSet D E := by
    ext f; simp only [triFaces, bigFaces, Finset.mem_union, Finset.mem_filter]
    by_cases h : sideDeg hn0 D E f = 3 <;> simp [h]
  have hsum_eq : ∑ f ∈ faceSet D E, sideDeg hn0 D E f =
      ∑ f ∈ triFaces, sideDeg hn0 D E f + ∑ f ∈ bigFaces, sideDeg hn0 D E f := by
    rw [← hunion, Finset.sum_union hdisj]
  have hsum_tri : ∑ f ∈ triFaces, sideDeg hn0 D E f = 3 * triFaces.card := by
    have : ∑ f ∈ triFaces, sideDeg hn0 D E f = ∑ _ ∈ triFaces, 3 :=
      Finset.sum_congr rfl (fun f hf => (Finset.mem_filter.mp hf).2)
    rw [this, Finset.sum_const, smul_eq_mul]; ring
  have hsum_big : 4 * bigFaces.card ≤ ∑ f ∈ bigFaces, sideDeg hn0 D E f := by
    have : 4 * bigFaces.card = ∑ _ ∈ bigFaces, 4 := by rw [Finset.sum_const, smul_eq_mul]; ring
    rw [this]
    refine Finset.sum_le_sum (fun f hf => ?_)
    rcases Finset.mem_filter.mp hf with ⟨hfm, hne3⟩
    have hge3 := (hfaces f hfm).1
    omega
  have hcard_union : triFaces.card + bigFaces.card = (faceSet D E).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_tot := sideDeg_sum hn0 D hE.1
  omega

/-! ## 5. Component Reduction and Core 2 (`generalized_twisted_max_plane_edges`) -/

/-- General upper bound for any (possibly disconnected) plane edge set `E` (`n ≥ 3`). -/
lemma PolarGTDrawing.plane_edges_le {n : ℕ} (hn : 3 ≤ n) (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (hE : IsPlaneEdgeSet D.crossSystem E) :
    E.card + 3 ≤ 2 * n := by
  classical
  let edgeIn (C : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    E.filter (fun e => ∀ u ∈ e, u ∈ C)
  -- Every component C ∈ vertComps E satisfies (edgeIn C).card + 2 ≤ 2 * C.card (and + 3 if C.card ≥ 3)!
  have hcomp_bound : ∀ C ∈ vertComps E,
      (edgeIn C).card + 2 ≤ 2 * C.card ∧ (3 ≤ C.card → (edgeIn C).card + 3 ≤ 2 * C.card) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u₀, _, rfl⟩
    let S := vertComp E u₀
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr
      ⟨u₀, (mem_vertComp_iff E u₀ u₀).mpr Relation.ReflTransGen.refl⟩
    by_cases h3 : 3 ≤ S.card
    · -- Pull back edgeIn S along emb : Fin S.card ↪o Fin n to D.restrict S!
      let emb : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
      have hsurj : ∀ w ∈ S, ∃ i : Fin S.card, emb i = w := by
        intro w hw
        have him : Finset.univ.image emb = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro q hq; rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl i
          · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
        rw [← him] at hw; rcases Finset.mem_image.mp hw with ⟨i, _, hi⟩; exact ⟨i, hi⟩
      let allPairs : Finset (Sym2 (Fin S.card)) :=
        (Finset.univ.product Finset.univ).image (fun p : Fin S.card × Fin S.card => s(p.1, p.2))
      have hmem_all : ∀ e : Sym2 (Fin S.card), e ∈ allPairs := fun e => by
        induction e using Sym2.ind with
        | _ a b =>
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
      let E' : Finset (Sym2 (Fin S.card)) :=
        allPairs.filter (fun e => e.map emb ∈ edgeIn S)
      have hE'_card : E'.card = (edgeIn S).card := by
        refine Finset.card_bij (fun e _ => e.map emb) ?_ ?_ ?_
        · intro e he; exact (Finset.mem_filter.mp he).2
        · intro e₁ _ e₂ _ heq
          induction e₁ using Sym2.ind with
          | _ a b =>
            induction e₂ using Sym2.ind with
            | _ c d =>
              change s(emb a, emb b) = s(emb c, emb d) at heq
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨emb.injective h1, emb.injective h2⟩
              · exact Or.inr ⟨emb.injective h1, emb.injective h2⟩
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            have ha : a ∈ S := (Finset.mem_filter.mp he).2 a (by simp)
            have hb : b ∈ S := (Finset.mem_filter.mp he).2 b (by simp)
            obtain ⟨i, rfl⟩ := hsurj a ha
            obtain ⟨j, rfl⟩ := hsurj b hb
            exact ⟨s(i, j), Finset.mem_filter.mpr ⟨hmem_all _, he⟩, rfl⟩
      have hE'_plane : IsPlaneEdgeSet (D.restrict S).crossSystem E' := by
        refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hcr => ?_⟩
        · induction e using Sym2.ind with
          | _ i j =>
            intro hd; have heq := Sym2.mk_isDiag_iff.mp hd
            exact hE.1 s(emb i, emb j) (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).1
              (Sym2.mk_isDiag_iff.mpr (congrArg emb heq))
        · exact hE.2 _ (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).2).1
            _ (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).2).1
            ((D.restrict_crosses_iff S e₁ e₂).mp hcr)
      have hE'_conn : ∀ i j : Fin S.card, edgeReach E' i j := by
        intro i j
        have hi : emb i ∈ S := Finset.orderEmbOfFin_mem S rfl i
        have hj : emb j ∈ S := Finset.orderEmbOfFin_mem S rfl j
        have hr : edgeReach E (emb i) (emb j) :=
          Relation.ReflTransGen.trans (edgeReach_symm ((mem_vertComp_iff E u₀ _).mp hi))
            ((mem_vertComp_iff E u₀ _).mp hj)
        suffices ∀ x y : Fin n, edgeReach E x y → x ∈ S → y ∈ S →
            ∀ ix iy : Fin S.card, emb ix = x → emb iy = y → edgeReach E' ix iy by
          exact this (emb i) (emb j) hr hi hj i j rfl rfl
        intro x y hxy; induction hxy with
        | refl => intro _ _ ix iy h1 h2; rw [emb.injective (h1.trans h2.symm)]; exact Relation.ReflTransGen.refl
        | @tail a b hxa hab ih =>
          intro hxS hbS ix iy h1 h2
          have haS : a ∈ S := (mem_vertComp_iff E u₀ a).mpr
            (Relation.ReflTransGen.trans ((mem_vertComp_iff E u₀ x).mp hxS) hxa)
          obtain ⟨ia, hia⟩ := hsurj a haS
          have hstep : edgeAdj E' ia iy := by
            refine ⟨fun h => hab.1 (hia.symm.trans (congrArg emb h |>.trans h2)), ?_⟩
            refine Finset.mem_filter.mpr ⟨hmem_all _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
            · change s(emb ia, emb iy) ∈ E; rw [hia, h2]; exact hab.2
            · intro w hw; change w ∈ s(emb ia, emb iy) at hw
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · exact hia.symm ▸ haS
              · exact h2.symm ▸ hbS
          exact Relation.ReflTransGen.tail (ih hxS haS ix ia h1 hia) hstep
      have hbd := connected_plane_edges_le h3 (D.restrict S) E' hE'_plane hE'_conn
      rw [hE'_card] at hbd
      dsimp only [S] at hbd ⊢
      exact ⟨by omega, fun _ => hbd⟩
    · refine ⟨?_, fun h => absurd h h3⟩
      have hcard_le : S.card = 1 ∨ S.card = 2 := by omega
      rcases hcard_le with h1 | h2
      · have hemp : edgeIn S = ∅ := by
          ext e; simp only [edgeIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro he hall
          induction e using Sym2.ind with
          | _ a b =>
            have ha := hall a (by simp); have hb := hall b (by simp)
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
            rw [hx, Finset.mem_singleton] at ha hb
            exact hE.1 s(a, b) he (Sym2.mk_isDiag_iff.mpr (ha.trans hb.symm))
        rw [hemp, Finset.card_empty, h1]
      · obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp h2
        have hsub : edgeIn S ⊆ {s(x, y)} := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heE, hall⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := fun h => hE.1 s(a, b) heE (Sym2.mk_isDiag_iff.mpr h)
            have ha := hall a (by simp); have hb := hall b (by simp)
            rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rw [Finset.mem_singleton]
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hab
        have hle1 : (edgeIn S).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        dsimp only [S] at hle1 h2 ⊢; omega
  -- E is the disjoint union of edgeIn C over C ∈ vertComps E!
  have hE_disj : Set.PairwiseDisjoint (vertComps E : Set (Finset (Fin n))) edgeIn := by
    intro A hA B hB hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e heA heB
    induction e using Sym2.ind with
    | _ a b =>
      have haA := (Finset.mem_filter.mp heA).2 a (by simp)
      have haB := (Finset.mem_filter.mp heB).2 a (by simp)
      exact Finset.disjoint_left.mp (vertComps_disjoint E hA hB hne) haA haB
  have hE_union : (vertComps E).biUnion edgeIn = E := by
    ext e; simp only [Finset.mem_biUnion, edgeIn, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, he, _⟩; exact he
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hE.1 s(a, b) he (Sym2.mk_isDiag_iff.mpr h)
        refine ⟨vertComp E a, Finset.mem_image_of_mem _ (Finset.mem_univ a), he, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with hu' | hu'
        · rw [hu']; exact (mem_vertComp_iff E a a).mpr Relation.ReflTransGen.refl
        · rw [hu']; exact (mem_vertComp_iff E a b).mpr (Relation.ReflTransGen.single ⟨hab, he⟩)
  have hE_sum : E.card = ∑ C ∈ vertComps E, (edgeIn C).card := by
    conv_lhs => rw [← hE_union]
    exact Finset.card_biUnion hE_disj
  have hC_pos : 1 ≤ (vertComps E).card := Finset.card_pos.mpr
    ⟨vertComp E ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  by_cases hc1 : (vertComps E).card = 1
  · obtain ⟨C, hC_eq⟩ := Finset.card_eq_one.mp hc1
    have hC_mem : C ∈ vertComps E := by rw [hC_eq]; exact Finset.mem_singleton_self _
    have hC_card : C.card = n := by
      have hs := vertComps_sum_card E; rw [hC_eq, Finset.sum_singleton] at hs; exact hs
    have hE_eq : E.card = (edgeIn C).card := by rw [hE_sum, hC_eq, Finset.sum_singleton]
    have hbd := (hcomp_bound C hC_mem).2 (by omega)
    omega
  · have hge2 : 2 ≤ (vertComps E).card := by omega
    have hsum_le : ∑ C ∈ vertComps E, ((edgeIn C).card + 2) ≤ ∑ C ∈ vertComps E, (2 * C.card) :=
      Finset.sum_le_sum (fun C hC => (hcomp_bound C hC).1)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      vertComps_sum_card E, ← hE_sum] at hsum_le
    omega

/-- Core 2: Optimality upper bound (`m ≤ 2n - 3`) and attainment for generalized twisted drawings
    of `K_n` (`n ≥ 3`). -/
theorem generalized_twisted_max_plane_edges (n : ℕ) (hn : 3 ≤ n)
    (D : PolarGTDrawing n) :
    (∀ E : Finset (Sym2 (Fin n)), IsPlaneEdgeSet D.crossSystem E → E.card + 3 ≤ 2 * n) ∧
    (∃ (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n),
      IsPlaneEdgeSet D.crossSystem E ∧ IsPolygonTriangulation E cyc) := by
  refine ⟨fun E hE => D.plane_edges_le hn E hE, ?_⟩
  obtain ⟨⟨v, hv⟩, hall⟩ := generalized_twisted_pole_triangulation n hn D .origin
  obtain ⟨hpos, _, hex⟩ := hall v hv
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.lt_of_succ_le hpos)
  have hunc : IsUncrossed D.crossSystem v w := by
    simp only [uncrossedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw
  obtain ⟨E, cyc, _, hplane, htri, _, _, _, _⟩ := hex w hunc
  exact ⟨E, cyc, hplane, htri⟩

end GeneralizedTwistedDrawings
