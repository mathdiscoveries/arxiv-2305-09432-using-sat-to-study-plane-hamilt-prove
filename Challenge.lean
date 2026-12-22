/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.ContinuousOn

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

namespace GeneralizedTwistedDrawings

/-!
# Plane Hamiltonian Subdrawings in Generalized Twisted Drawings

Pure-kernel Lean 4 specification of the `2n - 3` edge plane Hamiltonian polygon-triangulation
theorem, optimality upper bound, five-vertex corollary, and supporting structural theorems for
generalized twisted drawings of `K_n` (`arXiv:2305.09432v1`, Conjecture 1; `arXiv:2203.06143v1`,
Conjecture 19, published as Open Problem 2).
-/

/-- Cyclic successor on `Fin n` without modular arithmetic. -/
def cycNext {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2⟩

/-- Abstract crossing relation of a simple drawing of `K_n`: symmetric, between disjoint
    non-degenerate edges. -/
structure CrossSystem (n : ℕ) where
  crosses : Sym2 (Fin n) → Sym2 (Fin n) → Prop
  symm : ∀ {e₁ e₂}, crosses e₁ e₂ → crosses e₂ e₁
  disjoint : ∀ {e₁ e₂}, crosses e₁ e₂ → ∀ v, ¬ (v ∈ e₁ ∧ v ∈ e₂)
  nondeg : ∀ {e₁ e₂}, crosses e₁ e₂ → ¬ e₁.IsDiag ∧ ¬ e₂.IsDiag

/-- On four ordered vertices `a, b, c, d`, the unique crossing pair is `ad × bc`. -/
def IsTwisted4On {n : ℕ} (C : CrossSystem n) (a b c d : Fin n) : Prop :=
  C.crosses s(a, d) s(b, c) ∧ ¬ C.crosses s(a, b) s(c, d) ∧ ¬ C.crosses s(a, c) s(b, d)

/-- Five-vertex locally twisted condition: every 5-element vertex subset admits an ordering whose
    unique crossing on every 4-element subset `a < b < c < d` is `ad × bc`. -/
def LocallyTwisted5 {n : ℕ} (C : CrossSystem n) : Prop :=
  ∀ S : Finset (Fin n), S.card = 5 →
    ∃ f : Fin 5 ↪ Fin n, (∀ i : Fin 5, f i ∈ S) ∧
      ∀ a b c d : Fin 5, a < b → b < c → c < d → IsTwisted4On C (f a) (f b) (f c) (f d)

/-- Every edge in `E` connects two distinct vertices (no self-loops). -/
def IsSimpleEdgeSet {n : ℕ} (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ E, ¬ e.IsDiag

/-- An edge set `E` is plane with respect to `C` if it has no self-loops and no two edges cross. -/
def IsPlaneEdgeSet {n : ℕ} (C : CrossSystem n) (E : Finset (Sym2 (Fin n))) : Prop :=
  IsSimpleEdgeSet E ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ C.crosses e₁ e₂

/-- `cyc` traces a Hamiltonian cycle of length `n ≥ 3` inside `E`. -/
def IsHamiltonianCycle {n : ℕ} (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n) : Prop :=
  3 ≤ n ∧ ∀ i : Fin n, s(cyc i, cyc (cycNext i)) ∈ E

/-- `E` is the abstract graph of a triangulation of a convex `n`-gon with boundary cycle `cyc`:
    simple, containing all `n` sides of `cyc`, having `2n - 3` edges (`E.card + 3 = 2 * n`), and
    having no two alternating (crossing) diagonals in the cyclic order `cyc`. -/
def IsPolygonTriangulation {n : ℕ} (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n) : Prop :=
  IsSimpleEdgeSet E ∧ IsHamiltonianCycle E cyc ∧ E.card + 3 = 2 * n ∧
    ∀ i j k l : Fin n, i < j → j < k → k < l →
      ¬ (s(cyc i, cyc k) ∈ E ∧ s(cyc j, cyc l) ∈ E)

/-- Vertex degree of `v` in edge set `E`. -/
def edgeDegree {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ s(v, u) ∈ E)).card

/-- Edge `{v, w}` is uncrossed in `C`: `v ≠ w` and no edge of `K_n` crosses `s(v, w)`. -/
def IsUncrossed {n : ℕ} (C : CrossSystem n) (v w : Fin n) : Prop :=
  v ≠ w ∧ ∀ e : Sym2 (Fin n), ¬ C.crosses s(v, w) e

/-- Set of neighbors `w` of `v` such that edge `{v, w}` is uncrossed in `C`. -/
noncomputable def uncrossedNeighbors {n : ℕ} (C : CrossSystem n) (v : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun w => IsUncrossed C v w) (Classical.decPred _) Finset.univ

/-- The two poles of a generalized twisted drawing on the sphere: the origin `O` and infinity `Z`. -/
inductive Pole : Type
  | origin
  | infinity
  deriving DecidableEq

/-- Polar ray-monotone plane representation of a generalized twisted drawing of `K_n`:
    vertices lie at strictly increasing angles `0 < θ 0 < ⋯ < θ (n-1) < 2π` and positive radii
    `r i > 0`; each edge `{i, j}` (`i < j`) is a continuous positive radial function on the lifted
    angular arc `[θ j, θ i + 2π]` crossing the common ray `2π ≡ 0` in its interior, satisfying
    simplicity (vertex avoidance, adjacent edges meet only at shared endpoints, disjoint edges meet
    at most once at a transverse sign-changing crossing, and no triple crossings). -/
structure PolarGTDrawing (n : ℕ) where
  θ : Fin n → ℝ
  r : Fin n → ℝ
  θ_pos : ∀ i, 0 < θ i
  θ_lt_two_pi : ∀ i, θ i < 2 * Real.pi
  θ_strictMono : StrictMono θ
  r_pos : ∀ i, 0 < r i
  edgeR : (i j : Fin n) → i < j → ℝ → ℝ
  edgeR_cont : ∀ i j (h : i < j),
    ContinuousOn (edgeR i j h) (Set.Icc (θ j) (θ i + 2 * Real.pi))
  edgeR_pos : ∀ i j (h : i < j) t,
    t ∈ Set.Icc (θ j) (θ i + 2 * Real.pi) → 0 < edgeR i j h t
  edgeR_start : ∀ i j (h : i < j), edgeR i j h (θ j) = r j
  edgeR_end : ∀ i j (h : i < j), edgeR i j h (θ i + 2 * Real.pi) = r i
  avoid_vertex : ∀ i j (h : i < j) k, k ≠ i → k ≠ j →
    (k < i → edgeR i j h (θ k + 2 * Real.pi) ≠ r k) ∧
    (j < k → edgeR i j h (θ k) ≠ r k)
  adj_disjoint : ∀ i₁ j₁ (h₁ : i₁ < j₁) i₂ j₂ (h₂ : i₂ < j₂),
    (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
    (i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂) →
    ∀ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (α ≤ θ i₁ ∨ θ j₁ ≤ α) → (α ≤ θ i₂ ∨ θ j₂ ≤ α) →
      ¬ ((α = θ i₁ ∨ α = θ j₁) ∧ (α = θ i₂ ∨ α = θ j₂)) →
      (if α ≤ θ i₁ then edgeR i₁ j₁ h₁ (α + 2 * Real.pi) else edgeR i₁ j₁ h₁ α) ≠
      (if α ≤ θ i₂ then edgeR i₂ j₂ h₂ (α + 2 * Real.pi) else edgeR i₂ j₂ h₂ α)
  disjoint_at_most_one : ∀ i₁ j₁ (h₁ : i₁ < j₁) i₂ j₂ (h₂ : i₂ < j₂),
    i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
    Set.Subsingleton {α : ℝ | α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      (α ≤ θ i₁ ∨ θ j₁ ≤ α) ∧ (α ≤ θ i₂ ∨ θ j₂ ≤ α) ∧
      (if α ≤ θ i₁ then edgeR i₁ j₁ h₁ (α + 2 * Real.pi) else edgeR i₁ j₁ h₁ α) =
      (if α ≤ θ i₂ then edgeR i₂ j₂ h₂ (α + 2 * Real.pi) else edgeR i₂ j₂ h₂ α)}
  proper_crossing : ∀ i₁ j₁ (h₁ : i₁ < j₁) i₂ j₂ (h₂ : i₂ < j₂),
    i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
    (∀ t ∈ Set.Icc (max (θ j₁) (θ j₂)) (min (θ i₁) (θ i₂) + 2 * Real.pi),
      edgeR i₁ j₁ h₁ t = edgeR i₂ j₂ h₂ t →
      ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Set.Ioo (t - ε) t, ∀ b ∈ Set.Ioo t (t + ε),
        (edgeR i₁ j₁ h₁ a - edgeR i₂ j₂ h₂ a) * (edgeR i₁ j₁ h₁ b - edgeR i₂ j₂ h₂ b) < 0) ∧
    (∀ (_ : j₁ < i₂) t, t ∈ Set.Icc (θ j₁) (θ i₂) →
      edgeR i₁ j₁ h₁ t = edgeR i₂ j₂ h₂ (t + 2 * Real.pi) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Set.Ioo (t - ε) t, ∀ b ∈ Set.Ioo t (t + ε),
        (edgeR i₁ j₁ h₁ a - edgeR i₂ j₂ h₂ (a + 2 * Real.pi)) *
        (edgeR i₁ j₁ h₁ b - edgeR i₂ j₂ h₂ (b + 2 * Real.pi)) < 0)
  no_triple_crossing : ∀ i₁ j₁ (h₁ : i₁ < j₁) i₂ j₂ (h₂ : i₂ < j₂) i₃ j₃ (h₃ : i₃ < j₃),
    (i₁ ≠ i₂ ∨ j₁ ≠ j₂) → (i₁ ≠ i₃ ∨ j₁ ≠ j₃) → (i₂ ≠ i₃ ∨ j₂ ≠ j₃) →
    ∀ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      α ≠ θ i₁ → α ≠ θ j₁ → α ≠ θ i₂ → α ≠ θ j₂ → α ≠ θ i₃ → α ≠ θ j₃ →
      (α ≤ θ i₁ ∨ θ j₁ ≤ α) → (α ≤ θ i₂ ∨ θ j₂ ≤ α) → (α ≤ θ i₃ ∨ θ j₃ ≤ α) →
      let r₁ := if α ≤ θ i₁ then edgeR i₁ j₁ h₁ (α + 2 * Real.pi) else edgeR i₁ j₁ h₁ α
      let r₂ := if α ≤ θ i₂ then edgeR i₂ j₂ h₂ (α + 2 * Real.pi) else edgeR i₂ j₂ h₂ α
      let r₃ := if α ≤ θ i₃ then edgeR i₃ j₃ h₃ (α + 2 * Real.pi) else edgeR i₃ j₃ h₃ α
      ¬ (r₁ = r₂ ∧ r₂ = r₃)

/-- Radius of edge `{i, j}` (`i < j`) at canonical angle `α ∈ [0, 2π)`. -/
noncomputable def PolarGTDrawing.radAt {n : ℕ} (D : PolarGTDrawing n)
    (i j : Fin n) (h : i < j) (α : ℝ) : ℝ :=
  if α ≤ D.θ i then D.edgeR i j h (α + 2 * Real.pi) else D.edgeR i j h α

/-- Two edges `e₁, e₂` cross in `D` iff they are disjoint non-degenerate edges meeting at some
    common active angle `α ∈ [0, 2π)`. -/
def PolarGTDrawing.edgesCross {n : ℕ} (D : PolarGTDrawing n)
    (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  ∃ (i₁ j₁ : Fin n) (h₁ : i₁ < j₁) (i₂ j₂ : Fin n) (h₂ : i₂ < j₂),
    e₁ = s(i₁, j₁) ∧ e₂ = s(i₂, j₂) ∧
    i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (α ≤ D.θ i₁ ∨ D.θ j₁ ≤ α) ∧ (α ≤ D.θ i₂ ∨ D.θ j₂ ≤ α) ∧
      D.radAt i₁ j₁ h₁ α = D.radAt i₂ j₂ h₂ α

/-- Crossing system induced by a polar generalized twisted drawing `D`. -/
def PolarGTDrawing.crossSystem {n : ℕ} (D : PolarGTDrawing n) : CrossSystem n where
  crosses := D.edgesCross
  symm := fun ⟨i₁, j₁, h₁, i₂, j₂, h₂, he₁, he₂, h12, h14, h32, h34, α, hα, ha₁, ha₂, heq⟩ =>
    ⟨i₂, j₂, h₂, i₁, j₁, h₁, he₂, he₁, h12.symm, h32.symm, h14.symm, h34.symm,
      α, hα, ha₂, ha₁, heq.symm⟩
  disjoint := fun ⟨_i₁, _j₁, _, _i₂, _j₂, _, he₁, he₂, h12, h14, h32, h34, _⟩ _v ⟨hv₁, hv₂⟩ =>
    let hv₁' := Sym2.mem_iff.mp (he₁ ▸ hv₁)
    let hv₂' := Sym2.mem_iff.mp (he₂ ▸ hv₂)
    Or.elim hv₁'
      (fun hvi₁ => Or.elim hv₂' (fun hvi₂ => h12 (hvi₁.symm.trans hvi₂))
        (fun hvj₂ => h14 (hvi₁.symm.trans hvj₂)))
      (fun hvj₁ => Or.elim hv₂' (fun hvi₂ => h32 (hvj₁.symm.trans hvi₂))
        (fun hvj₂ => h34 (hvj₁.symm.trans hvj₂)))
  nondeg := fun ⟨_i₁, _j₁, h₁, _i₂, _j₂, h₂, he₁, he₂, _⟩ =>
    ⟨he₁.symm ▸ fun hd => ne_of_lt h₁ (Sym2.mk_isDiag_iff.mp hd),
     he₂.symm ▸ fun hd => ne_of_lt h₂ (Sym2.mk_isDiag_iff.mp hd)⟩

/-- A point `p = (α, ρ)` in the universal cover `ℝ × (0, ∞)` lies on vertex `v`. -/
def PolarGTDrawing.OnVertex {n : ℕ} (D : PolarGTDrawing n) (v : Fin n) (p : ℝ × ℝ) : Prop :=
  ∃ k : ℤ, p.1 = D.θ v + (k : ℝ) * (2 * Real.pi) ∧ p.2 = D.r v

/-- A point `p = (α, ρ)` in the universal cover `ℝ × (0, ∞)` lies on edge `{i, j}` (`i < j`). -/
def PolarGTDrawing.OnEdge {n : ℕ} (D : PolarGTDrawing n)
    (i j : Fin n) (h : i < j) (p : ℝ × ℝ) : Prop :=
  ∃ k : ℤ, p.1 - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi) ∧
    p.2 = D.edgeR i j h (p.1 - (k : ℝ) * (2 * Real.pi))

/-- A point `p` lies on the union of edges in `E`. -/
def PolarGTDrawing.OnEdgeSet {n : ℕ} (D : PolarGTDrawing n)
    (E : Finset (Sym2 (Fin n))) (p : ℝ × ℝ) : Prop :=
  ∃ (i j : Fin n) (h : i < j), s(i, j) ∈ E ∧ D.OnEdge i j h p

/-- A point `p` lies on the full drawing `D` (some vertex or edge). -/
def PolarGTDrawing.OnDrawing {n : ℕ} (D : PolarGTDrawing n) (p : ℝ × ℝ) : Prop :=
  (∃ v : Fin n, D.OnVertex v p) ∨ (∃ (i j : Fin n) (h : i < j), D.OnEdge i j h p)

/-- A point `p` lies strictly in the pole disk around `O` (below all vertices and edges) or around
    `Z` (above all vertices and edges). -/
def PolarGTDrawing.InPoleRegion {n : ℕ} (D : PolarGTDrawing n) (P : Pole) (p : ℝ × ℝ) : Prop :=
  match P with
  | .origin => 0 < p.2 ∧ (∀ v : Fin n, p.2 < D.r v) ∧
      ∀ (i j : Fin n) (h : i < j) t, t ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi) →
        p.2 < D.edgeR i j h t
  | .infinity => (∀ v : Fin n, D.r v < p.2) ∧
      ∀ (i j : Fin n) (h : i < j) t, t ∈ Set.Icc (D.θ j) (D.θ i + 2 * Real.pi) →
        D.edgeR i j h t < p.2

/-- Vertex `v` is incident with the cell of pole `P`: there exists a continuous path in the
    punctured plane (lifted to `ℝ × (0, ∞)`) from `InPoleRegion D P` to `v` avoiding `D` on
    `[0, 1)`. -/
def PolarGTDrawing.IncidentWithPoleCell {n : ℕ} (D : PolarGTDrawing n)
    (P : Pole) (v : Fin n) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) ∧
    D.InPoleRegion P (γ 0) ∧
    D.OnVertex v (γ 1) ∧
    ∀ t ∈ Set.Ico (0 : ℝ) 1, ¬ D.OnDrawing (γ t)

/-- Triangle `{a, b, c}` separates the two poles `O` and `Z`: every continuous path in `ℝ × (0, ∞)`
    from `InPoleRegion D .origin` to `InPoleRegion D .infinity` hits the triangle boundary. -/
def PolarGTDrawing.TriangleSeparatesPoles {n : ℕ} (D : PolarGTDrawing n)
    (a b c : Fin n) : Prop :=
  ∀ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) →
    D.InPoleRegion .origin (γ 0) →
    D.InPoleRegion .infinity (γ 1) →
    ∃ t ∈ Set.Icc (0 : ℝ) 1, D.OnEdgeSet ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) (γ t)

/-- In a plane subdrawing `E`, the triangle `vwx` is the triangular face containing pole `P`:
    `v, w, x` are pairwise distinct, all three edges lie in `E`, and every other vertex and edge of
    `E` is separated from `InPoleRegion D P` by the triangle boundary `{vw, vx, wx}`. -/
def PolarGTDrawing.IsPoleTriangularFace {n : ℕ} (D : PolarGTDrawing n)
    (P : Pole) (E : Finset (Sym2 (Fin n))) (v w x : Fin n) : Prop :=
  v ≠ w ∧ v ≠ x ∧ w ≠ x ∧
  s(v, w) ∈ E ∧ s(v, x) ∈ E ∧ s(w, x) ∈ E ∧
  ∀ p : ℝ × ℝ,
    (D.OnEdgeSet (E \ {s(v, w), s(v, x), s(w, x)}) p ∨
      ∃ u : Fin n, u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ D.OnVertex u p) →
    ∀ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).2) →
      D.InPoleRegion P (γ 0) →
      γ 1 = p →
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        D.OnEdgeSet ({s(v, w), s(v, x), s(w, x)} : Finset (Sym2 (Fin n))) (γ t)

/-- Two crossing systems on `Fin n` are weakly isomorphic: there exists a vertex relabeling
    bijection `π : Fin n ≃ Fin n` preserving all crossing edge pairs. -/
def CrossingsIso {n : ℕ} (C₁ C₂ : CrossSystem n) : Prop :=
  ∃ π : Fin n ≃ Fin n,
    ∀ e₁ e₂ : Sym2 (Fin n), C₁.crosses e₁ e₂ ↔ C₂.crosses (e₁.map π) (e₂.map π)

/-- Standard twisted crossing system `T_5` on `Fin 5`: `s(a, d)` crosses `s(b, c)` iff
    `a < b < c < d` (up to symmetry of edges and endpoints). -/
def standardT5Crosses (e₁ e₂ : Sym2 (Fin 5)) : Prop :=
  ∃ a b c d : Fin 5, a < b ∧ b < c ∧ c < d ∧
    ((e₁ = s(a, d) ∧ e₂ = s(b, c)) ∨ (e₁ = s(b, c) ∧ e₂ = s(a, d)))

/-- Cyclic tail of a list starting immediately after `v`. -/
def cyclicAfter {α : Type*} [DecidableEq α] (l : List α) (v : α) : List α :=
  let idx := l.idxOf v
  l.drop (idx + 1) ++ l.take idx

/-- Rim cyclic order `(a, b, d, c)` (or reversed if `rev = true`) of four ordered labels in `T_5`. -/
def t5RimOrder (a b c d : Fin 5) (rev : Bool) : List (Fin 5) :=
  if rev then [c, d, b, a] else [a, b, d, c]

/-- Consistency of a rotation system `rot : Fin 5 → List (Fin 5)` with sign assignment
    `signs : Fin 5 → Bool` on the five 4-element subsets of `Fin 5` (indexed by the omitted vertex). -/
def IsConsistentT5Rotation (signs : Fin 5 → Bool) (rot : Fin 5 → List (Fin 5)) : Prop :=
  (∀ v : Fin 5, (rot v).Perm ((List.finRange 5).erase v)) ∧
  ∀ u v : Fin 5, u ≠ v →
    ∀ a b c d : Fin 5, a < b → b < c → c < d →
      u ≠ a → u ≠ b → u ≠ c → u ≠ d →
      let sub := (rot v).filter (fun x => x ≠ u)
      let rim := cyclicAfter (t5RimOrder a b c d (signs u)) v
      ∃ k : ℕ, k < 3 ∧ sub = rim.drop k ++ rim.take k

/-- A linear cut `p` of the 4 neighbors of `v` in `T_5` survives middle-spoke exclusion:
    `p` is a cyclic shift of some consistent `T_5` rotation at `v` and for every ordered triple
    `(x, y, z)` in `p`, the middle spoke `s(v, y)` does NOT cross `s(x, z)` in `T_5`. -/
def IsT5SurvivingCut (v : Fin 5) (p : List (Fin 5)) : Prop :=
  (∃ signs rot k, IsConsistentT5Rotation signs rot ∧ k < 4 ∧
    p = (rot v).drop k ++ (rot v).take k) ∧
  ∀ i j k : ℕ, (hi : i < j) → (hj : j < k) → (hk : k < p.length) →
    ¬ standardT5Crosses s(v, p[j]'(Nat.lt_trans hj hk))
      s(p[i]'(Nat.lt_trans hi (Nat.lt_trans hj hk)), p[k]'hk)

/-- Combinatorial local-`T_5` cut-vertex axioms for Section 2: `ord` lists the `n - 1` neighbors of
    `v` in linear order such that no triple has a middle crossing spoke and every 4-tuple of
    neighbors satisfies the `T_5` cut-row consistency laws. -/
def IsValidNeighborCut {n : ℕ} (C : CrossSystem n) (v : Fin n)
    (ord : Fin (n - 1) ↪ Fin n) : Prop :=
  (∀ i : Fin (n - 1), ord i ≠ v) ∧
  (∀ i j k : Fin (n - 1), i < j → j < k →
    (C.crosses s(v, ord i) s(ord j, ord k) ∨ C.crosses s(v, ord k) s(ord i, ord j)) ∧
    ¬ (C.crosses s(v, ord i) s(ord j, ord k) ∧ C.crosses s(v, ord k) s(ord i, ord j)) ∧
    ¬ C.crosses s(v, ord j) s(ord i, ord k)) ∧
  (∀ a b c d : Fin (n - 1), a < b → b < c → c < d →
    (C.crosses s(v, ord a) s(ord b, ord d) ↔ C.crosses s(v, ord a) s(ord c, ord d)) ∧
    ((C.crosses s(v, ord a) s(ord b, ord c) ↔ C.crosses s(v, ord b) s(ord c, ord d)) →
      (C.crosses s(v, ord a) s(ord b, ord d) ↔ C.crosses s(v, ord a) s(ord b, ord c))) ∧
    ((C.crosses s(v, ord a) s(ord b, ord c) ↔ C.crosses s(v, ord b) s(ord c, ord d)) →
      C.crosses s(ord a, ord d) s(ord b, ord c)) ∧
    (¬ (C.crosses s(v, ord a) s(ord b, ord c) ↔ C.crosses s(v, ord b) s(ord c, ord d)) →
      C.crosses s(ord a, ord b) s(ord c, ord d)))

/-- Directed graph on `Fin (n - 1)` from Section 2: nonconsecutive pairs `i + 2 ≤ j` are directed
    `i → j` when the left spoke `v-(ord i)` crosses, and `j → i` when the right spoke `v-(ord j)`
    crosses. -/
def cutDigraphEdge {n : ℕ} (C : CrossSystem n) (v : Fin n)
    (ord : Fin (n - 1) ↪ Fin n) (x y : Fin (n - 1)) : Prop :=
  (∃ k : Fin (n - 1), x < k ∧ k < y ∧ C.crosses s(v, ord x) s(ord k, ord y)) ∨
  (∃ k : Fin (n - 1), y < k ∧ k < x ∧ C.crosses s(v, ord x) s(ord y, ord k))

/-- Normalized locally-`T_5` crossing table on `Fin 6`: a finite set `X` of unordered crossing edge
    pairs coming from a `LocallyTwisted5` crossing system on `Fin 6` whose restriction to
    `{0, 1, 2, 3, 4}` is standard `T_5` (`ad × bc` for `a < b < c < d < 5`). -/
def IsNormalizedLocallyTwisted6 (X : Finset (Sym2 (Sym2 (Fin 6)))) : Prop :=
  ∃ C : CrossSystem 6, LocallyTwisted5 C ∧
    (∀ a b c d : Fin 6, a < b → b < c → c < d → d.1 < 5 → IsTwisted4On C a b c d) ∧
    (∀ e₁ e₂ : Sym2 (Fin 6), C.crosses e₁ e₂ ↔ s(e₁, e₂) ∈ X)

/-! ## Compared Theorems (11 statements: 4 core + 7 auxiliary) -/

/-- Core 1: Strengthened pole-vertex uncrossed-edge and polygon-triangulation theorem (`n ≥ 3`).
    For every generalized twisted drawing `D` of `K_n` and either pole `P ∈ {O, Z}`:
    (1) some vertex is incident with the cell of `P`;
    (2) every vertex `v` incident with the cell of `P` has 1 or 2 uncrossed incident edges; and
    (3) for each uncrossed edge `vw` at `v`, there is a plane `2n - 3`-edge polygon triangulation
        `E` with boundary Hamiltonian cycle `cyc` such that `v` has degree `2` in `E`, `vw` lies
        on `cyc`, and the two neighbors `w, x` of `v` on `cyc` form a triangular face `vwx`
        containing `P`. -/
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
  sorry

/-- Core 2: Optimality upper bound (`m ≤ 2n - 3`) and attainment for generalized twisted drawings
    of `K_n` (`n ≥ 3`). -/
theorem generalized_twisted_max_plane_edges (n : ℕ) (hn : 3 ≤ n)
    (D : PolarGTDrawing n) :
    (∀ E : Finset (Sym2 (Fin n)), IsPlaneEdgeSet D.crossSystem E → E.card + 3 ≤ 2 * n) ∧
    (∃ (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n),
      IsPlaneEdgeSet D.crossSystem E ∧ IsPolygonTriangulation E cyc) := by
  sorry

/-- Core 3a: Unconditional five-vertex corollary for `n = 5` and `n = 6`. -/
theorem five_vertex_corollary_five_and_six (n : ℕ) (hn : n = 5 ∨ n = 6)
    (C : CrossSystem n) (hC : LocallyTwisted5 C) :
    ∃ (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n),
      IsPlaneEdgeSet C E ∧ IsHamiltonianCycle E cyc ∧ E.card + 3 = 2 * n := by
  sorry

/-- Core 3b. The five-vertex corollary is unconditional for n = 5 and 6.
    For n ≥ 7 it assumes a polar realization with the given crossing pairs.
    For a simple drawing, the rotation equivalence on p. 2 of arXiv:2508.16178v1
    identifies each five-set rotation up to reversal. Theorem 1 then gives a
    generalized twisted realization. The reverse implication on p. 2 supplies
    matching crossings. Use the common ray as the angular origin and apply W1
    in direction and distance coordinates to obtain the required polar model. -/
theorem five_vertex_corollary (n : ℕ) (hn : 5 ≤ n)
    (C : CrossSystem n) (hC : LocallyTwisted5 C)
    (hReal : 7 ≤ n → ∃ D : PolarGTDrawing n, CrossingsIso D.crossSystem C) :
    ∃ (E : Finset (Sym2 (Fin n))) (cyc : Fin n ≃ Fin n),
      IsPlaneEdgeSet C E ∧ IsHamiltonianCycle E cyc ∧ E.card + 3 = 2 * n := by
  sorry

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
  sorry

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
  sorry

/-- Auxiliary 3: Combinatorial uncrossed-edge theorem at a cut vertex (§2): acyclicity of the
    nonconsecutive-pair digraph, exact sink-uncrossed bijection, and `1` or `2` uncrossed edges. -/
theorem pole_vertex_uncrossed_edges_combinatorial (n : ℕ) (hn : 3 ≤ n)
    (C : CrossSystem n) (hC : LocallyTwisted5 C)
    (v : Fin n) (ord : Fin (n - 1) ↪ Fin n) (hord : IsValidNeighborCut C v ord) :
    (∀ x : Fin (n - 1), ¬ Relation.TransGen (cutDigraphEdge C v ord) x x) ∧
    (∀ i : Fin (n - 1), IsUncrossed C v (ord i) ↔ ∀ j : Fin (n - 1), ¬ cutDigraphEdge C v ord i j) ∧
    1 ≤ (uncrossedNeighbors C v).card ∧ (uncrossedNeighbors C v).card ≤ 2 := by
  sorry

/-- Auxiliary 4: Complete six-vertex normalized table enumeration (exact count `132`) and
    crossing-free 9-edge Hamiltonian witness for every table (§5). -/
theorem six_vertex_normalized_tables_witness :
    ∃ tables : Finset (Finset (Sym2 (Sym2 (Fin 6)))),
      tables.card = 132 ∧
      (∀ X, X ∈ tables ↔ IsNormalizedLocallyTwisted6 X) ∧
      ∀ X ∈ tables, ∃ (E : Finset (Sym2 (Fin 6))) (cyc : Fin 6 ≃ Fin 6),
        IsSimpleEdgeSet E ∧ IsHamiltonianCycle E cyc ∧ E.card = 9 ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, s(e₁, e₂) ∉ X := by
  sorry

/-- A simple drawing in the punctured plane in unit direction and distance
coordinates. The common ray has direction 1. Vertex labels are in nondecreasing
order of the representatives in [0, 2π). Each arc runs from j to i for i < j.
A proper crossing means the two sides of one arc at the meeting point cannot
be joined within a small open neighborhood off the other arc. -/
structure RayDrawing (n : ℕ) where
  θ : Fin n → ℝ
  r : Fin n → ℝ
  angles : ∀ i, θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
  ordered : Monotone θ
  radius : ∀ i, 0 < r i
  arc : (i j : Fin n) → i < j → unitInterval → Circle × ℝ
  cont : ∀ i j h, Continuous (arc i j h)
  inj : ∀ i j h, Function.Injective (arc i j h)
  start : ∀ i j h, arc i j h 0 = (Circle.exp (θ j), r j)
  finish : ∀ i j h, arc i j h 1 = (Circle.exp (θ i), r i)
  positive : ∀ i j h t, 0 < (arc i j h t).2
  ray : ∀ i j h s t, (arc i j h s).1 = (arc i j h t).1 → arc i j h s = arc i j h t
  common : ∀ i j h, ∃ t ∈ Set.Ioo (0 : unitInterval) 1, (arc i j h t).1 = 1
  avoid : ∀ i j h k t, t ∈ Set.Ioo (0 : unitInterval) 1 →
    arc i j h t ≠ (Circle.exp (θ k), r k)
  simple : ∀ i j h k l g, (i ≠ k ∨ j ≠ l) →
    (Set.range (arc i j h) ∩ Set.range (arc k l g)).Subsingleton
  proper : ∀ i j h k l g, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    ∀ t, arc i j h t ∈ Set.range (arc k l g) →
      ∃ U : Set (Circle × ℝ), IsOpen U ∧ arc i j h t ∈ U ∧
        ∀ a b, a < t → t < b → ∀ S : Set (Circle × ℝ),
          IsPreconnected S → S ⊆ U \ Set.range (arc k l g) →
          arc i j h a ∈ S → arc i j h b ∉ S
  no_three : ∀ i j h k l g u v f, (i ≠ k ∨ j ≠ l) → (i ≠ u ∨ j ≠ v) →
    (k ≠ u ∨ l ≠ v) → ∀ a b c, a ∈ Set.Ioo (0 : unitInterval) 1 →
      b ∈ Set.Ioo (0 : unitInterval) 1 → c ∈ Set.Ioo (0 : unitInterval) 1 →
      ¬ (arc i j h a = arc k l g b ∧ arc k l g b = arc u v f c)

/-- Intersection of the two original arc images for disjoint edges. -/
def RayDrawing.crosses {n : ℕ} (A : RayDrawing n) (e f : Sym2 (Fin n)) : Prop :=
  ∃ (i j : Fin n) (h : i < j) (k l : Fin n) (g : k < l),
    e = s(i, j) ∧ f = s(k, l) ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
    (Set.range (A.arc i j h) ∩ Set.range (A.arc k l g)).Nonempty

/-- Boundary incidence in the punctured plane. The pole cell is the part of
the complement reachable from below or above the entire drawing. Taking its
closure at a vertex imposes no access path terminating at that vertex. -/
def RayDrawing.boundary {n : ℕ} (A : RayDrawing n) (P : Pole) (v : Fin n) : Prop :=
  let free := {p : Circle × ℝ | 0 < p.2 ∧
    (∀ i, p ≠ (Circle.exp (A.θ i), A.r i)) ∧
    ∀ i j h, p ∉ Set.range (A.arc i j h)}
  (Circle.exp (A.θ v), A.r v) ∈ closure {q | ∃ p : Circle × ℝ,
    (Pole.casesOn (motive := fun _ => Prop) P
      (0 < p.2 ∧ (∀ i, p.2 < A.r i) ∧ ∀ i j h t, p.2 < (A.arc i j h t).2)
      ((∀ i, A.r i < p.2) ∧ ∀ i j h t, (A.arc i j h t).2 < p.2)) ∧
    JoinedIn free p q}

/-- For n ≥ 3, every simple ray-monotone drawing with a common interior ray
has a polar representation. Each original arc is reparametrized by a strictly
increasing homeomorphism onto its lifted interval. The representation preserves
crossings, and ordinary boundary incidence at either pole is equivalent to the
lifted access predicate used in the triangulation theorem. -/
theorem ray_drawing_polar_input (n : ℕ) (hn : 3 ≤ n) (A : RayDrawing n) :
    ∃ D : PolarGTDrawing n, D.θ = A.θ ∧ D.r = A.r ∧
      (∀ i j (h : i < j), ∃ φ : unitInterval ≃ₜ Set.Icc (A.θ j) (A.θ i + 2 * Real.pi),
        StrictMono φ ∧ ∀ t, A.arc i j h t =
          (Circle.exp (φ t).val, D.edgeR i j h (φ t).val)) ∧
      (∀ e f, D.edgesCross e f ↔ A.crosses e f) ∧
      ∀ P v, A.boundary P v ↔ D.IncidentWithPoleCell P v := by
  sorry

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
  sorry

/-- At any vertex on either pole cell, the neighbors have an order
satisfying the triple and quadruple conditions of the combinatorial theorem. -/
theorem PolarGTDrawing.polar_cut_is_valid_neighbor_cut {n : ℕ} (D : PolarGTDrawing n)
    (P : Pole) {v : Fin n} (hv : D.IncidentWithPoleCell P v) :
    ∃ ord : Fin (n - 1) ↪ Fin n, IsValidNeighborCut D.crossSystem v ord := by
  sorry

end GeneralizedTwistedDrawings
