/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

namespace GeneralizedTwistedDrawings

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

end GeneralizedTwistedDrawings
