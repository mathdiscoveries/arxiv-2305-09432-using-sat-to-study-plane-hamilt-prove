/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.EulerBound
public import GeneralizedTwistedDrawings.FiveVertex

@[expose] public section

namespace GeneralizedTwistedDrawings

/-!
# Five-Vertex Corollary (`Main.lean`)

Combines the unconditional five- and six-vertex classification (`FiveVertex.lean`) with the
generalized twisted polygon-triangulation theorem (`EulerBound.lean` / `Induction.lean`) and
weak-isomorphic realizability (`CrossingsIso`) for `n ≥ 7`, supplied for simple drawings by
Aichholzer et al. (`arXiv:2508.16178v1`, Theorem 1) together with crossing determination by
rotation systems.
-/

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
  classical
  by_cases h7 : 7 ≤ n
  · obtain ⟨D, π, hsame⟩ := hReal h7
    obtain ⟨_, E, cyc, hplaneD, htri⟩ := generalized_twisted_max_plane_edges n (by omega) D
    have hmap_inj : Function.Injective (Sym2.map π) := by
      intro e₁ e₂ heq
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          change s(π a, π b) = s(π c, π d) at heq
          rw [Sym2.eq_iff] at heq ⊢
          exact heq.imp (fun ⟨h1, h2⟩ => ⟨π.injective h1, π.injective h2⟩)
            (fun ⟨h1, h2⟩ => ⟨π.injective h1, π.injective h2⟩)
    refine ⟨E.image (Sym2.map π), cyc.trans π, ⟨?_, ?_⟩, ⟨by omega, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        intro hd
        exact hplaneD.1 s(a, b) he' (Sym2.mk_isDiag_iff.mpr (π.injective (Sym2.mk_isDiag_iff.mp hd)))
    · intro e₁ he₁ e₂ he₂ hc
      rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
      exact hplaneD.2 e₁' he₁' e₂' he₂' ((hsame e₁' e₂').mpr hc)
    · intro i
      exact Finset.mem_image.mpr ⟨s(cyc i, cyc (cycNext i)), htri.2.1.2 i, rfl⟩
    · rw [Finset.card_image_of_injective E hmap_inj]
      exact htri.2.2.1
  · exact five_vertex_corollary_five_and_six n (by omega) C hC

end GeneralizedTwistedDrawings
