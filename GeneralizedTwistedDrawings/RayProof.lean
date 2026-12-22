/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayAccess
public import GeneralizedTwistedDrawings.RayTransfer

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)


lemma poleIff (hn : 3 ≤ n) (P : Pole) (v : Fin n) :
    A.boundary P v ↔ (A.polar hn).IncidentWithPoleCell P v := by
  refine ⟨?_,A.projectAccess hn P v⟩
  intro bd
  obtain ⟨q,near,p,reg,path⟩ :=
    mem_closure_iff_nhds.mp ((A.boundaryIff P v).mp bd) _ (A.access hn v)
  obtain ⟨δ,last⟩ := near path.target_mem
  apply A.liftAccess hn P v reg (path.somePath.trans δ)
  intro t ht
  rw [Path.trans_apply]
  split
  · exact path.somePath_mem _
  apply last
  change 2 * t.val - 1 < (1 : ℝ)
  change t.val < (1 : ℝ) at ht
  linarith

end GeneralizedTwistedDrawings.RayDrawing

namespace GeneralizedTwistedDrawings

/-- Lift each arc to a radial graph and transport crossings and pole access. -/
theorem ray_drawing_polar_input (n : ℕ) (hn : 3 ≤ n) (A : RayDrawing n) :
    ∃ D : PolarGTDrawing n, D.θ = A.θ ∧ D.r = A.r ∧
      (∀ i j (h : i < j), ∃ φ : unitInterval ≃ₜ Set.Icc (A.θ j) (A.θ i + 2 * Real.pi),
        StrictMono φ ∧ ∀ t, A.arc i j h t =
          (Circle.exp (φ t).val, D.edgeR i j h (φ t).val)) ∧
      (∀ e f, D.edgesCross e f ↔ A.crosses e f) ∧
      ∀ P v, A.boundary P v ↔ D.IncidentWithPoleCell P v := by
  refine ⟨A.polar hn,rfl,rfl,?_,A.crossIff hn,A.poleIff hn⟩
  exact fun i j h => ⟨A.param i j h,(A.paramExists i j h).choose_spec.1,A.reprArc i j h⟩

end GeneralizedTwistedDrawings
