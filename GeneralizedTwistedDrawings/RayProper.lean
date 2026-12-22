/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayGraph

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)


lemma properShift {i j k l : Fin n} (h : i < j) (g : k < l)
    (a : i ≠ k) (b : i ≠ l) (c : j ≠ k) (d : j ≠ l)
    (s : ℝ) (per : ∀ x, Circle.exp (x+s) = Circle.exp x)
    (t : ℝ) (ht : t ∈ Icc (A.θ j) (A.θ i + τ))
    (hs : t+s ∈ Icc (A.θ l) (A.θ k + τ))
    (eq : A.rad i j h t = A.rad k l g (t+s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ioo (t-ε) t, ∀ y ∈ Ioo t (t+ε),
      (A.rad i j h x - A.rad k l g (x+s)) * (A.rad i j h y - A.rad k l g (y+s)) < 0 := by
  have gr := A.graph i j h ht
  have gs := A.graph k l g hs
  have p : (Circle.exp t, A.rad i j h t) ∈ range (A.arc k l g) :=
    ⟨_, by rw [gs, per, eq]⟩
  have it := A.interior h g a b c d ht p
  have is' := A.interior g h a.symm c.symm b.symm d.symm hs
    ⟨_, by rw [gr, eq, per]⟩
  obtain ⟨U,op,hu,sep⟩ := A.proper i j h k l g a b c d (A.timeAt i j h t) (gr.symm ▸ p)
  let F : ℝ × ℝ → Circle × ℝ := fun z => (Circle.exp z.1, A.rad k l g (z.1+s) + z.2)
  have fc : Continuous F := (Circle.exp.continuous.comp continuous_fst).prodMk
    (((A.radCont k l g).comp (continuous_fst.add continuous_const)).add continuous_snd)
  have fu : F (t,0) ∈ U := by simpa [F, gr,eq] using hu
  obtain ⟨B,hB,C,hC,sub⟩ := mem_nhds_prod_iff.mp ((op.preimage fc).mem_nhds fu)
  obtain ⟨lo,hi,zero,box⟩ := mem_nhds_iff_exists_Ioo_subset.mp hC
  let Δ := fun x => A.rad i j h x - A.rad k l g (x+s)
  have dc : Continuous Δ := (A.radCont i j h).sub ((A.radCont k l g).comp
    (continuous_id.add continuous_const))
  have ev : ∀ᶠ x in 𝓝 t, x ∈ B ∧ x ∈ Icc (A.θ j) (A.θ i + τ) ∧
      x+s ∈ Icc (A.θ l) (A.θ k + τ) ∧ Δ x ∈ Ioo lo hi :=
    by
      have m : Continuous (fun x : ℝ => x + s) := continuous_id.add continuous_const
      have z : Δ t ∈ Ioo lo hi := by simpa [Δ, eq] using zero
      exact inter_mem hB (inter_mem (Icc_mem_nhds it.1 it.2)
        (inter_mem (m.continuousAt.preimage_mem_nhds (Icc_mem_nhds is'.1 is'.2))
          (dc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds z))))
  obtain ⟨u,v,uv,small⟩ := ev.exists_Ioo_subset
  have nz (x : ℝ) (mx : x ∈ Ioo u v) (ne : x ≠ t) : Δ x ≠ 0 := by
    obtain ⟨_,m,r,_⟩ := small mx
    intro e
    have ex : A.rad i j h x = A.rad k l g (x+s) := sub_eq_zero.mp e
    have same := A.simple i j h k l g (.inl a)
      (show (Circle.exp x, A.rad i j h x) ∈ range (A.arc i j h) ∩ range (A.arc k l g) from
        ⟨⟨_,A.graph i j h m⟩, ⟨_, by rw [A.graph k l g r, per, ex]⟩⟩) ⟨⟨_,gr⟩,p⟩
    exact ne (Circle.exp_injOn_Icc (by linarith [A.strict h] : A.θ i + τ - A.θ j < τ)
      m ht (congrArg Prod.fst same))
  refine ⟨min (t-u) (v-t), lt_min (sub_pos.mpr uv.1) (sub_pos.mpr uv.2), ?_⟩
  rintro x ⟨xl,xt⟩ y ⟨ty,yr⟩
  have mx : x ∈ Ioo u v :=
    ⟨by linarith [min_le_left (t-u) (v-t)], xt.trans uv.2⟩
  have my : y ∈ Ioo u v :=
    ⟨uv.1.trans ty, by linarith [min_le_right (t-u) (v-t)]⟩
  obtain ⟨_,ix,_,dx⟩ := small mx
  obtain ⟨_,iy,_,dy⟩ := small my
  have impossible (J : Set ℝ) (jc : IsPreconnected J) (js : J ⊆ Ioo lo hi)
      (j0 : 0 ∉ J) (jx : Δ x ∈ J) (jy : Δ y ∈ J) : False := by
    apply sep _ _ (A.timeLt i j h ix ht xt) (A.timeLt i j h ht iy ty)
      (F '' (Ioo u v ×ˢ J)) ((isPreconnected_Ioo.prod jc).image _ fc.continuousOn)
    · rintro _ ⟨⟨w,z⟩,⟨mw,mz⟩,rfl⟩
      obtain ⟨bw,_,sw,_⟩ := small mw
      refine ⟨sub ⟨bw,box (js mz)⟩, fun mem => j0 ?_⟩
      have we := A.graph k l g sw
      rw [per] at we
      have zz : A.rad k l g (w+s) + z = A.rad k l g (w+s) :=
        A.uniqueR g mem ⟨_,we⟩
      rwa [show (0 : ℝ) = z by linarith]
    · exact ⟨(x,Δ x),⟨mx,jx⟩, by rw [A.graph i j h ix]; simp [F,Δ]⟩
    · exact ⟨(y,Δ y),⟨my,jy⟩, by rw [A.graph i j h iy]; simp [F,Δ]⟩
  rcases (nz x mx xt.ne).lt_or_gt with nx|nx <;>
    rcases (nz y my ty.ne').lt_or_gt with ny|ny
  · exact (impossible (Ioo lo 0) isPreconnected_Ioo (Ioo_subset_Ioo le_rfl zero.2.le)
      (fun z => lt_irrefl _ z.2) ⟨dx.1,nx⟩ ⟨dy.1,ny⟩).elim
  · exact mul_neg_of_neg_of_pos nx ny
  · exact mul_neg_of_pos_of_neg nx ny
  · exact (impossible (Ioo 0 hi) isPreconnected_Ioo (Ioo_subset_Ioo zero.1.le le_rfl)
      (fun z => lt_irrefl _ z.1) ⟨nx,dx.2⟩ ⟨ny,dy.2⟩).elim
