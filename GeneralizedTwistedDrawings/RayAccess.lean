/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayBox

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)


lemma access (hn : 3 ≤ n) (v : Fin n) :
    ∀ᶠ q in 𝓝 (A.vertex v), q ∈ A.free →
      ∃ γ : Path q (A.vertex v), ∀ t : unitInterval, t < 1 → γ t ∈ A.free := by
  obtain ⟨a,b,l,u,av,rv,pos,box⟩ := A.localBox hn v
  have op := (isLocalHomeomorph_circleExp.isOpenMap _ (isOpen_Ioo (a := a) (b := b))).prod
    (isOpen_Ioo (a := l) (b := u))
  apply (op.eventually_mem (show A.vertex v ∈ _ from ⟨⟨_,av,rfl⟩,rv⟩)).mono
  rintro ⟨_,y⟩ ⟨⟨x,hx,rfl⟩,hy⟩ freeQ
  let z := mix x (A.θ v)
  have zc : Continuous z := by unfold z mix; fun_prop
  have z0 : z 0 = x := mix0 ..
  have z1 : z 1 = A.θ v := mix1 ..
  have zm (t) (ht : t ∈ Ico (0 : ℝ) 1) := mixMem hx av ht
  have sl (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      (z t ≤ A.θ v ↔ x ≤ A.θ v) ∧ (A.θ v ≤ z t ↔ A.θ v ≤ x) := by
    have e : z t - A.θ v = (1-t)*(x-A.θ v) := by unfold z mix; ring
    constructor
    · rw [← sub_nonpos,e,show (1-t)*(x-A.θ v) ≤ 0 ↔ x-A.θ v ≤ 0 by
        simpa using (mul_le_mul_iff_right₀ (sub_pos.mpr ht.2) (b := x-A.θ v) (c := 0)),sub_nonpos]
    rw [← sub_nonneg,e,mul_nonneg_iff_of_pos_left (sub_pos.mpr ht.2),sub_nonneg]
  have sp (i j) (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      A.spoke v i j (z t) ↔ A.spoke v i j x := by simp only [spoke,(sl t ht).1,(sl t ht).2]
  let f := fun (i j : Fin n) (h : i < j) => A.branch v i j h ∘ z
  let S := {w : ℝ → ℝ | ∃ i j h, A.spoke v i j x ∧ w = f i j h}
  have fin : S.Finite := by
    let T := {p : Fin n × Fin n // p.1 < p.2}
    apply (finite_range (fun p : T => f p.1.1 p.1.2 p.2)).subset
    rintro w ⟨i,j,h,_,rfl⟩
    exact ⟨⟨(i,j),h⟩,rfl⟩
  have mem (i j) (h : i < j) (s : A.spoke v i j x) (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      (Circle.exp (z t), f i j h t) ∈ range (A.arc i j h) :=
    A.branchMem h (box _ (zm t ht)).1 ((sp i j t ht).mpr s)
  have data : ∀ w ∈ S, Continuous w ∧ w 1 = A.r v ∧ w 0 ≠ y ∧
      ∀ t ∈ Ico (0 : ℝ) 1, w t ∈ Ioo l u := by
    rintro w ⟨i,j,h,s,rfl⟩
    refine ⟨(A.branchCont v i j h).comp zc, ?_, ?_,
      fun t ht => (box _ (zm t ht)).2.1 i j h ((sp i j t ht).mpr s)⟩
    · simp only [f, Function.comp_apply, z1]
      exact A.branchEnd h (s.imp And.left And.left)
    · intro e
      have p := mem i j h s 0 (left_mem_Ico.mpr zero_lt_one)
      rw [z0,e] at p
      exact freeQ.2.2 i j h p
  have apart : ∀ w ∈ S, ∀ W ∈ S, ∀ t ∈ Ico (0 : ℝ) 1, w t = W t → w = W := by
    rintro _ ⟨i,j,h,s,rfl⟩ _ ⟨k,m,g,r,rfl⟩ t ht eq
    by_cases diff : i ≠ k ∨ j ≠ m
    · have both : (Circle.exp (z t), f i j h t) ∈
          range (A.arc i j h) ∩ range (A.arc k m g) :=
        ⟨mem i j h s t ht, by rw [eq]; exact mem k m g r t ht⟩
      have same := A.simple i j h k m g diff both
        ⟨(A.endpoint h).mpr (s.imp And.left And.left),
         (A.endpoint g).mpr (r.imp And.left And.left)⟩
      have et := icoExp (box _ (zm t ht)).1 (A.angles v) (congrArg Prod.fst same)
      have ex := le_antisymm ((sl t ht).1.mp et.le) ((sl t ht).2.mp et.ge)
      have const (w) (hw : w ∈ S) : w = fun _ => A.r v := by
        obtain ⟨p,q,e,a,rfl⟩ := hw
        funext b'
        change A.branch v p q e (mix x (A.θ v) b') = A.r v
        rw [ex,show mix (A.θ v) (A.θ v) b' = A.θ v by unfold mix; ring]
        exact A.branchEnd e (a.imp And.left And.left)
      exact (const _ ⟨i,j,h,s,rfl⟩).trans (const _ ⟨k,m,g,r,rfl⟩).symm
    push Not at diff
    obtain ⟨rfl,rfl⟩ := diff
    rfl
  obtain ⟨r,cr,r0,r1,good⟩ := sector S fin rv hy data apart
  let γ := fun t => (Circle.exp (z t), r t)
  have cg : Continuous γ := (Circle.exp.continuous.comp zc).prodMk cr
  refine ⟨Path.ofLine cg.continuousOn (by simp [γ,z0,r0]) (by simp [γ,z1,r1,vertex]),?_⟩
  intro t ht
  change γ t.val ∈ A.free
  have mt : t.val ∈ Ico (0 : ℝ) 1 := ⟨t.property.1,ht⟩
  obtain ⟨yr,off⟩ := good _ mt
  apply A.freeOf hn (pos _ yr)
  intro i j h hit
  have s := (sp i j _ mt).mp ((box _ (zm _ mt)).2.2 _ yr i j h hit)
  exact off (f i j h) ⟨i,j,h,s,rfl⟩ (A.uniqueR h (mem i j h s _ mt) hit)
