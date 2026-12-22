/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayProper

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)

lemma meet {i j k l : Fin n} (h : i < j) (g : k < l) {x : ℝ}
    (hx : x ∈ Ico 0 τ) (m : x ≤ A.θ i ∨ A.θ j ≤ x) (r : x ≤ A.θ k ∨ A.θ l ≤ x)
    (e : A.canon i j h x = A.canon k l g x) :
    (Circle.exp x, A.canon i j h x) ∈ range (A.arc i j h) ∩ range (A.arc k l g) :=
  ⟨A.onCanon h hx m, by rw [e]; exact A.onCanon g hx r⟩

def polar (hn : 3 ≤ n) : PolarGTDrawing n where
  θ := A.θ
  r := A.r
  θ_pos := A.anglePos hn
  θ_lt_two_pi := fun i => (A.angles i).2
  θ_strictMono := A.strict
  r_pos := A.radius
  edgeR := A.rad
  edgeR_cont := fun i j h => (A.radCont i j h).continuousOn
  edgeR_pos := fun i j h _ _ => A.positive i j h _
  edgeR_start := by
    intro i j h
    exact A.uniqueR h ⟨_, A.graph i j h ⟨le_rfl,A.span i j⟩⟩ ⟨0,A.start ..⟩
  edgeR_end := by
    intro i j h
    have e := A.graph i j h (right_mem_Icc.mpr (A.span i j))
    rw [Circle.exp_add_two_pi] at e
    exact A.uniqueR h ⟨_,e⟩ ⟨1,A.finish ..⟩
  avoid_vertex := by
    intro i j h k a b
    have bad (m : A.vertex k ∈ range (A.arc i j h)) : False := ((A.endpoint h).mp m).elim a b
    constructor
    · intro lt e
      apply bad
      have eq := A.graph i j h (show A.θ k + τ ∈ Icc (A.θ j) (A.θ i + τ) from
        ⟨A.span k j,by linarith [A.strict lt]⟩)
      rw [Circle.exp_add_two_pi,e] at eq
      exact ⟨_,eq⟩
    · intro lt e
      apply bad
      have eq := A.graph i j h (show A.θ k ∈ Icc (A.θ j) (A.θ i + τ) from
        ⟨(A.strict lt).le,A.span i k⟩)
      rw [e] at eq
      exact ⟨_,eq⟩
  adj_disjoint := by
    intro i j h k l g diff adj x hx m r ne e
    obtain ⟨v,vi,vk⟩ : ∃ v, (v = i ∨ v = j) ∧ (v = k ∨ v = l) := by
      rcases adj with a|a|a|a
      · exact ⟨i,.inl rfl,.inl a⟩
      · exact ⟨i,.inl rfl,.inr a⟩
      · exact ⟨j,.inr rfl,.inl a⟩
      · exact ⟨j,.inr rfl,.inr a⟩
    have same := A.simple i j h k l g diff (A.meet h g hx m r e)
      ⟨(A.endpoint h).mpr vi,(A.endpoint g).mpr vk⟩
    have eq := icoExp hx (A.angles v) (congrArg Prod.fst same)
    exact ne ⟨vi.imp (fun z => eq.trans (congrArg A.θ z)) (fun z => eq.trans (congrArg A.θ z)),
      vk.imp (fun z => eq.trans (congrArg A.θ z)) (fun z => eq.trans (congrArg A.θ z))⟩
  disjoint_at_most_one := by
    rintro i j h k l g a _ _ _ x ⟨hx,m,r,e⟩ y ⟨hy,u,v,f⟩
    exact icoExp hx hy (congrArg Prod.fst (A.simple i j h k l g (.inl a)
      (A.meet h g hx m r e) (A.meet h g hy u v f)))
  proper_crossing := by
    intro i j h k l g a b c d
    constructor
    · rintro t ⟨low,up⟩ e
      rw [max_le_iff] at low
      have up : t ≤ A.θ i + τ ∧ t ≤ A.θ k + τ := by
        constructor <;> linarith [min_le_left (A.θ i) (A.θ k), min_le_right (A.θ i) (A.θ k)]
      simpa only [add_zero] using A.properShift h g a b c d 0 (by simp) t
        ⟨low.1,up.1⟩ (by rw [add_zero]; exact ⟨low.2,up.2⟩) (by simpa using e)
    · rintro _ t ⟨low,up⟩ e
      exact A.properShift h g a b c d τ Circle.exp_add_two_pi t
        ⟨low,up.trans (A.span i k)⟩
        ⟨by linarith [(A.angles l).2,(A.angles j).1], by linarith⟩ e
  no_triple_crossing := by
    rintro i j h k l g u v f a b c x hx xi xj xk xl xu xv m r s
    change ¬ (A.canon i j h x = A.canon k l g x ∧ A.canon k l g x = A.canon u v f x)
    rintro ⟨e,d⟩
    obtain ⟨p,hp,ep⟩ := A.inner h hx xi xj (A.onCanon h hx m)
    obtain ⟨q,hq,eq⟩ := A.inner g hx xk xl (A.onCanon g hx r)
    obtain ⟨z,hz,ez⟩ := A.inner f hx xu xv (A.onCanon f hx s)
    exact A.no_three i j h k l g u v f a b c p q z hp hq hz
      ⟨by rw [ep,eq,e],by rw [eq,ez,d]⟩

lemma crossIff (hn : 3 ≤ n) (e f : Sym2 (Fin n)) :
    (A.polar hn).edgesCross e f ↔ A.crosses e f := by
  constructor
  · rintro ⟨i,j,h,k,l,g,r,s,a,b,c,d,x,hx,m,w,z⟩
    exact ⟨i,j,h,k,l,g,r,s,a,b,c,d,_,A.meet h g hx m w z⟩
  · rintro ⟨i,j,h,k,l,g,r,s,a,b,c,d,⟨p,y⟩,m,w⟩
    obtain ⟨x,hx,u,ex⟩ := A.canonical h m
    obtain ⟨z,hz,v,ez⟩ := A.canonical g w
    have same := icoExp hx hz (ex.symm.trans ez)
    subst z
    change p = Circle.exp x at ex
    subst p
    exact ⟨i,j,h,k,l,g,r,s,a,b,c,d,x,hx,u,v,
      (A.uniqueR h (A.onCanon h hx u) m).trans (A.uniqueR g w (A.onCanon g hx v))⟩
