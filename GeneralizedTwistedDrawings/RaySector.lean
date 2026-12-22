/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedTwistedDrawings.RayLift

@[expose] public section

noncomputable section
open Set Filter Topology
namespace GeneralizedTwistedDrawings.RayDrawing
variable {n : ℕ} (A : RayDrawing n)
local notation "τ" => (2 * Real.pi)

def mix (a b t : ℝ) := (1-t)*a + t*b

@[simp] lemma mix0 (a b : ℝ) : mix a b 0 = a := by simp [mix]
@[simp] lemma mix1 (a b : ℝ) : mix a b 1 = b := by simp [mix]

lemma mixMem {a b l u t : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (ht : t ∈ Ico 0 1) : mix a b t ∈ Ioo l u := by
  unfold mix
  constructor
  · nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ha.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.1.le)]
  · nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ha.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.2.le)]

lemma weight {a b y : ℝ} (hy : y ∈ Icc a b) :
    ∃ w ∈ Icc (0 : ℝ) 1, mix a b w = y := by
  apply intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (show Continuous (mix a b) by unfold mix; fun_prop).continuousOn
  simpa using hy

lemma interpolate {L U : ℝ → ℝ} {y c : ℝ} (cl : Continuous L) (cu : Continuous U)
    (sep : ∀ t ∈ Ico (0 : ℝ) 1, L t < U t)
    (hy : y ∈ Ioo (L 0) (U 0)) (hc : c ∈ Icc (L 1) (U 1)) :
    ∃ r : ℝ → ℝ, Continuous r ∧ r 0 = y ∧ r 1 = c ∧
      ∀ t ∈ Ico (0 : ℝ) 1, r t ∈ Ioo (L t) (U t) := by
  obtain ⟨a,ha,ea⟩ := weight (Ioo_subset_Icc_self hy)
  obtain ⟨b,hb,eb⟩ := weight hc
  have pa : 0 < a := ha.1.lt_of_ne (by intro h; rw [← h,mix0] at ea; exact hy.1.ne ea)
  have qa : a < 1 := ha.2.lt_of_ne (by intro h; rw [h,mix1] at ea; exact hy.2.ne ea.symm)
  refine ⟨fun t => mix (L t) (U t) (mix a b t), by unfold mix; fun_prop,
    by simpa using ea, by simpa using eb, ?_⟩
  intro t ht
  have p : 0 < mix a b t := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) pa)
    (mul_nonneg ht.1 hb.1)
  have q : mix a b t < 1 := by
    unfold mix
    nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr qa),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.2)]
  have d := sub_pos.mpr (sep t ht)
  change mix _ _ _ ∈ _
  rw [mix]
  constructor <;> linarith only [mul_pos p d, mul_pos (sub_pos.mpr q) d]

/-- Follow the gap containing y, allowing either outside wall to bound it. -/
lemma sector (S : Set (ℝ → ℝ)) (fin : S.Finite) {l u c y : ℝ}
    (hc : c ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (data : ∀ f ∈ S, Continuous f ∧ f 1 = c ∧ f 0 ≠ y ∧
      ∀ t ∈ Ico (0 : ℝ) 1, f t ∈ Ioo l u)
    (apart : ∀ f ∈ S, ∀ g ∈ S, ∀ t ∈ Ico (0 : ℝ) 1, f t = g t → f = g) :
    ∃ r : ℝ → ℝ, Continuous r ∧ r 0 = y ∧ r 1 = c ∧
      ∀ t ∈ Ico (0 : ℝ) 1, r t ∈ Ioo l u ∧ ∀ f ∈ S, f t ≠ r t := by
  classical
  let B := insert (fun _ : ℝ => l) (insert (fun _ : ℝ => u) S)
  have fb : B.Finite := (fin.insert _).insert _
  have cb (f) (hf : f ∈ B) : Continuous f := by
    rcases hf with rfl|rfl|h
    · exact continuous_const
    · exact continuous_const
    exact (data _ h).1
  have diff (f) (hf : f ∈ B) (g) (hg : g ∈ B) (t) (ht : t ∈ Ico (0 : ℝ) 1)
      (e : f t = g t) : f = g := by
    rcases hf with rfl|rfl|h <;> rcases hg with rfl|rfl|k
    · rfl
    · exact ((hc.1.trans hc.2).ne e).elim
    · exact ((((data _ k).2.2.2 t ht).1.ne) e).elim
    · exact ((hc.1.trans hc.2).ne e.symm).elim
    · rfl
    · exact ((((data _ k).2.2.2 t ht).2.ne') e).elim
    · exact ((((data _ h).2.2.2 t ht).1.ne') e).elim
    · exact ((((data _ h).2.2.2 t ht).2.ne) e).elim
    exact apart _ h _ k t ht e
  have ord (f) (hf : f ∈ B) (g) (hg : g ∈ B) (lt : f 0 < g 0) (t)
      (ht : t ∈ Ico (0 : ℝ) 1) : f t < g t := by
    by_contra! le
    obtain ⟨x,hx,eq⟩ := isPreconnected_Ico.intermediate_value₂
      (left_mem_Ico.mpr zero_lt_one) ht (cb f hf).continuousOn (cb g hg).continuousOn lt.le le
    exact lt.ne (congrFun (diff f hf g hg x hx eq) 0)
  have ord' (f) (hf : f ∈ B) (g) (hg : g ∈ B) (le : f 0 ≤ g 0) (t)
      (ht : t ∈ Ico (0 : ℝ) 1) : f t ≤ g t := by
    rcases le.eq_or_lt with e|e
    · rw [diff f hf g hg 0 (left_mem_Ico.mpr zero_lt_one) e]
    exact (ord f hf g hg e t ht).le
  have bl : (fun _ : ℝ => l) ∈ B := .inl rfl
  have bu : (fun _ : ℝ => u) ∈ B := .inr (.inl rfl)
  let low := {f ∈ B | f 0 < y}
  let high := {f ∈ B | y < f 0}
  have fl : low.Finite := fb.subset fun _ h => h.1
  have fu : high.Finite := fb.subset fun _ h => h.1
  obtain ⟨L,hL,maxL⟩ := fl.toFinset.exists_max_image (fun f => f 0)
    ⟨_,fl.mem_toFinset.mpr ⟨bl,hy.1⟩⟩
  obtain ⟨U,hU,minU⟩ := fu.toFinset.exists_min_image (fun f => f 0)
    ⟨_,fu.mem_toFinset.mpr ⟨bu,hy.2⟩⟩
  obtain ⟨lb,ly⟩ := fl.mem_toFinset.mp hL
  obtain ⟨ub,uy⟩ := fu.mem_toFinset.mp hU
  have lc : L 1 ≤ c := by
    rcases lb with rfl|rfl|h
    · exact hc.1.le
    · exact (hy.2.not_ge ly.le).elim
    exact (data _ h).2.1.le
  have uc : c ≤ U 1 := by
    rcases ub with rfl|rfl|h
    · exact (hy.1.not_ge uy.le).elim
    · exact hc.2.le
    exact (data _ h).2.1.ge
  obtain ⟨r,cr,r0,r1,hr⟩ := interpolate (cb _ lb) (cb _ ub)
    (ord _ lb _ ub (ly.trans uy)) ⟨ly,uy⟩ ⟨lc,uc⟩
  refine ⟨r,cr,r0,r1,fun t ht => ⟨⟨?_,?_⟩,?_⟩⟩
  · exact (ord' _ bl _ lb (maxL _ (fl.mem_toFinset.mpr ⟨bl,hy.1⟩)) t ht).trans_lt (hr t ht).1
  · exact (hr t ht).2.trans_le (ord' _ ub _ bu (minU _ (fu.mem_toFinset.mpr ⟨bu,hy.2⟩)) t ht)
  intro f hf
  have bf : f ∈ B := .inr (.inr hf)
  rcases (data _ hf).2.2.1.lt_or_gt with lt|lt
  · exact ((ord' _ bf _ lb (maxL f (fl.mem_toFinset.mpr ⟨bf,lt⟩)) t ht).trans_lt (hr t ht).1).ne
  exact ((hr t ht).2.trans_le (ord' _ ub _ bf (minU f (fu.mem_toFinset.mpr ⟨bf,lt⟩)) t ht)).ne'
