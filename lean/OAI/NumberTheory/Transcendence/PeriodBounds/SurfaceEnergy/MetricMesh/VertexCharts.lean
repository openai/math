module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.PlanarFan
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Unrolling around a vertex

On a closed mesh, take a cyclic orbit of corners (`DigitRing`).
Lay the incident faces on the diamond (L¹ unit ball), using the
planar fan. We get a consistent development from the closed
diamond to the surface. Conversely the diamond coordinates (in
the *open* diamond) propagate along stitchings.

In the absence of self-paired edges (`Unfolded`), distinct sectors
in one face give distinct coordinates (in the open diamond). By finiteness of
models we can even separate them uniformly, away from the rim of
the diamond. This allows us to use the whole open star to make
local charts (even if the development is not injective in the large).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh

open Set Filter Topology Fan
open scoped NNReal

variable {ι : Type} (M : Mesh ι) {e f : Edge ι}

def Unfolded : Prop := ∀ e, M.twin e ≠ e

/-! ## Combinatorics of the link -/

def previous (e : Edge ι) : Edge ι :=
  (e.1, e.2 + if M.neg e.1 then 1 else 2)

@[simp] lemma previous_fst (e) : (M.previous e).1 = e.1 := rfl

lemma previous_injective : Function.Injective M.previous := by
  intro _ _ h
  rw [previous,previous,Prod.mk.injEq] at h
  obtain ⟨h₁,h₂⟩ := h
  rw [h₁] at h₂
  exact Prod.ext h₁ (add_right_cancel h₂)

@[simp] lemma finish_previous (e) : M.finish (M.previous e) = M.start e := by
  simp only [finish,previous,start]
  split
  · rfl
  · rw [add_assoc]; exact add_zero _

@[simp] lemma start_previous (e) : M.start (M.previous e) = e.2+2 := by
  simp only [start,previous]; split
  · rw [add_assoc]; rfl
  · rfl

lemma third_previous (e) : (M.previous e).2+2 = M.finish e := by
  simp only [previous,finish]; split
  · rw [add_assoc]; exact add_zero _
  · rw [add_assoc]; rfl

lemma ext_start (hf : e.1 = f.1) (h : M.start e = M.start f) : e = f := by
  simp only [start,hf] at h
  refine Prod.ext hf ?_
  split at h
  · exact add_right_cancel h
  · exact h

lemma ext_finish (hf : e.1 = f.1) (h : M.finish e = M.finish f) : e = f := by
  simp only [finish,hf] at h
  refine Prod.ext hf ?_
  split at h
  · exact h
  · exact add_right_cancel h

lemma exists_start (i : ι) (j) : ∃ e, e.1 = i ∧ M.start e = j := by
  refine ⟨(i,if M.neg i then j-1 else j),rfl,?_⟩
  simp only [start]; split <;> simp

def spin (e : Edge ι) : Edge ι := M.twin (M.previous e)

def nub (e : Edge ι) : ι × ℂ := (e.1,corner (M.start e))

/-- One trip around a vertex. Each corner is specified by its
outgoing edge. -/
structure DigitRing (M : Mesh ι) (m : ℕ) [NeZero m] where
  out : Fin m → Edge ι
  turn (k) : out (k+1) = M.spin (out k)
  inj : Function.Injective out
  conn (k l) : M.Rel (M.nub (out k)) (M.nub (out l))
  closed : M.Closed

variable {M}

lemma Closed.rel_spin (h : M.Closed) (e) : M.Rel (M.nub e) (M.nub (M.spin e)) := by
  simpa [nub,spin] using Rel.side (h.notMem (M.previous e)) (right_mem_Icc.mpr zero_le_one)

open Function in
lemma Closed.spool [Finite ι] (h : M.Closed) (e) :
    ∃ (m : ℕ) (_ : NeZero m) (s : M.DigitRing m), s.out 0 = e := by
  let m := minimalPeriod M.spin e
  have inj : Injective M.spin := M.invol.injective.comp M.previous_injective
  have : NeZero m := ⟨(minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts e)).ne'⟩
  have rel (n) : M.Rel (M.nub e) (M.nub (M.spin^[n] e)) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (h.rel_spin _)
  refine ⟨m, inferInstance,
    ⟨fun k => M.spin^[k.val] e, ?_, ?_, fun k l => (rel k.val).symm.trans (rel l.val), h⟩,
    rfl⟩
  · intro k
    rw [show (k+1).val = (k.val+1)%m by simp [Fin.val_add]]
    rw [iterate_mod_minimalPeriod_eq,iterate_succ_apply']
  · exact fun k l eq => Fin.ext (iterate_injOn_Iio_minimalPeriod k.isLt l.isLt eq)

variable {m : ℕ} [NeZero m]

lemma DigitRing.bound [Finite ι] (s : M.DigitRing m) {n} (h : M.Bounded n) : m ≤ n := by
  let f : Fin m → Edge ι := fun k => ((s.out k).1,M.start (s.out k))
  have inj : Function.Injective f := by
    intro k l e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact s.inj (M.ext_start h₁ h₂)
  have : m = (range f).ncard := by rw [ncard_range_of_injective inj, Nat.card_fin]
  exact this.trans_le ((ncard_le_ncard (by rintro _ ⟨k,rfl⟩; exact s.conn 0 k)).trans
    (h (M.nub (s.out 0))))

/-! ## Models for a single corner sector -/

abbrev Turn := Equiv.Perm (Fin 3)

namespace Turn

variable (σ : Turn) {z x : ℂ}

def pair (z : ℂ) : ℂ := ⟨wt z (σ 1),wt z (σ 2)⟩

lemma pair_mem (hz : z ∈ patch) : σ.pair z ∈ sector := ⟨wt_nonneg hz _, wt_nonneg hz _⟩

lemma total_pair (z) : total (σ.pair z) = 1 - wt z (σ 0) := by
  have h := wt_sum z
  rw [← Equiv.sum_comp σ, Fin.sum_univ_three] at h
  rw [total_eq,pair]
  linarith

lemma pair_lipschitz : ∃ C, LipschitzWith C σ.pair :=
  ⟨_,Complex.equivRealProdCLM.symm.lipschitzWith.comp
    ((lipschitz_wt_apply (σ 1)).prodMk (lipschitz_wt_apply (σ 2)))⟩

def frame : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (corner (σ 1) - corner (σ 0)) +
    Complex.imCLM.smulRight (corner (σ 2) - corner (σ 0))

def fill (x : ℂ) : ℂ := corner (σ 0) + σ.frame x

lemma fill_pair (z) : σ.fill (σ.pair z) = z := by
  have h := sum_wt_smul_corner z
  rw [← Equiv.sum_comp σ, Fin.sum_univ_three] at h
  simp only [fill,frame,add_apply,ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply,pair]
  have wt := wt_sum z
  rw [← Equiv.sum_comp σ, Fin.sum_univ_three] at wt
  linear_combination (norm := module) h - wt • corner (σ 0)

lemma pair_injective : Function.Injective σ.pair := Function.LeftInverse.injective σ.fill_pair

lemma frame_surjective : Function.Surjective σ.frame := by
  intro y
  exact ⟨_,add_left_cancel (σ.fill_pair (corner (σ 0) + y))⟩

lemma pair_fill (x) : σ.pair (σ.fill x) = x := by
  have inj : Function.Injective σ.frame.toLinearMap :=
    LinearMap.injective_iff_surjective.mpr σ.frame_surjective
  exact inj (add_left_cancel (σ.fill_pair (σ.fill x)))

lemma wt_fill (x) :
    wt (σ.fill x) (σ 0) = 1 - total x ∧
    wt (σ.fill x) (σ 1) = x.re ∧ wt (σ.fill x) (σ 2) = x.im := by
  have h := σ.pair_fill x
  refine ⟨?_,congrArg Complex.re h,congrArg Complex.im h⟩
  have := σ.total_pair (σ.fill x)
  rw [h] at this; linarith

lemma cases (j) : j = σ 0 ∨ j = σ 1 ∨ j = σ 2 := by
  obtain ⟨j,rfl⟩ := σ.surjective j
  simpa using trichotomy3 0 j

lemma fill_mem (hx : x ∈ sector) (ht : total x ≤ 1) : σ.fill x ∈ patch := by
  rw [mem_patch_iff]
  intro j
  rcases σ.cases j with rfl|rfl|rfl
  · rw [(σ.wt_fill x).1]; exact sub_nonneg.mpr ht
  · rw [(σ.wt_fill x).2.1]; exact hx.1
  · rw [(σ.wt_fill x).2.2]; exact hx.2

lemma fill_interior (hr : 0 < x.re) (hi : 0 < x.im) (ht : total x < 1) :
    σ.fill x ∈ interior patch := by
  rw [mem_interior_patch_iff]
  intro j
  rcases σ.cases j with rfl|rfl|rfl
  · rw [(σ.wt_fill x).1]; exact sub_pos.mpr ht
  · rw [(σ.wt_fill x).2.1]; exact hr
  · rw [(σ.wt_fill x).2.2]; exact hi

def stamp (k : Fin m) : ℂ → ℂ := encode k ∘ σ.pair

omit [NeZero m] in
lemma lipschitz (k : Fin m) : ∃ C, LipschitzWith C (σ.stamp k) := by
  obtain ⟨_,h⟩ := σ.pair_lipschitz
  obtain ⟨_,g⟩ := encode_lipschitz k
  exact ⟨_,g.comp h⟩

lemma radial (k : Fin m) (hz : z ∈ patch) :
    radius (σ.stamp k z) = 1 - wt z (σ 0) :=
  (radius_encode k (σ.pair_mem hz)).trans (σ.total_pair z)

def decode (k : Fin m) (q : Quadrant) : ℂ → ℂ :=
  σ.fill ∘ readout k q

lemma at_cone {k : Fin m} {q} (hx : x ∈ cone k q) (hr : radius x ≤ 1) :
    σ.decode k q x ∈ patch ∧ σ.stamp k (σ.decode k q x) = x := by
  refine ⟨σ.fill_mem hx.2 ((total_readout hx).trans_le hr), ?_⟩
  simpa [stamp,decode,pair_fill] using encode_readout hx

def slope (k : Fin m) (q : Quadrant) : ℂ →L[ℝ] ℂ := σ.frame.comp (readout k q)

omit [NeZero m] in
lemma decode_sub (k : Fin m) (q x y) :
    σ.decode k q x - σ.decode k q y = σ.slope k q (x-y) := by
  rw [map_sub]
  simp [decode,fill,slope]

end Turn

lemma det_frame (M : Mesh ι) (e) : (Turn.frame (M.ends e)).det = M.sign e.1 := by
  rw [det_two]
  obtain ⟨i,j⟩ := e
  simp [Turn.frame,start,finish,sign]
  have a : (1+1:Fin 3) = 2 := rfl
  have b : (1+2:Fin 3) = 0 := rfl
  have c : (2+1:Fin 3) = 0 := rfl
  have d : (2+2:Fin 3) = 1 := rfl
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simpa using trichotomy3 0 j) with rfl|rfl|rfl <;>
    cases h : M.neg i <;> simp [corner,a,b,c,d]

namespace DigitRing

variable (s : M.DigitRing m) {k l : Fin m} {x y z w : ℂ}

def face (k) := (s.out k).1
def toe (k) := M.start (s.out k)
def back (k) := M.previous (s.out k)
def style (k : Fin m) : Turn := M.ends (s.out k)
def stamp (k) := (s.style k).stamp k

lemma det_slope (k q) : 0 < M.sign (s.face k) * ((s.style k).slope k q).det := by
  have dc : ((s.style k).slope k q).det = (s.style k).frame.det * (readout k q).det :=
    LinearMap.det_comp (s.style k).frame.toLinearMap (readout k q).toLinearMap
  rw [dc]
  unfold style face
  rw [det_frame, ← mul_assoc]
  unfold sign; split <;> simpa using det_pos k q

lemma radial (k) (hz : z ∈ patch) :
    radius (s.stamp k z) = 1 - wt z (s.toe k) := by
  simpa [stamp,style,toe] using (s.style k).radial k hz

lemma twin_back (k) : M.twin (s.back k) = s.out (k+1) := (s.turn k).symm

lemma twin_out (k) : M.twin (s.out k) = s.back (k-1) := by
  rw [← M.twin_twin (s.back _), s.twin_back, sub_add_cancel]

lemma finish_back (k) : M.finish (s.back k) = s.toe k := M.finish_previous _

lemma pair_out (k t) : (s.style k).pair (M.side (s.out k) t) = ⟨t,0⟩ := by
  simp [style,Turn.pair,wt_side_finish,wt_side_third]

lemma pair_back (k t) : (s.style k).pair (M.side (s.back k) t) = ⟨0,1-t⟩ := by
  simp only [style,Turn.pair,back, ends_one, ends_two]
  rw [← third_previous, ← start_previous M (s.out k), wt_side_third, wt_side_start]

lemma toe_of_pair_zero (k) (h : (s.style k).pair z = 0) :
    z = corner (s.toe k) := by
  apply (s.style k).pair_injective
  rw [h, toe, ← side_zero, pair_out]
  rfl

def Along (k : Fin m) (z : ℂ) (l : Fin m) (w : ℂ) : Prop :=
  l = k+1 ∧ ∃ t ∈ Icc (0:ℝ) 1, z = M.side (s.back k) t ∧ w = M.side (s.out l) (1-t)

lemma along (hw : w ∈ patch)
    (h : Joint k ((s.style k).pair z) l ((s.style l).pair w)) :
    s.Along k z l w := by
  obtain ⟨e,t,ez,ew⟩ := h
  have ht : t ∈ Icc (0:ℝ) 1 := by
    rw [← show ((s.style l).pair w).re = t from congrArg Complex.re ew]
    exact wt_mem hw _
  refine ⟨e,1-t,one_sub_mem ht,(s.style k).pair_injective ?_,(s.style l).pair_injective ?_⟩
  · rw [ez,pair_back,sub_sub_cancel]
  · rw [ew,pair_out,sub_sub_cancel]

lemma collision (hz : z ∈ patch) (hw : w ∈ patch)
    (h : s.stamp k z = s.stamp l w) :
    z = corner (s.toe k) ∧ w = corner (s.toe l) ∨ k = l ∧ z = w ∨
    s.Along k z l w ∨ s.Along l w k z := by
  rcases Fan.collision ((s.style k).pair_mem hz) ((s.style l).pair_mem hw) h with
    ⟨a,b⟩|⟨rfl,h⟩|h|h
  · exact .inl ⟨s.toe_of_pair_zero k a,s.toe_of_pair_zero l b⟩
  · exact .inr (.inl ⟨rfl,(s.style k).pair_injective h⟩)
  · exact .inr (.inr (.inl (s.along hw h)))
  · exact .inr (.inr (.inr (s.along hz h)))

lemma Along.rel {s : M.DigitRing m} (h : s.Along k z l w) :
    M.Rel (s.face k,z) (s.face l,w) := by
  obtain ⟨rfl,t,ht,rfl,rfl⟩ := h
  have := Rel.side (s.closed.notMem (s.back k)) ht
  rw [s.twin_back] at this
  exact this

lemma rel (hz : z ∈ patch) (hw : w ∈ patch)
    (h : s.stamp k z = s.stamp l w) :
    M.Rel (s.face k,z) (s.face l,w) := by
  rcases s.collision hz hw h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|a|a
  · exact s.conn k l
  · exact .refl _
  · exact a.rel
  · exact a.rel.symm

lemma stamp_turn (k) {t : ℝ} (ht : t ≤ 1) :
    s.stamp k (M.side (s.back k) t) =
      s.stamp (k+1) (M.side (s.out (k+1)) (1-t)) := by
  simp only [stamp,Turn.stamp,Function.comp_apply,s.pair_back,s.pair_out]
  exact encode_next k (sub_nonneg.mpr ht)

/-- The stamps propagate from sector to sector by edge gluings,
in the open diamond. -/
def Sees (i : ι) (z x : ℂ) : Prop :=
  ∃ k, s.face k = i ∧ s.stamp k z = x

lemma move (hr : radius x < 1) {a b : ι × ℂ} (ha : s.Sees a.1 a.2 x) (h : M.Rel a b) :
    s.Sees b.1 b.2 x := by
  rw [rel_iff_chain] at h
  induction h with
  | refl => exact ha
  | tail _ h ih =>
    cases h with
    | @side e he t ht =>
      obtain ⟨k,f,eq⟩ := ih
      change s.face k = e.1 at f
      change s.stamp k (M.side e t) = x at eq
      change s.Sees (M.twin e).1 (M.side (M.twin e) (1-t)) x
      rcases M.ends_cases e (s.toe k) with start|finish|third
      · have : s.out k = e := M.ext_start f start
        subst e
        rw [s.twin_out]
        refine ⟨k-1, rfl, ?_⟩
        rwa [s.stamp_turn _ (one_sub_mem ht).2, sub_add_cancel, sub_sub_cancel]
      · have : s.back k = e := M.ext_finish f ((s.finish_back k).trans finish)
        subst e
        rw [s.twin_back]
        exact ⟨k+1,rfl,(s.stamp_turn _ ht.2).symm.trans eq⟩
      · rw [← eq, s.radial _ (M.side_mem _ ht), third, wt_side_third, sub_zero] at hr
        exact (lt_irrefl _ hr).elim

lemma ext_toe (hf : s.face k = s.face l) (ht : s.toe k = s.toe l) : k = l :=
  s.inj (M.ext_start hf ht)

lemma along_same (hu : M.Unfolded) (hf : s.face k = s.face l)
    (hk : 0 < wt z (s.toe k)) (hl : 0 < wt z (s.toe l))
    (h : s.Along k z l z) : k = l := by
  obtain ⟨e,t,ht,rfl,h⟩ := h
  rw [← s.finish_back k,wt_side_finish] at hk
  rcases ht.2.eq_or_lt with rfl|lt
  · rw [side_one,s.finish_back,wt_corner] at hl
    split at hl
    · exact s.ext_toe hf (by assumption)
    · exact (lt_irrefl _ hl).elim
  · have eo := (M.side_inj (e := s.back k) (show t ∈ Ioo (0:ℝ) 1 from ⟨hk,lt⟩) hf h).1
    exact (hu (s.back k) (by rw [s.twin_back, ← e, eo])).elim

lemma distinct (hu : M.Unfolded) (hf : s.face k = s.face l)
    (hz : z ∈ patch) (hr : radius (s.stamp k z) < 1)
    (he : s.stamp k z = s.stamp l z) : k = l := by
  have hr' : radius (s.stamp l z) < 1 := he ▸ hr
  rw [s.radial _ hz,sub_lt_self_iff] at hr hr'
  rcases s.collision hz hz he with ⟨rfl,e⟩|⟨e,_⟩|a|a
  · exact s.ext_toe hf (corner_injective e)
  · exact e
  · exact s.along_same hu hf hr hr' a
  · exact (s.along_same hu hf.symm hr' hr a).symm

/-! ## Uniform constants -/

structure Reach (m : ℕ) [NeZero m] (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/100
  separate : ∀ {ι : Type} {M : Mesh ι} (s : M.DigitRing m), M.Unfolded →
    ∀ {i z x y}, z ∈ patch → s.Sees i z x → s.Sees i z y →
    radius x ≤ 9/10 → dist x y ≤ 4*r → x = y

private lemma eventually_sep (m : ℕ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ (σ τ : Turn) (k l : Fin m),
      (∀ z ∈ patch, radius (σ.stamp k z) < 1 → σ.stamp k z ≠ τ.stamp l z) →
      ∀ z ∈ patch, radius (σ.stamp k z) ≤ 9/10 → 4*r < dist (σ.stamp k z) (τ.stamp l z) := by
  refine eventually_all.mpr fun σ => eventually_all.mpr fun τ =>
    eventually_all.mpr fun k => eventually_all.mpr fun l => eventually_all.mpr fun distinct => ?_
  have c := (σ.lipschitz k).choose_spec.continuous
  let D := patch ∩ {z | radius (σ.stamp k z) ≤ 9/10}
  have hD : IsCompact D := isCompact_patch.inter_right
    (isClosed_le (cont_radius.comp c) continuous_const)
  by_cases ne : D.Nonempty
  · obtain ⟨w,⟨hw,hw'⟩,min⟩ := hD.exists_isMinOn ne
      (c.dist (τ.lipschitz l).choose_spec.continuous).continuousOn
    have h := dist_pos.mpr (distinct w hw
      (lt_of_le_of_lt hw' (by norm_num : (9:ℝ)/10 < 1)))
    filter_upwards [eventually_lt_nhds (div_pos h (by norm_num : (0:ℝ) < 4))] with r hr
    exact fun _ hz hz' => lt_of_lt_of_le (by linarith) (min ⟨hz,hz'⟩)
  · exact .of_forall fun _ z hz hz' => (ne ⟨z,hz,hz'⟩).elim

lemma reach (m : ℕ) [NeZero m] : ∃ r, Reach m r := by
  have g := (eventually_sep m).and (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100))
  have gt : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h,h'⟩ := (gt.and
    (g.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,hr,h'.le,?_⟩
  rintro ι M s hu i z _ _ hz ⟨k,hk,rfl⟩ ⟨l,hl,rfl⟩ rad d
  congr 2
  by_contra ne
  exact (h (s.style k) (s.style l) k l
    (fun _ hw a e => ne (s.distinct hu (hk.trans hl.symm) hw a e)) z hz rad).not_ge d

structure Budget (m : ℕ) (A : ℝ) : Prop where
  gt : 1 < A
  stamp (σ : Turn) (k : Fin m) (z w : ℂ) :
    dist (σ.stamp k z) (σ.stamp k w) ≤ A * dist z w
  slope (σ : Turn) (k : Fin m) (q : Quadrant) :
    ‖σ.slope k q‖ ≤ A ∧ ‖σ.slope k q‖^2 / |(σ.slope k q).det| ≤ A

lemma budget (m : ℕ) : ∃ A, Budget m A := by
  have h : ∀ᶠ A : ℝ in atTop, ∀ (σ : Turn) (k : Fin m),
      (∀ z w, dist (σ.stamp k z) (σ.stamp k w) ≤ A * dist z w) ∧
      ∀ q, ‖σ.slope k q‖ ≤ A ∧ ‖σ.slope k q‖^2 / |(σ.slope k q).det| ≤ A := by
    refine eventually_all.mpr fun σ => eventually_all.mpr fun k => Eventually.and ?_
      (eventually_all.mpr fun q => (eventually_ge_atTop _).and (eventually_ge_atTop _))
    obtain ⟨C,hC⟩ := σ.lipschitz k
    filter_upwards [eventually_ge_atTop (C:ℝ)] with A hA
    exact fun z w => (hC.dist_le_mul z w).trans (mul_le_mul_of_nonneg_right hA dist_nonneg)
  obtain ⟨A,hA,g⟩ := ((eventually_gt_atTop 1).and h).exists
  exact ⟨A,hA,fun σ k => (g σ k).1,fun σ k => (g σ k).2⟩

end DigitRing

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh
