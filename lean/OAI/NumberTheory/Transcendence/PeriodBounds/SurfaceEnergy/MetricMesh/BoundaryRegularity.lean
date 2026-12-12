module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Smooth up to the boundary

Justifies using smooth-on-the-closed-face in the sense
`ContDiffOn`, also if "smooth up to" means admitting a
smooth extension.

Reduce to passing one bounding hyperplane of a solid polyhedron.
Use Seeley-style extension by reflection with moment matching
(including at corners). Weights here from the sine series.

Outline:

* Extension property localizes (partition of unity) and we
  can assume data bounded support.
* Locally around a point we keep just the bounding halfspaces
  through the point. Pick a direction strictly inward. We can
  remove the walls one by one.
* Removal of one wall (`Stage`): inside the new region D,
  the wall gives two closed halves A and B. We already have the
  function on A. Reflect B along the chosen direction into A, with scale `jump n` (<0) in that
  direction. Sum the pulled-back functions against `coeff l n`;
  l=0 would suffice to give a continuous extension. But the
  family of operators indexed by l is closed under differentiation
  in a simple way (tangential and transverse terms; the latter
  pick up one extra factor of `jump n`, which is the same as
  incrementing l), so we have exact matching of derivatives on the
  wall. We get smoothness by induction on order.
* Weights: pick jumps $(-3)^{2n+1}$ and l=0 weights from
  $\sin(\pi/2)$; since $\sin((-3)^l\pi/2) = 1$ we have all
  moments!

Cf. also (bump-function idiom here, including the tuple for
`ContDiffBump`) PeriodRelations.Four.IntegrationPieces, for globalizing
already-open germs, and many similar uses.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace RollOut

def jump (n : ℕ) : ℝ := (-3)^(2*n+1)

def coeff (l n : ℕ) : ℝ :=
  (-1)^n * ((-3)^l * (Real.pi / 2))^(2*n+1) / (2*n+1).factorial

lemma moment (l) : HasSum (coeff l) 1 := by
  have sin : Real.sin ((-3)^l * (Real.pi / 2)) = 1 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',mul_assoc,neg_mul,Real.sin_neg,Real.sin_three_mul,ih]
      norm_num
  unfold coeff
  simpa only [sin] using Real.hasSum_sin ((-3)^l * (Real.pi / 2))

lemma coeff_succ (l n) : coeff (l+1) n = jump n * coeff l n := by
  simp only [coeff,jump,pow_succ' (-3 : ℝ) l]
  rw [mul_assoc (-3 : ℝ),mul_pow]
  ring

lemma jump_eq (n) : jump n = -(9^n * 3) := by
  rw [jump,pow_succ,pow_mul]
  norm_num

/-- A hyperplane, `u x = b`. -/
structure Wall (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  u : E →L[ℝ] ℝ
  b : ℝ

namespace Wall
variable (w : Wall E)

def h (x) := w.u x - w.b

lemma cont : Continuous w.h := by unfold h; fun_prop

def top : Set E := {x | 0 ≤ w.h x}
def bottom : Set E := {x | w.h x ≤ 0}

lemma closed_top : IsClosed w.top := isClosed_le continuous_const w.cont
lemma closed_bottom : IsClosed w.bottom := isClosed_le w.cont continuous_const

lemma convex_top : Convex ℝ w.top := by
  simp only [top,h,sub_nonneg]
  exact convex_halfSpace_ge ⟨map_add w.u,map_smul w.u⟩ _

lemma convex_bottom : Convex ℝ w.bottom := by
  simp only [bottom,h,sub_nonpos]
  exact convex_halfSpace_le ⟨map_add w.u,map_smul w.u⟩ _

end Wall

structure Solid (D : Set E) : Prop where
  cv : Convex ℝ D
  cl : IsClosed D
  solid : (interior D).Nonempty

structure Good (D K : Set E) (f : E → F) : Prop where
  smooth : ContDiffOn ℝ ∞ f D
  support : ∀ x ∈ D, x ∉ K → f x = 0

namespace Good

variable {D K : Set E} {f : E → F}

lemma bound (h : Good D K f) (hD : IsClosed D) (hK : IsCompact K) :
    ∃ C, ∀ x ∈ D, ‖f x‖ ≤ C := by
  obtain ⟨c,hc⟩ := (hK.inter_right hD).exists_bound_of_continuousOn
    (h.smooth.continuousOn.mono inter_subset_right)
  refine ⟨max c 0, fun x hx => ?_⟩
  by_cases e : x ∈ K
  · exact le_max_of_le_left (hc x ⟨e,hx⟩)
  · rw [h.support x hx e,norm_zero]
    exact le_max_right ..

lemma partials (h : Good D K f) (hD : Solid D) (hK : IsClosed K)
    (L : E →L[ℝ] E) :
    Good D K fun x => (fderivWithin ℝ f D x).comp L where
  smooth := (ContinuousLinearMap.compL ℝ E E F).flip L |>.contDiff |>.comp_contDiffOn
    (((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_convex hD.cv hD.solid)).mp h.smooth).2)
  support x hx xk := by
    have : f =ᶠ[𝓝[D] x] fun _ => (0 : F) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds xk),
        self_mem_nhdsWithin] with y yk hy
      exact h.support y hy yk
    rw [this.fderivWithin_eq (h.support x hx xk)]
    simp

end Good

/-- Localize the data for one extension step. -/
structure Stage (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Set E
  K : Set E
  compact : IsCompact K
  w : Wall E
  v : E
  height : w.u v = 1
  inward : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ D
  upper : Solid (D ∩ w.top)
  lower : Solid (D ∩ w.bottom)

namespace Stage
variable (d : Stage E)

abbrev A := d.D ∩ d.w.top
abbrev B := d.D ∩ d.w.bottom

def reflect (n : ℕ) (x : E) := x + ((jump n - 1) * d.w.h x) • d.v
def normal := d.w.u.smulRight d.v
def tangent := ContinuousLinearMap.id ℝ E - d.normal

lemma mapsTo (n) : MapsTo (d.reflect n) d.B d.A := by
  rintro x ⟨hx,hb : d.w.h x ≤ 0⟩
  have neg : jump n ≤ 0 := by rw [jump_eq,neg_nonpos]; positivity
  refine ⟨d.inward x hx _ (mul_nonneg_of_nonpos_of_nonpos (by linarith) hb),?_⟩
  change 0 ≤ d.w.u (d.reflect n x) - d.w.b
  rw [reflect,map_add,map_smul,d.height,smul_eq_mul,mul_one]
  unfold Wall.h at *
  linarith [mul_nonneg_of_nonpos_of_nonpos neg hb]

lemma affine (n) :
    d.reflect n = fun x => (d.tangent + jump n • d.normal) x -
      ((jump n - 1) * d.w.b) • d.v := by
  funext x
  simp [reflect,Wall.h,tangent,normal]
  module

lemma derivative (n x) :
    HasFDerivAt (d.reflect n) (d.tangent + jump n • d.normal) x := by
  rw [d.affine]
  exact (d.tangent + jump n • d.normal).hasFDerivAt.sub_const _

def rollTerm (f : E → F) (l n : ℕ) (x : E) := coeff l n • f (d.reflect n x)

open Classical in
def roll (f : E → F) (l : ℕ) (x : E) :=
  if 0 ≤ d.w.h x then f x else ∑' n, d.rollTerm f l n x

lemma onTop (f : E → F) (l) : EqOn (d.roll f l) f d.A := fun _ hx => ite_eq_left hx.2

lemma onBottom (f : E → F) (l) :
    EqOn (d.roll f l) (fun x => ∑' n, d.rollTerm f l n x) d.B := by
  intro x hx
  by_cases h : 0 ≤ d.w.h x
  · have e := le_antisymm (show d.w.h x ≤ 0 from hx.2) h
    rw [roll,ite_eq_left h]
    simpa [rollTerm,reflect,e] using ((moment l).smul_const (f x)).tsum_eq.symm
  · exact ite_eq_right h

lemma union : d.A ∪ d.B = d.D := by
  ext x
  exact ⟨fun h => h.elim (·.1) (·.1), fun hx =>
    (le_total 0 (d.w.h x)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)⟩

variable {f : E → F}

lemma bound (h : Good d.A d.K f) (l) :
    ∃ u, Summable u ∧ ∀ n x, x ∈ d.B → ‖d.rollTerm f l n x‖ ≤ u n := by
  obtain ⟨C,hC⟩ := h.bound d.upper.cl d.compact
  refine ⟨_,(moment l).summable.norm.mul_right C,?_⟩
  intro n x hx
  rw [rollTerm,norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ (d.mapsTo n hx)) (norm_nonneg _)

variable [CompleteSpace F]

lemma sum (h : Good d.A d.K f) (l) {x} (hx : x ∈ d.B) :
    Summable fun n => d.rollTerm f l n x :=
  let ⟨_,hu,b⟩ := d.bound h l
  hu.of_norm_bounded fun n => b n x hx

lemma continuous (h : Good d.A d.K f) (l) : ContinuousOn (d.roll f l) d.D := by
  obtain ⟨_,hu,b⟩ := d.bound h l
  rw [← d.union]
  have bot (n) : ContinuousOn (d.rollTerm f l n) d.B :=
    continuousOn_const.smul (h.smooth.continuousOn.comp
      (fun x _ => (d.derivative n x).continuousAt.continuousWithinAt) (d.mapsTo n))
  exact (h.smooth.continuousOn.congr (d.onTop ..)).union_of_isClosed
    ((continuousOn_tsum bot hu b).congr (d.onBottom ..)) d.upper.cl d.lower.cl

def part (f : E → F) (L : E →L[ℝ] E) (x : E) :=
  (fderivWithin ℝ f d.A x).comp L

omit [CompleteSpace F] in
lemma good (h : Good d.A d.K f) (L) : Good d.A d.K (d.part f L) :=
  h.partials d.upper d.compact.isClosed _

omit [CompleteSpace F] in
lemma diff (h : Good d.A d.K f) (l n) (x) (hx : x ∈ interior d.B) :
    HasFDerivAt (d.rollTerm f l n)
      (d.rollTerm (d.part f d.tangent) l n x + d.rollTerm (d.part f d.normal) (l+1) n x) x := by
  have r := ((h.smooth.differentiableOn (by simp)) _ (d.mapsTo n (interior_subset hx))).hasFDerivWithinAt
  have comp := (r.comp x (d.derivative n x).hasFDerivWithinAt (d.mapsTo n)).hasFDerivAt
    (mem_interior_iff_mem_nhds.mp hx)
  convert! (comp.const_smul (coeff l n)) using 1
  ext y
  simp [rollTerm,part,coeff_succ]
  module

def Jet (f : E → F) (l : ℕ) (x : E) :=
  d.roll (d.part f d.tangent) l x + d.roll (d.part f d.normal) (l+1) x

lemma diff_negative (h : Good d.A d.K f) (l) (x) (hx : x ∈ interior d.B) :
    HasFDerivAt (d.roll f l) (d.Jet f l x) x := by
  have hx' := interior_subset hx
  obtain ⟨_,u,b⟩ := d.bound (d.good h d.tangent) l
  obtain ⟨_,v,c⟩ := d.bound (d.good h d.normal) (l+1)
  rw [Jet,d.onBottom _ _ hx',d.onBottom _ _ hx',
    ← Summable.tsum_add (d.sum (d.good h _) _ hx') (d.sum (d.good h _) _ hx')]
  refine (hasFDerivAt_tsum_of_isPreconnected (u.add v) isOpen_interior
    (d.lower.cv.interior.isPreconnected) (d.diff h l)
    (fun n y hy => (norm_add_le ..).trans
      (add_le_add (b _ _ (interior_subset hy)) (c _ _ (interior_subset hy))))
    hx (d.sum h _ hx') hx).congr_of_eventuallyEq ?_
  exact (d.onBottom _ _).eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)

lemma diff_roll (h : Good d.A d.K f) (l) (x) :
    HasFDerivWithinAt (d.roll f l) (d.Jet f l x) d.D x := by
  rw [← d.union]
  apply HasFDerivWithinAt.union
  · by_cases hx : x ∈ d.A
    · have e : d.Jet f l x = fderivWithin ℝ f d.A x := by
        rw [Jet,d.onTop _ _ hx,d.onTop _ _ hx]
        ext y; simp [part,tangent]
      rw [e]
      exact (h.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt.congr
        (d.onTop ..) (d.onTop _ _ hx)
    · exact .of_notMem_closure (by rwa [d.upper.cl.closure_eq])
  · by_cases hx : x ∈ d.B
    · have cl : closure (interior d.B) = d.B :=
        (d.lower.cv.closure_interior_eq_closure_of_nonempty_interior d.lower.solid).trans
          d.lower.cl.closure_eq
      have sub : interior d.B ⊆ d.D := fun _ hy => (interior_subset hy).1
      have cj : ContinuousOn (d.Jet f l) d.D :=
        (d.continuous (d.good h _) _).add (d.continuous (d.good h _) _)
      rw [← cl]
      apply hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun y hy => (d.diff_negative h l y hy).differentiableAt.differentiableWithinAt)
        d.lower.cv.interior isOpen_interior
      · rw [cl]
        exact fun y hy => (d.continuous h l y hy.1).mono sub
      · exact ((cj x hx.1).mono sub).congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (d.diff_negative h l y hy).fderiv.symm)
    · exact .of_notMem_closure (by rwa [d.lower.cl.closure_eq])

lemma smooth (ud : UniqueDiffOn ℝ d.D) (h : Good d.A d.K f) (l) :
    ContDiffOn ℝ ∞ (d.roll f l) d.D := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F l with
  | zero => simpa using d.continuous h l
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ud]
    exact ⟨by simp, d.Jet f l, (ih (d.good h _) _).add (ih (d.good h _) _),
      fun x _ => d.diff_roll h l x⟩

end Stage

/-! ## Local to global -/

variable [FiniteDimensional ℝ E]

def Extends (D : Set E) :=
  ∀ ⦃F : Type⦄ [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F}, ContDiffOn ℝ ∞ f D → ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f D

def Short (D : Set E) :=
  ∀ ⦃F : Type⦄ [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {K}, IsCompact K → Good D K f → ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f D

omit [FiniteDimensional ℝ E] in
lemma Extends.short {D : Set E} (h : Extends D) : Short D := by
  intro _ _ _ _ _ _ _ g; exact h g.smooth

lemma global {D : Set E} (hc : IsClosed D)
    (h : ∀ x ∈ D, ∃ t, Short t ∧ D =ᶠ[𝓝 x] t) : Extends D := by
  intro F _ _ _ f hf
  let s (x) := {a | x ∈ D → a = f x}
  have cv (x) : Convex ℝ (s x) :=
    fun _ ha _ hb a b _ _ e hx => by rw [ha hx,hb hx,← add_smul,e,one_smul]
  refine (exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
    (modelWithCornersSelf ℝ E) cv ?_).elim
      (fun g hg => ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x => hg x⟩)
  intro x
  by_cases hx : x ∈ D
  swap
  · exact ⟨_,hc.isOpen_compl.mem_nhds hx,0,contMDiffOn_const,fun _ hy hh => (hy hh).elim⟩
  obtain ⟨t,ht,eq⟩ := h x hx
  have near : ∀ᶠ y in 𝓝 x, D =ᶠ[𝓝 y] t := eventually_eventually_nhds.mpr eq
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  let b : ContDiffBump x := ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  have good : Good t (tsupport b) (fun y => b y • f y) := by
    constructor
    · intro y hy
      by_cases e : y ∈ tsupport b
      · rw [b.tsupport_eq] at e
        have sy : D =ᶠ[𝓝 y] t := sub e
        exact b.contDiff.contDiffAt.contDiffWithinAt.smul
          ((hf y (Eq.mpr sy.eq_of_nhds hy)).congr_set sy)
      · have ez : (fun z => b z • f z) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp e] with z hz
          simp [hz]
        exact (contDiffAt_const.congr_of_eventuallyEq ez).contDiffWithinAt
    · intro y _ e
      rw [image_eq_zero_of_notMem_tsupport e,zero_smul]
  obtain ⟨g,sg,eg⟩ := ht b.hasCompactSupport good
  refine ⟨{y | g y ∈ s y},?_,g,(contMDiff_iff_contDiff.mpr sg).contMDiffOn,
    fun _ hy => hy⟩
  filter_upwards [eq,b.eventuallyEq_one] with y ey by1
  intro hy
  simpa [by1] using eg (Eq.mp ey hy)

lemma Short.extends {D : Set E} (h : Short D) (hc : IsClosed D) : Extends D :=
  global hc fun _ _ => ⟨D,h,EventuallyEq.refl ..⟩

omit [FiniteDimensional ℝ E] in
lemma Solid.punch {D : Set E} (h : Solid D) {w : Wall E}
    (ha : (interior (D ∩ w.top)).Nonempty)
    (hx : ¬ D ⊆ w.top) :
    Solid (D ∩ w.top) ∧ Solid (D ∩ w.bottom) := by
  refine ⟨⟨h.cv.inter w.convex_top,h.cl.inter w.closed_top,ha⟩,
    h.cv.inter w.convex_bottom,h.cl.inter w.closed_bottom,?_⟩
  have : ¬ interior D ⊆ w.top := by
    rw [← w.closed_top.closure_subset_iff,
      h.cv.closure_interior_eq_closure_of_nonempty_interior h.solid,h.cl.closure_eq]
    exact hx
  obtain ⟨x,xd,xt⟩ := not_subset.mp this
  rw [interior_inter]
  refine ⟨x,xd,?_⟩
  exact interior_maximal
    (show w.topᶜ ⊆ w.bottom from fun y hy => show w.h y ≤ 0 from le_of_not_ge hy)
    w.closed_top.isOpen_compl xt

lemma Extends.add_wall {D : Set E} (he : Extends D) (h : Solid D) {w : Wall E}
    (ha : (interior (D ∩ w.top)).Nonempty)
    (v : E) (hv : w.u v = 1)
    (inward : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ D) :
    Extends (D ∩ w.top) := by
  by_cases hx : D ⊆ w.top
  · rw [inter_eq_self_of_subset_left hx]
    exact he
  obtain ⟨hu,hl⟩ := h.punch ha hx
  refine Short.extends ?_ hu.cl
  intro F _ _ _ f K hK good
  let d : Stage E := ⟨D,K,hK,w,v,hv,inward,hu,hl⟩
  obtain ⟨g,sg,eq⟩ := he (d.smooth (uniqueDiffOn_convex h.cv h.solid) good 0)
  exact ⟨g,sg, fun x hx => (eq hx.1).trans (d.onTop f 0 hx)⟩

def region (s : Finset (Wall E)) : Set E := {x | ∀ w ∈ s, 0 ≤ w.h x}

omit [FiniteDimensional ℝ E] in
lemma solid {s : Finset (Wall E)} (p : E) (hp : ∀ w ∈ s, 0 < w.h p) :
    Solid (region s) := by
  have set : region s = ⋂ w ∈ s, w.top := by ext; simp [region,Wall.top]
  constructor
  · rw [set]; exact convex_iInter fun _ => convex_iInter fun _ => Wall.convex_top _
  · rw [set]; exact isClosed_iInter fun _ => isClosed_iInter fun _ => Wall.closed_top _
  · exact ⟨p,mem_interior_iff_mem_nhds.mpr <|
      (eventually_all_finite s.finite_toSet).mpr fun w hw =>
        w.cont.continuousAt.eventually (eventually_ge_nhds (hp w hw))⟩

lemma extends_direction (s : Finset (Wall E)) (p a : E)
    (hp : ∀ w ∈ s, 0 < w.h p) (ha : ∀ w ∈ s, 0 < w.u a) :
    Extends (region s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show region (∅ : Finset (Wall E)) = univ by ext; simp [region]]
    intro _ _ _ _ _ h
    exact ⟨_,contDiffOn_univ.mp h, fun _ _ => rfl⟩
  | @insert w s _ ih =>
    have step : region (insert w s) = region s ∩ w.top := by
      ext; simp [region,Wall.top,and_comm]
    have all := solid p hp
    rw [step] at all ⊢
    simp only [Finset.forall_mem_insert] at hp ha
    refine Extends.add_wall (ih hp.2 ha.2) (solid p hp.2) all.solid ((w.u a)⁻¹ • a) ?_ ?_
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ha.1.ne']
    · intro x hx t ht u hu
      specialize hx u hu
      rw [Wall.h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact sub_nonneg.mpr <| (sub_nonneg.mp hx).trans (le_add_of_nonneg_right
        (mul_nonneg ht (mul_nonneg (inv_nonneg.mpr ha.1.le) (ha.2 u hu).le)))

lemma extends_region (s : Finset (Wall E)) (p : E) (hp : ∀ w ∈ s, 0 < w.h p) :
    Extends (region s) := by
  classical
  apply global (solid p hp).cl
  intro x hx
  let t := s.filter (fun w => w.h x = 0)
  have up : ∀ w ∈ t, 0 < w.u (p - x) := by
    intro w hw
    obtain ⟨hs,e⟩ := Finset.mem_filter.mp hw
    rw [map_sub, sub_eq_zero.mp e]
    exact hp w hs
  refine ⟨region t,(extends_direction t p _ (fun _ hw =>
    hp _ (Finset.mem_filter.mp hw).1) up).short,?_⟩
  have near : ∀ᶠ y in 𝓝 x, ∀ w ∈ s, w.h x ≠ 0 → 0 ≤ w.h y :=
    (eventually_all_finite s.finite_toSet).mpr fun w hw =>
      eventually_all.mpr fun e =>
        w.cont.continuousAt.eventually (eventually_ge_nhds ((hx w hw).lt_of_ne e.symm))
  filter_upwards [near] with y hy
  apply propext
  constructor
  · exact fun h w hw => h w (Finset.mem_filter.mp hw).1
  · intro h w hw
    by_cases e : w.h x = 0
    · exact h w (Finset.mem_filter.mpr ⟨hw,e⟩)
    · exact hy w hw e

end RollOut

open RollOut

variable [CompleteSpace F]

public lemma extend_patch {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f patch) :
    ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f patch := by
  classical
  let s : Finset (Wall ℂ) := {
    ⟨Complex.reCLM,0⟩, ⟨Complex.imCLM,0⟩, ⟨-(Complex.reCLM+Complex.imCLM),-1⟩}
  have D : patch = region s := by
    ext
    simp [patch,region,s,Wall.h]
  rw [D] at hf ⊢
  apply extends_region s ⟨1/3,1/3⟩ _ hf
  norm_num [s,Wall.h]

public lemma extend_Icc {a b : ℝ} {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f (Icc a b) := by
  classical
  rcases lt_or_ge a b with h|h
  · let s : Finset (Wall ℝ) := {
      ⟨.id ℝ _,a⟩,⟨-(ContinuousLinearMap.id ℝ _),-b⟩}
    have D : Icc a b = region s := by ext; simp [region,s,Wall.h]
    rw [D] at hf ⊢
    apply extends_region s ((a+b)/2) _ hf
    simp [s,Wall.h]
    constructor <;> linarith
  · exact ⟨fun _ => f a,contDiff_const,fun _ hx => congrArg f (hx.1.antisymm (hx.2.trans h))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
