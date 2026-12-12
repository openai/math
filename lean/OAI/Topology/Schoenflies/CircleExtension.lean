import Mathlib.MeasureTheory.Integral.CircleIntegral
import OAI.Geometry.Manifold.AmbientIsotopy
import OAI.Geometry.Manifold.Surface
import OAI.Topology.Schoenflies.AmbientIsotopy

/-!
A smooth Jordan curve bounds a closed disk independent of the chosen straightening. A local
diffeomorphism near the curve that preserves the disk side extends to a diffeomorphism of the plane.
-/

namespace OAI.Topology.Schoenflies.CircleExtension

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Real Function Complex ComplexConjugate Manifold
noncomputable section

open OAI.Geometry.Manifold.Surface Real
abbrev unitParam : ℝ→ℂ := circleMap 0 1
lemma unitParam_eq_exp : unitParam=(fun x => ((Circle.exp x):ℂ)) := funext fun x=> by change circleMap _ _ _=_; simp [circleMap]
private lemma exists_smooth_angle {f : ℝ→ℂ} (P : MapsTo f univ (sphere (0:ℂ) 1)) (h : ContDiff ℝ ∞ f) : ∃ a:ℝ→ℝ, ContDiff ℝ ∞ a ∧ unitParam ∘ a=f := by
 let g : C(ℝ,Circle) := ⟨fun x=> ⟨f x,P (mem_univ _)⟩, h.continuous.subtype_mk _⟩
 obtain ⟨b,⟨b0,U⟩,-⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 (g 0).val.arg (Circle.exp_arg (g 0))
 have hs : ∀ x, Circle.exp (b x) = g x := congrFun U
 refine ⟨b,contDiff_iff_contDiffAt.mpr (fun x=> contMDiffAt_iff_contDiffAt.mp ?_),?_⟩
 · let H := isLocalDiffeomorph_circle_exp (b x)
   let a := H.localInverse
   have K : Geometry.Manifold.Gluing.realLine.SmoothMap circleStructure g := smooth_of_circle_coe _ _ h.contMDiff
   have V : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (a ∘ g) x := ((show ContMDiffAt circleStructure.I 𝓘(ℝ,ℝ) ∞ a (g x) from (hs x) ▸ H.localInverse_contMDiffAt).comp x (K x))
   refine V.congr_of_eventuallyEq ?_
   filter_upwards [b.continuous.continuousAt (a.open_target.mem_nhds H.localInverse_mem_target)] with t j
   change _ = a (g t); rw [←hs t]; exact (H.localInverse_left_inv j).symm
 funext x
 exact (congrFun unitParam_eq_exp (b x)).trans (congrArg ((↑):Circle→ℂ) (hs x))

lemma smooth_unitParam : ContDiff ℝ ∞ unitParam := by
 rw [unitParam_eq_exp]; exact (contMDiff_iff_contDiff).1 <| smooth_circle_inclusion.comp contMDiff_circleExp
lemma deriv_unitParam_ne_zero (t:ℝ) : deriv unitParam t≠0 := by
 dsimp [unitParam]
 rw [deriv_circleMap]; exact mul_ne_zero (circleMap_ne_center (by norm_num)) Complex.I_ne_zero

structure IsPositiveAngle (f : ℝ→ℝ) : Prop where
 smooth : ContDiff ℝ ∞ f
 add_period (x:ℝ) : f (x+1)=f x+2*π
 deriv_pos (x:ℝ) : 0<deriv f x

private lemma isPositiveAngle {a:ℝ→ℝ} (h : ContDiff ℝ ∞ a) (p : Periodic (unitParam∘a) 1)
 (c : ∀ t s:ℝ,t<s→s<t+1→unitParam (a t)≠unitParam (a s))
 (v : ∀ x, 0<deriv a x) : IsPositiveAngle a := by
 let W := strictMono_of_deriv_pos v
 refine ⟨h,fun x=>?_,v⟩
 apply le_antisymm
 · by_contra! k
   obtain ⟨y,g,r⟩ := intermediate_value_Ioo (a:=x) (b:=x+1) (by linarith) h.continuous.continuousOn (show a x+2*π ∈ Ioo (a x) (a (x+1)) from ⟨by linarith [pi_pos],k⟩)
   exact c x y g.1 g.2 (by rw [r]; exact ((periodic_circleMap 0 1) (a x)).symm)
 obtain ⟨n,r⟩ := Circle.exp_eq_exp.mp (show Circle.exp (a (x+1))=Circle.exp (a x) from Subtype.ext (Eq.trans (congrFun unitParam_eq_exp _).symm ((p x).trans (congrFun unitParam_eq_exp _))))
 · have I : (0:ℤ)< n := by
     have E : (0:ℝ)< (n:ℝ)*(2*π) := by linarith [W (show x<x+1 by linarith)]
     exact_mod_cast (pos_of_mul_pos_left E (by positivity) : (0:ℝ)< n)
   rw [r]
   have I : (1:ℝ)≤n := by exact_mod_cast (show (1:ℤ) ≤ n from I)
   nlinarith [pi_pos]

def reverseParam (f : PlaneCurve) (t:ℝ) := f (-t)

private lemma isJordanCurve_reverseParam {f} (p : IsJordanCurve f) : IsJordanCurve (reverseParam f) where
 period t := by
   have H := p.period (-(t+1)); rw [show -(t+1)+1=-t by ring] at H; exact H.symm
 cont := p.cont.comp continuous_neg
 injective_mod_period t s a b := fun h=> p.injective_mod_period _ _ (by linarith : -s < -t) (by linarith) h.symm

theorem exists_positive_angle_or_reverse {f : PlaneCurve} (h : ContDiff ℝ ∞ f) (w : ∀ t, deriv f t ≠ 0)
 (p : MapsTo f univ (sphere 0 1)) (q : IsJordanCurve f) :
 ∃ a, IsPositiveAngle a ∧ (unitParam∘a=f ∨ unitParam∘a=reverseParam f) := by
 obtain ⟨a,U,eq⟩:= exists_smooth_angle p h
 have e (x) : deriv a x ≠0 := by
   intro E
   apply w x
   rw [←eq, deriv.scomp, E]
   · simp
   · exact smooth_unitParam.differentiable (by simp) _
   · exact U.differentiable (by simp) _
 rcases lt_or_gt_of_ne (Ne.symm (e 0)) with j|j
 · have V : ∀ x, 0<deriv a x := fun x=> isPreconnected_univ.lt_of_ne (U.continuous_deriv (by simp)).continuousOn (fun x _=>e x) ⟨0,mem_univ _,j⟩ (mem_univ x)
   exact ⟨a,isPositiveAngle U (eq.symm ▸ q.period) (fun x y h j k=> (eq.symm ▸ q : IsJordanCurve (unitParam∘a)).injective_mod_period x y h j k) V,Or.inl eq⟩
 let b x := a (-x)
 have U' : ContDiff ℝ ∞ b := U.comp contDiff_neg
 have E : unitParam ∘ b=reverseParam f := congrArg (fun h : PlaneCurve=> fun x:ℝ=> h (-x)) eq
 have W : ∀ x, deriv b x = -(deriv a (-x)) := fun x=>by
   change deriv (a∘ _) x=_; rw [deriv_comp]
   · simp
   · apply U.differentiable (by simp)
   · fun_prop
 have V : ∀ x, deriv a x < 0 := fun x=> isPreconnected_univ.gt_of_ne (U.continuous_deriv (by simp)).continuousOn (fun x _=>e x) ⟨0,mem_univ _,j⟩ (mem_univ x)
 exact ⟨b,isPositiveAngle U' (E.symm ▸ (isJordanCurve_reverseParam q).period) (fun x y h j k=> (E.symm ▸ isJordanCurve_reverseParam q : IsJordanCurve (unitParam∘b)).injective_mod_period x y h j k)
   (fun x=> by rw [W]; linarith [V (-x)]), Or.inr E⟩
namespace IsPositiveAngle
variable {a b : ℝ→ℝ} (h : IsPositiveAngle a) (g : IsPositiveAngle b)

include h in
lemma regular_unitParam_comp : IsJordanCurve (unitParam∘a) ∧ ∀ x, deriv (unitParam∘a) x ≠0 := by
 have j := strictMono_of_deriv_pos h.deriv_pos
 constructor
 · refine ⟨fun t=>?_,smooth_unitParam.continuous.comp h.smooth.continuous,?_⟩
   · unfold comp; rw [h.add_period]; exact periodic_circleMap _ _ _
   intro x y e r f
   have u : |a x-a y|<2*π := by rw [abs_of_neg (sub_neg.mpr (j e))]; linarith [j r,h.add_period x]
   exact (j e).ne (eq_of_circleMap_eq (by norm_num : (1:ℝ)≠0) u f)
 intro x
 rw [deriv.scomp]
 · exact smul_ne_zero (h.deriv_pos x).ne' (deriv_unitParam_ne_zero _)
 · exact smooth_unitParam.differentiable (by simp) _
 exact h.smooth.differentiable (by simp) _

private def interpolateAngle (t : ℝ) (a b : ℝ→ℝ) := fun x=> Real.smoothTransition t * b x + (1-Real.smoothTransition t) * a x

include h g
private lemma interpolate (t:ℝ) : IsPositiveAngle (interpolateAngle t a b) where
 smooth := (contDiff_const.mul g.smooth).add (contDiff_const.mul h.smooth)
 add_period x := by unfold interpolateAngle; rw [h.add_period,g.add_period]; ring
 deriv_pos x := by
   let v := Real.smoothTransition t
   have R : v≤1 := Real.smoothTransition.le_one t
   have L : 0 ≤ v := Real.smoothTransition.nonneg t
   change 0< deriv (fun x=> v * b x + (1-v)*a x) x
   have e := h.deriv_pos x; have q := g.deriv_pos x
   rw [deriv_fun_add,deriv_const_mul _ (g.smooth.differentiable (by simp) _),deriv_const_mul _ (h.smooth.differentiable (by simp) _)]
   · rcases L.eq_or_lt with m|m
     · rw [←m]; simpa using e
     exact add_pos_of_pos_of_nonneg (mul_pos m q) (mul_nonneg (sub_nonneg.mpr R) e.le)
   exacts [((g.smooth.differentiable (by simp) _).const_mul _), ((h.smooth.differentiable (by simp) _).const_mul _)]

theorem exists_diffeomorph (U : Set ℂ) (v : sphere (0:ℂ) 1 ⊆ interior U) :
 ∃ A:PlaneDiffeomorph, IsotopicToIdIn A U ∧ ∀ x, A (unitParam (a x))=unitParam (b x) := by
 let Γ (x:ℝ×ℝ) := unitParam (interpolateAngle x.1 a b x.2)
 have D : IsRegularFamily Γ := fun t=> (interpolate h g t).regular_unitParam_comp
 have V : ContDiff ℝ ∞ Γ := smooth_unitParam.comp
   (((Real.smoothTransition.contDiff.comp contDiff_fst).mul (g.smooth.comp contDiff_snd)).add
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul (h.smooth.comp contDiff_snd)))
 obtain ⟨m,M,F⟩:= ambientIsotopicIn D V (U:=U) (J:=unitIntervalSet) isPreconnected_Icc
   (fun x _=> v (circleMap_mem_sphere _ zero_le_one _)) 0 1 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
 exact ⟨m,M,fun x=> by simpa [Γ,interpolateAngle] using F x⟩
end IsPositiveAngle

def standardAngle : ℝ → ℝ := fun t=>2*π*t
def standardCircle := unitParam ∘ standardAngle
theorem isPositiveAngle_standard : IsPositiveAngle standardAngle := ⟨contDiff_const.mul contDiff_id,fun _=>by unfold standardAngle; ring, fun y=> by unfold standardAngle; rw [deriv_const_mul _ differentiableAt_id, deriv_id'']; positivity⟩
lemma deriv_standardCircle_ne_zero : ∀ x, deriv standardCircle x≠0 := isPositiveAngle_standard.regular_unitParam_comp.2
lemma isJordanCurve_standardCircle : IsJordanCurve standardCircle := isPositiveAngle_standard.regular_unitParam_comp.1
lemma smooth_standardCircle : ContDiff ℝ ∞ standardCircle := smooth_unitParam.comp isPositiveAngle_standard.smooth
lemma range_standardCircle : range standardCircle=sphere (0:ℂ) 1 := by
 unfold standardCircle; rw [range_comp]
 have H : range standardAngle=univ := eq_univ_iff_forall.mpr (fun x=> ⟨x/(2*π), by unfold standardAngle; field_simp⟩)
 simp [H,unitParam,image_univ,range_circleMap]

theorem exists_circle_reparametrization {g : PlaneCurve} (S : ContDiff ℝ ∞ g) (p : MapsTo g univ (sphere (0:ℂ) 1))
 (d : ∀ t, deriv g t≠0) (v : IsJordanCurve g) (U : Set ℂ) (W : sphere (0:ℂ) 1 ⊆ interior U) :
    ∃ A: PlaneDiffeomorph, IsotopicToIdIn A U ∧ (A∘ standardCircle=g ∨ A ∘ standardCircle = reverseParam g) := by
 obtain ⟨a,q,r⟩ := exists_positive_angle_or_reverse S d p v
 obtain ⟨A,m,h⟩ := isPositiveAngle_standard.exists_diffeomorph q _ W
 exact ⟨A,m,(funext h : ⇑A ∘ standardCircle = unitParam ∘ a).symm ▸ r⟩

end

end OAI.Topology.Schoenflies.CircleExtension

/-! Relative planar Schoenflies on metric ball. -/

namespace OAI.Topology.Schoenflies.CircleExtension

open Function Set Filter _root_.Topology TopologicalSpace Manifold Metric
open scoped ContDiff _root_.Topology NNReal Manifold
noncomputable section

open OAI.Geometry.Skein OAI.Geometry.Manifold.AmbientIsotopy
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isOpen_image {f : E→E} {S : Set E} (h : IsOpen S)
 (p : ∀ x∈S, IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x) : IsOpen (f '' S) := by
 refine isOpen_iff_mem_nhds.mpr ?_
 rintro y ⟨x,a,rfl⟩
 have U : IsLocalHomeomorphOn f S := IsLocalDiffeomorphOn.isLocalHomeomorphOn (show IsLocalDiffeomorphOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f S from fun u => p u.val u.prop)
 rw [← U.map_nhds_eq a]; exact image_mem_map (h.mem_nhds a)

omit [FiniteDimensional ℝ E] in
lemma exists_chart {f : E→E} {S : Set E} (h : IsOpen S)
 (p : ∀ x∈S, IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x) (u : InjOn f S) :
    ∃ g : Geometry.Manifold.SmoothPartialEquiv E E E E, g.source=S ∧ (g : E→E)=f := by
 classical
 let e := u.toPartialEquiv f S
 have t : e.target=f '' S := rfl
 have Z := isOpen_image h p
 have R : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target := fun y r=> by
   let x := e.symm y
   have B : x ∈ S := e.map_target r
   let L := p x B
   have K : f x=y := e.right_inv r
   apply ContMDiffAt.contMDiffWithinAt
   refine (show ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L.localInverse y from K ▸ L.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
   have O : (L.localInverse : E→E) y=x := K ▸ L.localInverse_left_inv L.localInverse_mem_target
   filter_upwards [Z.mem_nhds r, L.localInverse_open_source.mem_nhds (K ▸ L.localInverse_mem_source),
      (show L.localInverse ⁻¹' S ∈ 𝓝 y from K ▸ L.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (h.mem_nhds (show L.localInverse (f x) ∈ S from by rw [K,O]; exact B)))] with z ez vz uz
   exact u (e.map_target ez) uz ((show f (e.symm z)=z from e.right_inv ez).trans (L.localInverse_right_inv vz).symm)
 let g : Geometry.Manifold.SmoothPartialEquiv E E E E := ⟨e,h,Z,fun x hx=> (p x hx).contMDiffAt.contMDiffWithinAt, R⟩
 exact ⟨g,rfl,rfl⟩

variable {f : ℝ × E → E} {J : Set ℝ} {K : Set E}
private abbrev graphFamily (f : ℝ × E→ E) (p : ℝ × E) := (p.1, f p)
/-- If all members are immersive on K and globally injective there, extend after thickening
uniformly. No properness of each f t away from K. -/
def IsRegularOn (f : ℝ × E→ E) (U : Set (ℝ × E)) := ∀ p ∈ U,
  (∀ᶠ s in 𝓝 p, ContDiffAt ℝ ∞ f s) ∧
  Injective (fderiv ℝ (fun x => f (p.1,x)) p.2)

omit [FiniteDimensional ℝ E] in
private lemma injective_fderiv_graphFamily {r : ℝ × E} (p : ContDiffAt ℝ ∞ f r) (h : Injective (fderiv ℝ (fun x => f (r.1,x)) r.2)) :
 Injective (fderiv ℝ (graphFamily f) r) := by
 let D := fderiv ℝ f r
 let L := fderiv ℝ (graphFamily f) r
 let R := fderiv ℝ (fun x => f (r.1,x)) r.2
 have j := (p.differentiableAt (by simp))
 have κ : L=(ContinuousLinearMap.fst ..).prod D := by rw [show L=fderiv ℝ (graphFamily f) r from rfl]; erw [DifferentiableAt.fderiv_prodMk differentiableAt_fst j,fderiv_fst]
 have RJ (v : E) : R v=D (0,v) := by
   have E : R=D.comp (ContinuousLinearMap.inr ..) := by
     have y := (HasFDerivAt.comp r.2 j.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜:=ℝ) r.1 r.2))
     exact y.fderiv
   rw [E]; rfl

 have z (x) (p : L x=0) : x=0 := by
   have G : x.1=0 := congrArg Prod.fst (κ ▸ p)
   have d : R x.2=0 := (RJ x.2).trans (by
     have H : ((0:ℝ),x.2)=x := Prod.ext G.symm rfl
     rw [H]; exact congrArg Prod.snd (κ ▸ p))
   exact Prod.ext G (h (d.trans (map_zero R).symm))
 exact fun a b e=> sub_eq_zero.mp (z (a-b) ((map_sub L ..).trans (sub_eq_zero.mpr e)))

omit [FiniteDimensional ℝ E] in
private lemma injective_fderiv_slice {r : ℝ × E} (p : ContDiffAt ℝ ∞ f r) (h : Injective (fderiv ℝ (graphFamily f) r)) :
 Injective (fderiv ℝ (fun x => f (r.1,x)) r.2) := by
 let D := fderiv ℝ f r
 let L := fderiv ℝ (graphFamily f) r
 let R := fderiv ℝ (fun x => f (r.1,x)) r.2
 have j := (p.differentiableAt (by simp))
 have κ : L=(ContinuousLinearMap.fst ..).prod D := by rw [show L=fderiv ℝ (graphFamily f) r from rfl]; erw [DifferentiableAt.fderiv_prodMk differentiableAt_fst j,fderiv_fst]
 have RJ (v : E) : R v=D (0,v) := DFunLike.congr_fun (show R=D.comp (ContinuousLinearMap.inr ..) from
   (HasFDerivAt.comp r.2 j.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜:=ℝ) r.1 r.2)).fderiv) v
 intro u v e
 suffices I : D (0,u)=D (0,v) from congrArg Prod.snd (h (show L (0,u)=L (0,v) from κ.symm ▸ Prod.ext rfl I))
 exact (RJ u).symm.trans (e.trans (RJ v))
private lemma isInvertible_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : E →L[ℝ] E) (h : Function.Injective L) : L.IsInvertible := by
 exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨h,LinearMap.surjective_of_injective h⟩).toContinuousLinearEquiv, rfl⟩
private lemma eventually_injective_fderiv {r : ℝ × E} (η : ∀ᶠ s in 𝓝 r, ContDiffAt ℝ ∞ f s) (v : Injective (fderiv ℝ (graphFamily f) r)) :
   ∀ᶠ s in 𝓝 r, Injective (fderiv ℝ (graphFamily f) s) := by
 obtain ⟨d,e⟩ := isInvertible_of_injective _ v
 have H : ∀ᶠ s in 𝓝 r, (fderiv ℝ (graphFamily f) s).IsInvertible := by
   apply ((contDiffAt_fst.prodMk (mem_of_mem_nhds η) : ContDiffAt ℝ ∞ (graphFamily f) r).continuousAt_fderiv (by simp)).eventually
   rw [←e]; exact d.nhds
 filter_upwards [H] with s h; obtain ⟨l,q⟩:=h; rw [←q]; exact l.injective

lemma exists_regular_neighborhood (JH : IsCompact J) (KX : IsCompact K) (h : IsRegularOn f (J ×ˢ K))
 (inj : ∀ t∈J, InjOn (fun x=> f (t,x)) K) :
   ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ IsRegularOn f (J ×ˢ V) ∧ (∀ t∈J, InjOn (fun x=> f (t,x)) V) := by
 have U (x : ℝ × E) (k : x ∈ J ×ˢ K) : IsLocalDiffeomorphAt 𝓘(ℝ,ℝ×E) 𝓘(ℝ,ℝ×E) ∞ (graphFamily f) x := by
   have W := h x k; obtain ⟨w,v⟩:=W
   exact Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_fderiv (w.mono (fun x t=> contDiffAt_fst.prodMk t)) (isInvertible_of_injective _ (injective_fderiv_graphFamily (mem_of_mem_nhds w) v))
 have V : InjOn (graphFamily f) (J ×ˢ K) := by
   rintro ⟨t,x⟩ p ⟨s,y⟩ q e
   obtain rfl : t=s := congrArg Prod.fst e
   exact Prod.ext rfl (inj t p.1 p.2 q.2 (congrArg Prod.snd e))
 obtain ⟨W,S,w⟩ := V.exists_mem_nhdsSet (JH.prod KX)
    (fun x k=> (U x k).contMDiffAt.continuousAt) (fun x k=> by
       obtain ⟨R,C,i⟩ := U x k
       exact ⟨ R.source,R.open_source.mem_nhds C, Geometry.Manifold.PartialDiffeomorph.injOn_source R |>.congr i.symm⟩)
 obtain ⟨y,b,j,m⟩:=mem_nhdsSet_iff_exists.mp S
 let C : Set (ℝ × E) := {x | ContDiffAt ℝ ∞ f x}
 let D : Set (ℝ × E) := {x | Injective (fderiv ℝ (graphFamily f) x)}
 have M : J ×ˢ K ⊆ interior (y ∩ (C ∩ D)) := fun x q=> by
    have Q := h x q
    exact mem_interior_iff_mem_nhds.2 (Filter.inter_mem (b.mem_nhds (j q)) (inter_mem Q.1 (eventually_injective_fderiv Q.1 (injective_fderiv_graphFamily (mem_of_mem_nhds Q.1) Q.2))))
 obtain ⟨T,V,t,v,S,p,z⟩:= generalized_tube_lemma JH KX isOpen_interior M
 refine ⟨V,v,p,fun x I=> ⟨mem_of_superset (isOpen_interior.mem_nhds (z (Set.prod_mono S (show V ⊆ V from Set.Subset.refl _) I))) (fun x q=> (interior_subset q).2.1),?_⟩,?_⟩
 · have C := interior_subset (z (Set.prod_mono S (show V ⊆ V from Set.Subset.refl _) I))
   exact injective_fderiv_slice C.2.1 C.2.2
 rintro t h x k y K E; exact congrArg Prod.snd (w (m (interior_subset (z (Set.mk_mem_prod (S h) k))).1) (m (interior_subset (z (Set.mk_mem_prod (S h) K))).1) (Prod.ext rfl E))
open OAI.Geometry.Skein.SeparatingCut

theorem extend_family (H : IsRegularOn f ((Set.Icc (0:ℝ) 1) ×ˢ K)) (w : ∀ t∈Icc (0:ℝ) 1, InjOn (fun x=> f (t,x)) K)
  (u : IsCompact K) {W : Set E} (v : IsOpen W) (m : MapsTo f ((Icc (0:ℝ) 1) ×ˢ K) W) :
    ∃ g : E ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E, CompactlyIsotopic g W ∧ ∀ x∈K, g ∘ (fun x=> f (0,x)) =ᶠ[𝓝 x] fun x=> f (1,x) := by
 obtain ⟨V,z,q,U,p⟩ := exists_regular_neighborhood isCompact_Icc u H w
 let c : ℝ→ℝ := Real.smoothTransition
 have C (t) : c t ∈ Icc (0:ℝ) 1 := transition_mem t
 have C0 : c 0=0 := by simp [c]
 have C1 : c 1=1 := by simp [c]
 have xx (t : ℝ) : ∃ g : Geometry.Manifold.SmoothPartialEquiv E E E E, g.source=V ∧ (g:E→E)= fun x=> f (c t,x) := by
   refine exists_chart z (fun x k=>?_) (p _ (C t))
   let s : ℝ×E := (c t,x)
   obtain ⟨w,u⟩:= U s ⟨C t,k⟩
   exact Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_fderiv ((show ContinuousAt (fun x=> (c t,x)) x from by fun_prop).eventually w |>.mono (fun y g=>g.comp y (contDiffAt_const.prodMk contDiffAt_id))) (isInvertible_of_injective _ u)
 choose g i e using xx
 have R : ChartFamily g V := {
   isOpen := z
   subset_source := fun t=> le_of_eq (i t).symm
   smooth := fun t x hx=> by
     rw [show (fun p:ℝ×E => g p.1 p.2)=fun p : ℝ×E=> f (c p.1,p.2) from funext (fun u=> congrFun (e u.1) u.2)]
     exact (show ContDiffAt ℝ ∞ f (c t,x) from mem_of_mem_nhds (U (c t,x) ⟨C _,hx⟩).1).contMDiffAt.comp (t,x) ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd).contMDiffAt
 }
 obtain ⟨a,k,V⟩:= R.isotopicNear (K:=K) u q (W:=W) (fun t=> by rintro _ ⟨x,w,rfl⟩; rw [e t]; exact m ⟨C _,w⟩) v 0 1
 exact ⟨a,k,fun x m=>by simpa [e,C0,C1] using (V x m)⟩

end

end OAI.Topology.Schoenflies.CircleExtension

/-!
## Compact germ normalization around boundary sphere

Maps fixing rim pointwise.
-/

namespace OAI.Topology.Schoenflies.CircleExtension

open Function Set Filter _root_.Topology TopologicalSpace Manifold Metric Real
open scoped ContDiff _root_.Topology NNReal Manifold
open scoped RealInnerProductSpace
noncomputable section

open OAI.Geometry.Skein OAI.Geometry.Manifold.AmbientIsotopy
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E→E}
local notation "𝕊" => sphere (0:E) 1

-- Arc derivative any tangent.
omit [FiniteDimensional ℝ E] in
lemma fderiv_tangent (u : EqOn f id 𝕊) {x : E} (a : x∈𝕊) (p : DifferentiableAt ℝ f x) (y:E) (h : ⟪x,y⟫=0) :
 fderiv ℝ f x y=y := by
 have H := mem_sphere_zero_iff_norm.mp a
 let c (t:ℝ) := x+t • y
 have c0 : c 0=x := by simp [c]
 have J : HasDerivAt c y 0  := by
   exact (zero_add y) ▸ (show HasDerivAt c (0+y) 0 from ((hasDerivAt_const (𝕜:=ℝ) 0 x).add (by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y) : HasDerivAt (fun t:ℝ=>t • y) y 0)))
 have K : HasDerivAt (fun t=> ‖c t‖) 0 0 := by
   have A0 : ‖c 0‖^2 ≠ 0 := by simp [c0,H]
   simpa [norm_nonneg,c0,h] using J.norm_sq.sqrt A0
 let k (t:ℝ) := ‖c t‖⁻¹ • c t
 have e : k 0=x := by simp [k,c0,H]
 have t : HasDerivAt k y 0 := by
   have q : HasDerivAt _ _ _ := (K.inv (by simp [c0,H])).smul J
   change HasDerivAt k _ _ at q
   simpa [c0,H] using q
 have g : f ∘ k =ᶠ[𝓝 0] k := by
   have q : ∀ᶠ v in 𝓝 0, 0 < ‖c v‖ := (J.continuousAt.norm (isOpen_Ioi.mem_nhds (show 0 < ‖c 0‖ from by rw [c0,H]; norm_num)))
   · filter_upwards [q] with z hz
     exact u (mem_sphere_zero_iff_norm.mpr (by unfold k; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']))
 calc
 _ = deriv (f∘k) 0 := ((show HasDerivAt (f ∘ k) (fderiv ℝ f x y) 0 from (show HasFDerivAt f (fderiv ℝ f x) (k 0) from (by rw [e]; exact p.hasFDerivAt)).comp_hasDerivAt _ t).deriv).symm
 _ = deriv k 0 := EventuallyEq.deriv_eq g
 _ = _ := t.deriv

-- Positive condition derived from radial on left. Use right slope by `(1 - t)•x`.
omit [FiniteDimensional ℝ E] in
lemma radial_derivative_pos (u : EqOn f id 𝕊) {x : E} (a : x∈𝕊) (p : DifferentiableAt ℝ f x)
 (i : Injective (fderiv ℝ f x))
 (q : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖f ((1-t) • x)‖ ≤ 1) : 0 < ⟪x,fderiv ℝ f x x⟫ := by
 have f0 : f x=x:= u a
 let c (t:ℝ) := (1-t) • x
 have e : c 0=x := by simp [c]
 have h : HasDerivAt c (-x) 0 := by simpa [c] using (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ))).smul_const x)
 let F := fderiv ℝ f x
 have k : HasDerivAt (f∘c) (-F x) 0 := by
   rw [←map_neg]; exact (show HasFDerivAt f F (c 0) from e.symm ▸ p.hasFDerivAt).comp_hasDerivAt _ h
 have R (t:ℝ) : True := trivial
 let w (t:ℝ) := ‖f (c t)‖^2
 have K : HasDerivAt w (-(2*⟪x,F x⟫)) 0 := by
   simpa [comp_def,e,f0,w] using k.norm_sq
 have J := mem_sphere_zero_iff_norm.mp a
 have b : w 0=1 := by simp [w,e,f0,J]
 have ℓ : -(2*⟪x,F x⟫) ≤ 0 := by
   apply le_of_tendsto_of_tendsto (K.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)) tendsto_const_nhds
   filter_upwards [q, self_mem_nhdsWithin] with t ht i
   change slope w (0:ℝ) t ≤ 0
   rw [slope_def_field,b]
   refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (sub_nonneg.mpr (le_of_lt (show 0<t from i)))
   dsimp only [w]; nlinarith [norm_nonneg (f (c t)), (show ‖f (c t)‖ ≤ 1 from ht)]
 have L : 0 ≤ ⟪x,F x⟫ := by linarith
 refine lt_of_le_of_ne L fun hh=> ?_
 have E := fderiv_tangent u a p (F x) hh.symm
 have t : F x=x := i E
 rw [t,real_inner_self_eq_norm_sq,J] at hh
 linarith

-- Rank coordinate preserving.
omit [FiniteDimensional ℝ E] in
private lemma kernel_trivial {t : ℝ} (x v:E) (f : E→L[ℝ] E)
 (a : ‖x‖=1) (u : 0< ⟪x,f x⟫) (y : ∀ z:E,⟪x,z⟫=0→f z=z) (w : t∈Icc 0 1)
 (e : t • f v + (1-t)• v=0) : v=0 := by
 have J : ⟪x,v⟫=0 := by
   have K : ⟪x,v-⟪x,v⟫•x⟫=0 := by rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,a]; simp
   have T := congrArg (fun z:E => ⟪x,z⟫) (y _ K); rw [K,map_sub,map_smul,inner_sub_right,inner_smul_right] at T
   have V : ⟪x,t • f v+(1-t)•v⟫=0:= by rw [e]; simp
   rw [inner_add_right,inner_smul_right,inner_smul_right] at V
   change _ * _ + _ * _=0 at V
   have g : t*⟪x,f x⟫+(1-t)>0:= by
     by_cases h : t=0
     · rw [h]; norm_num
     exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne w.1 (Ne.symm h)) u) (sub_nonneg.mpr w.2)
   apply (mul_eq_zero.mp (show (t*⟪x,f x⟫+(1-t))*⟪x,v⟫=0 from ?_)).resolve_left g.ne'
   rw [sub_eq_zero] at T
   rw [T] at V; rw [add_mul,mul_assoc,mul_comm ⟪x,f x⟫ _]; exact V
 rw [y _ J, ←add_smul, show t+(1-t)=1 by ring,one_smul] at e
 exact e

private def interpolateId (f : E→E) (p : ℝ× E) := p.1 • f p.2 + (1-p.1) • p.2

variable {U : Set E}
include E

theorem exists_extension_fixing_sphere (a : ∀ x∈𝕊, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (u : EqOn f id 𝕊)
 (b : ∀ x∈𝕊, 0<⟪x,fderiv ℝ f x x⟫) (k : IsOpen U) (m : 𝕊 ⊆ U) :
    ∃ g : E ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E, CompactlyIsotopic g U ∧ ∀ x∈𝕊, ↑g =ᶠ[𝓝 x] f := by
 have W (x:E) (t:ℝ) (h : x∈𝕊) : interpolateId f (t,x)=x := by
   unfold interpolateId; dsimp only
   rw [show f x=x from u h,←add_smul]; rw [show t+(1-t)=1 by ring,one_smul]
 have p : IsRegularOn (interpolateId f) (Icc (0:ℝ) 1 ×ˢ 𝕊) := fun ⟨t,x⟩ ⟨T,X⟩ => by
   have R:= a x X; have v := b x X; have A := mem_sphere_zero_iff_norm.mp X
   constructor
   · filter_upwards [continuousAt_snd.eventually R] with y h
     exact (contDiffAt_fst.smul ((show ContDiffAt ℝ ∞ f y.2 from h).comp y contDiffAt_snd)).add ((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd)
   let L := t • fderiv ℝ f x + (1-t) • ContinuousLinearMap.id ℝ E
   have d : DifferentiableAt ℝ f x := (show ContDiffAt ℝ ∞ f x from mem_of_mem_nhds R).differentiableAt (by simp)
   rw [show fderiv ℝ (fun z => interpolateId f (t,z)) x=L from ((d.hasFDerivAt.const_smul t).add ((hasFDerivAt_id x).const_smul (1-t))).fderiv]
   have g (y) (k : L y=0) : y=0 := kernel_trivial x y _ A v (fderiv_tangent u X d) T k
   exact fun r s p=> sub_eq_zero.mp (g (r-s) ((map_sub L r s).trans (sub_eq_zero.mpr p)))
 obtain ⟨g,z,t⟩ := extend_family p (fun t w x h y m k=> Eq.trans (W x t h).symm (k.trans (W y t m))) (isCompact_sphere ..) k (by rintro ⟨t,x⟩ ⟨w,h⟩; exact (W x t h).symm ▸ m h)
 exact ⟨g,z,fun x i=> by simpa [comp_def,interpolateId] using t x i⟩

end

end OAI.Topology.Schoenflies.CircleExtension

namespace OAI.Topology.Schoenflies.CircleExtension

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Real Function Complex ComplexConjugate Manifold
noncomputable section

open OAI.Geometry.Manifold.Surface Real OAI.Geometry.Skein OAI.Geometry.Manifold.AmbientIsotopy OAI.Geometry.Manifold.PartialDiffeomorph

abbrev unitCircle := sphere (0:ℂ) 1
abbrev unitDisk := Metric.closedBall (0:ℂ) 1
variable {A : Set ℂ} {f : ℂ→ℂ}

lemma mapsTo_unitDisk {e : ℂ ≃ₜ ℂ} (p : MapsTo e unitCircle unitCircle) : MapsTo e unitDisk unitDisk := by
 obtain ⟨x,hx,j⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn (nonempty_closedBall.mpr zero_le_one) (continuous_norm.comp e.continuous).continuousOn
 intro y h
 apply mem_closedBall_zero_iff.mpr
 have M : x∈ unitCircle := by
   by_contra v
   let r := ‖e x‖
   have u := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) (mt mem_sphere_zero_iff_norm.mpr v)
   let Q := e '' Metric.ball (0:ℂ) 1
   have g : e x ∈ Q := mem_image_of_mem _ (mem_ball_zero_iff.mpr u)
   have vu : e x ∈ interior (Metric.closedBall (0:ℂ) r) := by
      refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((e.isOpenMap _ isOpen_ball).mem_nhds g) ?_)
      rintro _ ⟨y,T,rfl⟩; exact mem_closedBall_zero_iff.mpr (j (Metric.ball_subset_closedBall T))
   rw [interior_closedBall'] at vu; exact lt_irrefl _ (mem_ball_zero_iff.mp vu)
 exact (show ‖e y‖≤ ‖e x‖ from j h).trans (mem_sphere_zero_iff_norm.mp (p M)).le

private lemma exists_diffeomorph_on_circle (g : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ) (a : unitCircle ⊆ g.source)
 (h : g '' unitCircle = unitCircle) : ∃ d: PlaneDiffeomorph, EqOn d g unitCircle := by
 let z : PlaneCurve := ⇑g ∘ standardCircle
 have P (x) : standardCircle x∈unitCircle := (show Set.range standardCircle ⊆ unitCircle from range_standardCircle.le) (mem_range_self _)
 have U : MapsTo z univ unitCircle := fun x _=> h ▸ mem_image_of_mem _ (P x)
 have k (x : ℂ) (u : x∈unitCircle) : ContDiffAt ℝ ∞ g x := (g.contMDiffAt (a u)).contDiffAt
 have j : ContDiff ℝ ∞ z := contDiff_iff_contDiffAt.mpr fun x=> (k _ (P x)).comp x smooth_standardCircle.contDiffAt
 have E : ∀ x, deriv z x≠0 := fun x q => deriv_standardCircle_ne_zero x ?_
 · obtain ⟨D,s,e|e⟩:= exists_circle_reparametrization j U E (⟨fun t=> congrArg g (isJordanCurve_standardCircle.period t), j.continuous, fun x y p q U=> isJordanCurve_standardCircle.injective_mod_period x y p q (g.injOn_source (a (P x)) (a (P y)) U) ⟩) univ (by simp)
   case inl =>
    refine ⟨D,fun x hx=>?_⟩
    obtain ⟨t,rfl⟩ := (show unitCircle⊆ range standardCircle from range_standardCircle.ge) hx
    exact congrFun e t
   case inr =>
    refine ⟨Complex.conjCLE.toDiffeomorph.trans D,fun x hx=>?_⟩
    obtain ⟨t,rfl⟩ := (show unitCircle⊆ range standardCircle from range_standardCircle.ge) hx
    have K : (conj (standardCircle t))=standardCircle (-t) := by
      unfold standardCircle; dsimp only [Function.comp_apply]; rw [show conj _= _ from conj_circleMap_zero _ _, show -(standardAngle t) = standardAngle (-t) from by unfold standardAngle; ring]
    have L : D (standardCircle (-t))=z t := by change (D ∘ standardCircle) (-t)=_; rw [e]; simp [reverseParam]
    exact (congrArg D K).trans L
 let e := g.symm
 let r := standardCircle x
 have hp := a (P x)
 have H : standardCircle=ᶠ[𝓝 x] e ∘ z := (smooth_standardCircle.continuous.continuousAt.eventually (g.symm_comp_eventuallyEq_id hp)).mono (fun y h=>Eq.symm (show _ from h))
 · have d : deriv standardCircle x = deriv (e ∘ z) x := EventuallyEq.deriv_eq H
   rw [d, ((e.contMDiffAt (g.mem_target hp)).contDiffAt.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt x (show HasDerivAt z (deriv z x) x from (j.differentiable (by simp) x).hasDerivAt)).deriv,q, map_zero]

private theorem exists_diffeomorph_near_points {g : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ} (a : unitCircle ⊆ g.source) (h : g '' unitCircle=unitCircle)
 (G : ∀ x∈unitCircle,∀ᶠ t in 𝓝[>] (0:ℝ), ‖g ((1-t) • x)‖≤1) :
 ∃ f : PlaneDiffeomorph, ∀ x∈unitCircle, (f:ℂ→ℂ)=ᶠ[𝓝 x] g := by
 obtain ⟨A,k⟩ := exists_diffeomorph_on_circle g a h
 have E : A '' unitCircle=unitCircle := (k.image_eq).trans h
 have F : MapsTo A.symm unitDisk unitDisk := by
   apply mapsTo_unitDisk (e:=A.symm.toHomeomorph)
   intro x hx; obtain ⟨z,H,w⟩:= E ▸ hx
   change A.symm x∈unitCircle; rw [← w, A.symm_apply_apply]; exact H
 let m := g.trans A.symm.toPartialDiffeomorph
 have S : unitCircle ⊆ m.source := fun x u=> ⟨a u,trivial⟩
 have C : EqOn m id unitCircle := fun x u=> (show A.symm (g x)=x from (congrArg A.symm (k u).symm).trans (A.symm_apply_apply _))
 have V (x : ℂ) (r : x∈unitCircle) : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ m z := Eventually.mono (m.open_source.mem_nhds (S r) : ∀ᶠ y in 𝓝 x,y ∈ m.source) (fun y h => (m.contMDiffAt h).contDiffAt)
 obtain ⟨f,T,u⟩ := exists_extension_fixing_sphere V C (fun x r=> by
   apply radial_derivative_pos C r ((m.mdifferentiableAt (by simp) (S r)).differentiableAt)
   · rw [← mfderiv_eq_fderiv]; exact (m.tangentIso (S r)).injective
   exact (G _ r).mono (fun y h=> mem_closedBall_zero_iff.mp (F (mem_closedBall_zero_iff.mpr h)))) isOpen_univ (subset_univ _)
 exact ⟨f.trans A, fun x H=> by
     filter_upwards [u x H] with y hy
     exact (congrArg A hy).trans (A.apply_symm_apply _)
   ⟩

theorem exists_diffeomorph_near_circle {g : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ} (a : unitCircle ⊆ g.source) (h : g '' unitCircle=unitCircle)
 (G : ∀ᶠ x in 𝓝ˢ unitCircle, ‖x‖<1 → ‖g x‖≤1) :
 ∃ f : PlaneDiffeomorph, (f:ℂ→ℂ)=ᶠ[𝓝ˢ unitCircle] g := by
 obtain ⟨f,v⟩:= exists_diffeomorph_near_points a h (fun x u=> by
   have C : Tendsto (fun t:ℝ=> (1-t) • x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
     have V := (show Continuous (fun t:ℝ => (1-t) • x) by fun_prop).continuousAt (x:= (0:ℝ))
     exact (show Tendsto (fun t:ℝ => (1-t) • x) (𝓝 0) (𝓝 x) by simpa [ContinuousAt] using V).mono_left nhdsWithin_le_nhds
   filter_upwards [C.eventually ((mem_nhdsSet_iff_forall.mp G) x u), nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)), self_mem_nhdsWithin] with t k W Q
   apply k; rw [norm_smul,mem_sphere_zero_iff_norm.mp u,Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt W)),mul_one]
   linarith [show 0<(t:ℝ) from Q])
 exact ⟨f,mem_nhdsSet_iff_forall.mpr v⟩

end

end OAI.Topology.Schoenflies.CircleExtension

namespace OAI.Topology.Schoenflies.CircleExtension

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Real Function Complex ComplexConjugate Manifold
noncomputable section

open OAI.Geometry.Manifold.Surface Real OAI.Geometry.Skein OAI.Geometry.Manifold.AmbientIsotopy OAI.Geometry.Manifold.PartialDiffeomorph
variable {f : Set ℂ}

def IsSmoothJordanLoop (A : Set ℂ) := ∃ (g : ℝ→ℂ), IsJordanCurve g ∧ ContDiff ℝ ∞ g ∧ (∀ t, deriv g t≠0) ∧ range g=A

def Straightens (A : Set ℂ) (g : PlaneDiffeomorph) := g '' A=unitCircle
lemma IsSmoothJordanLoop.exists_straightening {X} (d : IsSmoothJordanLoop X) : ∃ A, Straightens X A := by
 obtain ⟨g,v,j,u,rfl⟩:=d; obtain ⟨m,-,H⟩:= schoenflies _ v j u; exact ⟨m,H⟩

/-- Closed region. Unique even independent of chosen lens. -/
def enclosedDisk (A : Set ℂ) := {x | ∀ p : PlaneDiffeomorph, Straightens A p → ‖p x‖≤1}

private lemma mem_enclosedDisk {X} (p : PlaneDiffeomorph) (e : Straightens X p) {x} (h : ‖p x‖ ≤ 1) : x∈ enclosedDisk X := fun u k=> by
 have H : MapsTo (p.symm.trans u) unitCircle unitCircle := by
   intro y b
   obtain ⟨z,v,w⟩ := e ▸ b
   change u (p.symm y)∈ unitCircle; rw [← w,p.symm_apply_apply]
   exact k ▸ (mem_image_of_mem u v)
 exact mem_closedBall_zero_iff.mp ((p.symm_apply_apply x) ▸
   (mapsTo_unitDisk (e:=(p.symm.trans u).toHomeomorph) H (mem_closedBall_zero_iff.mpr h)))

lemma mem_enclosedDisk_iff {X} (p : PlaneDiffeomorph) (e : Straightens X p) (x) : x∈ enclosedDisk X ↔ ‖p x‖ ≤1 := ⟨fun h=> h p e, mem_enclosedDisk p e⟩

theorem exists_diffeomorph_near_loop {X Y : Set ℂ} (d : IsSmoothJordanLoop X) (j : IsSmoothJordanLoop Y)
 (P : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ) (p : X ⊆ P.source) (q : P '' X = Y)
 (v : ∀ᶠ x in 𝓝ˢ X, x∈ enclosedDisk X → P x∈enclosedDisk Y) :
 ∃ Q : PlaneDiffeomorph, (Q:ℂ→ℂ) =ᶠ[𝓝ˢ X] P := by
 obtain ⟨a,h⟩:= d.exists_straightening; obtain ⟨b,k⟩:=j.exists_straightening
 let t : Geometry.Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ := (a.symm.toPartialDiffeomorph.trans P).trans b.toPartialDiffeomorph
 have H (x) : t x=b (P (a.symm x)) := rfl
 have I : unitCircle ⊆ t.source := by
   intro z H
   obtain ⟨x,m,rfl⟩:= h ▸ H
   exact ⟨⟨mem_univ _,by change a.symm (a x) ∈ P.source; rw [a.symm_apply_apply]; exact p m⟩,mem_univ _⟩
 have L : t '' unitCircle=unitCircle := by
   ext x; constructor
   · rintro ⟨y,V,rfl⟩; obtain ⟨z,L,rfl⟩:= h ▸ V
     rw [H,a.symm_apply_apply]
     exact k ▸ mem_image_of_mem _ (q ▸ mem_image_of_mem _ L)
   intro B
   obtain ⟨u,g,rfl⟩:= k ▸ B
   obtain ⟨x,u,rfl⟩:= q ▸ g
   exact ⟨a x, h ▸ mem_image_of_mem _ u, by rw [H,a.symm_apply_apply]⟩
 have G : ∀ᶠ x in 𝓝ˢ unitCircle, ‖x‖<1 → ‖t x‖≤1 := by
   apply mem_nhdsSet_iff_forall.mpr; intro y x
   obtain ⟨u,C,rfl⟩:=h ▸ x
   filter_upwards [a.symm.continuous.continuousAt.eventually (p:= fun y => y∈ enclosedDisk X → P y∈enclosedDisk Y) (show (∀ᶠ y in 𝓝 (a.symm (a u)), y∈ enclosedDisk X → P y∈enclosedDisk Y) from a.symm_apply_apply u |>.symm ▸ (mem_nhdsSet_iff_forall.mp v u C))] with z Z
   rw [H]; exact fun y=> (mem_enclosedDisk_iff b k _).mp (Z ((mem_enclosedDisk_iff a h _).mpr (by rw [a.apply_symm_apply]; exact y.le)))
 obtain ⟨z,V⟩ := exists_diffeomorph_near_circle I L G
 refine ⟨a.trans (z.trans b.symm), mem_nhdsSet_iff_forall.mpr fun x d=>?_⟩
 filter_upwards [a.continuous.continuousAt.eventually (show (z:ℂ→ℂ)=ᶠ[𝓝 (a x)] t from mem_nhdsSet_iff_forall.mp V _ (h ▸ mem_image_of_mem _ d))] with y k
 change b.symm (z (a y))=_; rw [k,H,a.symm_apply_apply,b.symm_apply_apply]

lemma mapsTo_enclosedDisk {X Y : Set ℂ} (Q : PlaneDiffeomorph) (w : Q '' X=Y) : MapsTo Q (enclosedDisk X) (enclosedDisk Y) := by
 intro x L R p
 exact L (Q.trans R) (show Straightens X (Q.trans R) from by change (R∘Q) '' X=_; rw [image_comp _ _ _,w]; exact p)

end

end OAI.Topology.Schoenflies.CircleExtension
