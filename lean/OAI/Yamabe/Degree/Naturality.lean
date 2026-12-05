module

public import OAI.Yamabe.Degree.Transfer
public import OAI.Yamabe.Gauge.DeterminantMap
import OAI.Yamabe.Degree.SheetPersistence
import OAI.Yamabe.Degree.PerturbationLift
import OAI.Yamabe.Degree.Deformation
import OAI.Yamabe.Degree.FamilyContinuity
import OAI.Yamabe.Degree.PathInvariance
import OAI.Yamabe.Degree.CokernelSpanning
import OAI.Yamabe.Degree.TransversePaths
import OAI.Yamabe.Gauge.ActionOperations
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.Gauge.Slice
import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation

namespace OAI

/-!
# Assembly of degree naturality
-/

set_option autoImplicit false

public noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G H X Y X' Y' : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

variable (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y) (K : Set X)
    (a' : AffineAction H X') (b' : SmoothRepresentation H Y') (f' : X' → Y') (K' : Set X')
    (ρ : G →G H) (F : X → X') (A : X → Y →L[ℝ] Y') (d : ℕ)

open Yamabe.Fredholm
variable {a b f K a' b' f' K' ρ F A d}

open Naturality Function

omit [CompleteSpace X] [CompleteSpace X'] in
private theorem gauge_rule : GaugeRule a a' ρ := by
  intro φ h x hx ξ
  refine ⟨ρ.dLie ξ, ?_⟩
  let F := fun η => φ (a.act (Lie.exp G η) x)
  have hl : HasFDerivAt F (fderiv ℝ φ x ∘L a.velocity x) 0 :=
    HasFDerivAt.comp 0 (by simpa using hx.hasFDerivAt) (a.hasFDerivAt_velocity x)
  have hr : HasFDerivAt F (a'.velocity (φ x) ∘L ρ.dLie) 0 := by
    have : F = (fun η => a'.act (Lie.exp H η) (φ x)) ∘ ρ.dLie :=
      funext fun η => by rw [show F η = _ from h (Lie.exp G η) x, ρ.map_exp]; rfl
    rw [this]
    exact HasFDerivAt.comp 0 (by simpa using a'.hasFDerivAt_velocity (φ x)) ρ.dLie.hasFDerivAt
  exact DFunLike.congr_fun (hr.unique hl) ξ

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
theorem intertwines_at {x : X}
    (he : ∀ g z, F (a.act g z) = a'.act (ρ g) (F z))
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' (F x))
    (hF : DifferentiableAt ℝ F x) (hA : DifferentiableAt ℝ A x)
    (hc : ∀ᶠ z in 𝓝 x, f' (F z) = A z (f z)) (hx : f x = 0) :
    OperatorPair.Intertwines (linearization a f x) (linearization a' f' (F x)) (fderiv ℝ F x) (A x) := by
  exact intertwine gauge_rule he hf hf' hF hA hc hx

variable {i j : ℤ}

theorem exists_aligned (hf : FredholmEquation a b f i) (hf' : FredholmEquation a' b' f' j)
    (hF : Continuous F)
    (u : ∀ x, (linearization a f x).Orientation →ₛ (linearization a' f' (F x)).Orientation)
    (hc : ∀ {o}, ContinuousOrientation a f o → ∀ x,
      PairOrientationLimit (𝓝 x) (fun z => linearization a' f' (F z)) (fun z => u z (o z))
        (linearization a' f' (F x)) (u x (o x))) :
    ∃ o o', ContinuousOrientation a f o ∧ ContinuousOrientation a' f' o' ∧ ∀ x, u x (o x) = o' (F x) := by
  obtain ⟨o,ho⟩ := hf.exists_orient
  obtain ⟨o',ho',he⟩ := hf'.exists_orient_eq (F 0) (u 0 (o 0))
  refine ⟨o,o',ho,ho',?_⟩
  have h : OperatorPair.orientationBundle.ContinuousSection (linearization a' f' ∘ F) (fun x => u x (o x)) := hc ho
  have h' : OperatorPair.orientationBundle.ContinuousSection (linearization a' f') o' := ho'
  exact congrFun (h.eq (i := 0) (h'.comp hF) he.symm)

theorem matches_of_continuous (hf : FredholmEquation a b f i)
    (hf' : FredholmEquation a' b' f' j) (hF : Continuous F)
    (u : ∀ x, (linearization a f x).Orientation →ₛ (linearization a' f' (F x)).Orientation)
    (hc : ∀ {o}, ContinuousOrientation a f o → ∀ x,
      PairOrientationLimit (𝓝 x) (fun z => linearization a' f' (F z)) (fun z => u z (o z))
        (linearization a' f' (F x)) (u x (o x)))
    (he : ∀ x ∈ K, OperatorPair.quasiTransport (linearization a f x) (linearization a' f' (F x)) (fderiv ℝ F x) (A x) = u x) :
    ∃ o o', ContinuousOrientation a f o ∧ ContinuousOrientation a' f' o' ∧ Matches a f K a' f' F A o o' := by
  obtain ⟨o,o',ho,ho',heq⟩ := exists_aligned hf hf' hF u hc
  exact ⟨o,o',ho,ho',fun x hx => by rw [he x hx]; exact heq x⟩

omit [CompleteSpace X] in
private theorem gauge_lim {x B} (s : a.Slice x B) : Tendsto s.gauge (𝓝 x) (𝓝 1) := by
  have e : s.gauge x = 1 := s.local_iff.self_of_nhds.mpr (by simp)
  rw [← e]
  exact s.smooth.continuousOn.continuousAt (s.isOpen.mem_nhds s.mem)

omit [CompleteSpace X] in
private theorem geometry_good (ha : a.Regular) : Geometry a where
  t2 := by have := ha.metrizableSpace; infer_instance
  orbit_smooth x := (smooth_iff.mp (a.smooth_act.comp (((Lie.smooth_exp G).comp smooth_fst).prodMk smooth_snd))).contDiffAt
  orbit_zero := by simp [orbit]
  project x hx := by
    obtain ⟨B,⟨s⟩⟩ := ha.has_slice hx
    refine ⟨B,s.proj,fun ξ => DFunLike.congr_fun s.left ξ,?_,?_⟩
    · have h := (a.continuous_act.tendsto ((1 : G)⁻¹,x)).comp ((gauge_lim s).inv.prodMk_nhds tendsto_id)
      rw [inv_one, a.one_act] at h
      exact h
    · filter_upwards [s.isOpen.mem_nhds s.mem] with y hy
      exact ⟨(a.q_act _ _).symm, sub_eq_zero.mp ((map_sub B _ _).symm.trans (s.aligned hy))⟩
  transport x hx := by
    obtain ⟨B,⟨s⟩⟩ := ha.has_slice hx
    let d : X × X → G := fun z => s.gauge z.1 * (s.gauge z.2)⁻¹
    have h : Tendsto d (𝓝 (x,x)) (𝓝 1) := by
      simpa using ((gauge_lim s).comp (continuous_fst.tendsto (x,x))).mul
        ((gauge_lim s).comp (continuous_snd.tendsto (x,x))).inv
    refine ⟨Lie.log G ∘ d, (Lie.tendsto_log G).comp h, ?_⟩
    filter_upwards [h.eventually (Lie.exp_log_ee G),
      continuousAt_snd (s.isOpen.mem_nhds s.mem)] with z hz hy e
    obtain ⟨g,hg⟩ := a.q_eq_q.mp e.symm
    have : d z = g := by simp [d, ← hg, s.gauge_act _ hy]
    rw [orbit, comp_apply, hz, this, hg]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem solver {o : OrientationField a f} {o' : OrientationField a' f'}
    (h : Transfer a b f K a' b' f' K' ρ F A d)
    (hf : OrientedEquation a b f K o) (hf' : OrientedEquation a' b' f' K' o') :
    ∃ r, Solver a b K a' b' f' ρ F A r := by
  let v := b'.pull ρ
  let w := b.prod (a'.toSmoothRepresentation.pull ρ)
  let vw : SmoothRepresentation G (Y' →L[ℝ] Y × X') := ⟨v.lin.arrowGL w.lin⟩
  have hvw (g R z) : vw.lin g R (v.lin g z) = w.lin g (R z) := by simp [vw]
  let J := fun x => (linearization a' f' (F x)).cokernelCone (A x)
  have eqv : ∀ g x y, J (a.act g x) (w.lin g y) = v.lin g (J x y) := by
    intro g x y
    simp only [J, v, w, OperatorPair.cokernelCone_apply, h.equiv, SmoothRepresentation.prod_lin_apply,
      SmoothRepresentation.pull_lin, h.equiv_op, (hf'.equiv.iso (ρ g) (F x)).eqn, map_sub]
  have smooth : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ J z := by
    intro x hx
    filter_upwards [h.smooth x hx, h.smooth_op x hx,
      (h.smooth x hx).self_of_nhds.continuousAt.eventually (hf'.sound _ (h.maps hx))]
      with z h1 h2 h3
    have hd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ f' (F z)) z :=
      (h3.sm.fderiv_right (by simp)).comp z h1
    have : J = fun z => A z ∘L .fst ℝ Y X' - fderiv ℝ f' (F z) ∘L .snd ℝ Y X' := by
      funext y
      apply ContinuousLinearMap.ext
      intro u
      unfold J
      rw [OperatorPair.cokernelCone_apply]
      rfl
    rw [this]
    exact (h2.clm_comp contDiffAt_const).sub (hd.clm_comp contDiffAt_const)
  refine (smooth_inverse eqv smooth hf.compact ?_ ?_).imp fun r h => ⟨h.1,h.2.1,h.2.2⟩
  · intro x hx
    obtain ⟨R,hR⟩ := (h.quasi x hx).rightInverse_cokernelCone (hf'.soundAt (h.maps hx)).fredholm
    obtain ⟨r,hr,he,hx',-⟩ := Transversality.exists_column hf.aGood vw (hf.free x hx) R
    exact ⟨r,hr,fun g z y => by rw [he g z]; exact hvw .., by rw [hx']; exact hR⟩
  · intro x hx U hU hs
    obtain ⟨φ,h1,h2,h3,-,h4⟩ := Transversality.exists_bump hf.aGood (hf.free x hx) hU hs
    exact ⟨φ,h1,h2,h3,h4⟩

private theorem finite_rule : FiniteRule a b := fun hv hr => hv.finite hr

private theorem extend {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {l : P → X → Y} {o : OrientationField a (l 0)}
    (hv : OrientedEquation a b (l 0) K o) (he : ∀ p, Equivariant a b (l p))
    (hs : ∀ x ∈ K, ∀ᶠ z in 𝓝 (0,x), ContDiffAt ℝ ∞ (uncurry l) z) :
    ∃ k : P → Set X, ∃ u : ∀ p, OrientationField a (l p),
      k 0 = K ∧ u 0 = o ∧ ∀ᶠ p in 𝓝 0, OrientedFamilyAt a b l k u p := by
  obtain ⟨k,hk,m⟩ := hv.deform (Eventually.of_forall he)
    (fun x hx => (hs x hx).mono fun _ => SmoothFamilyAt.of_contDiffAt)
  exact ⟨k,_,hk,reorient_self o,m⟩

private theorem conclude {o : OrientationField a f} {o' : OrientationField a' f'}
    (h : Transfer a b f K a' b' f' K' ρ F A d)
    (hf : OrientedEquation a b f K o) (hf' : OrientedEquation a' b' f' K' o')
    (hm : Matches a f K a' f' F A o o')
    (ga : Geometry a) (ga' : Geometry a')
    (sv : ∃ r, Solver a b K a' b' f' ρ F A r) :
    degree a b f K o = d * degree a' b' f' K' o' := by
  obtain ⟨r,hr⟩ := sv
  obtain ⟨n,g,rfl,eg,sg,sj⟩ := hf'.exists_joint
  obtain ⟨l,m,rfl,rfl,el,em,sl,sm,hc⟩ := lift_correction h hf hr eg sg
  obtain ⟨k,u,rfl,rfl,fam⟩ := extend hf el sl
  obtain ⟨k',u',rfl,rfl,fam'⟩ := extend hf' eg sg
  have hp : Perturbs a b l k u a' b' g k' u' ρ m A d :=
    ⟨fam,fam',h,hm,em,sm,hc,
      fun x hx => (sl x hx).self_of_nhds,
      fun x hx => (sg x hx).self_of_nhds⟩
  apply hp.conclude ga ga' gauge_rule finite_rule finite_rule
  have := Transversality.residual_neBot (0 : Fin n → ℝ)
  exact (family_transverse fam' sg sj).frequently.filter_mono inf_le_left

/-- Naturality of signed Fredholm degree. -/
theorem Transfer.degree_eq {o : OrientationField a f} {o' : OrientationField a' f'}
    (h : Transfer a b f K a' b' f' K' ρ F A d)
    (hf : OrientedEquation a b f K o) (hf' : OrientedEquation a' b' f' K' o')
    (hm : Matches a f K a' f' F A o o') :
    degree a b f K o = d * degree a' b' f' K' o' := by
  exact conclude h hf hf' hm (geometry_good hf.aGood) (geometry_good hf'.aGood)
    (solver h hf hf')

/-- Absolute version for global orientation comparison. It suffices that some
pair of global orientations match. -/
theorem Transfer.absoluteDegree_eq
    (h : Transfer a b f K a' b' f' K' ρ F A d)
    (hf : FredholmEquation a b f 0) (hf' : FredholmEquation a' b' f' 0)
    (ho : Orientable a b f) (ho' : Orientable a' b' f')
    (hk : IsolatedLocus a f K) (hk' : IsolatedLocus a' f' K')
    (hm : ∃ o o', ContinuousOrientation a f o ∧ ContinuousOrientation a' f' o' ∧
      Matches a f K a' f' F A o o') :
    absoluteDegree a b f K = d * absoluteDegree a' b' f' K' := by
  obtain ⟨o,o',hc,hc',m⟩ := hm
  rw [hf.absoluteDegree_eq ho hk hc, hf'.absoluteDegree_eq ho' hk' hc',
    h.degree_eq (hf.valid ho hc hk) (hf'.valid ho' hc' hk') m,
    Int.natAbs_mul, Int.natAbs_natCast]

end Yamabe.Degree

end

end OAI
