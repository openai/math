module
public import OAI.Yamabe.Degree.EquationIsomorphism
import OAI.Yamabe.Degree.AffineInverse
import OAI.Yamabe.Manifolds.Lie.Adjoint
import OAI.Yamabe.Gauge.Conjugation
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.Naturality

namespace OAI

/-!
Strict isomorphisms. The positivity statement follows by moving a continuous
orientation across the isomorphism and checking the `InvariantOrientation` square; then
absolute degree transport follows from degree naturality.
-/
set_option autoImplicit false

noncomputable section
open Set Filter Function
open scoped Topology

namespace Yamabe.Degree
open Gauge Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {G' X' Y' : Type}
  [Group G'] [TopologicalSpace G'] [Space G'] [LieGroup G']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

open ChangeOfVariables

variable
  {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y}
  {a' : AffineAction G' X'} {b' : SmoothRepresentation G' Y'} {f' : X' → Y'}
  {i : ℤ} {K : Set X} {K' : Set X'}
  (e : EquationIso a b f a' b' f')

namespace EquationIso

private def inverse : EquationIso a' b' f' a b f where
  groupHom := e.inverseHom
  inverseHom := e.groupHom
  left_inv := e.right_inv
  right_inv := e.left_inv
  domainEquiv := e.domainEquiv.symm
  targetEquiv := e.targetEquiv.symm
  map_action g' x' := by
    apply e.domainEquiv.injective
    rw [e.domainEquiv.apply_symm_apply, e.map_action, e.right_inv, e.domainEquiv.apply_symm_apply]
  map_representation g' y' := by
    apply e.targetEquiv.injective
    rw [e.targetEquiv.apply_symm_apply, e.map_representation, e.right_inv, e.targetEquiv.apply_symm_apply]
  map_f x' := by
    apply e.targetEquiv.injective
    rw [e.targetEquiv.apply_symm_apply, e.map_f, e.domainEquiv.apply_symm_apply]

include e

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] [LieGroup G'] [CompleteSpace X'] [CompleteSpace
    Y'] in
private lemma isolatedLocus (h : ∀ x, x ∈ K ↔ e.domainEquiv x ∈ K')
    (hK : IsolatedLocus a f K) : IsolatedLocus a' f' K' where
  stable := by
    intro g' x' hx'
    obtain ⟨g, rfl⟩ := e.right_inv.surjective g'
    obtain ⟨x, rfl⟩ := e.domainEquiv.surjective x'
    rw [← e.map_action]
    exact (h _).mp (hK.stable g ((h x).mpr hx'))
  zero := by
    intro x' hx'
    obtain ⟨x, rfl⟩ := e.domainEquiv.surjective x'
    rw [← e.map_f, hK.zero x ((h x).mpr hx'), map_zero]
  free := by
    intro x' hx' g' hg'
    obtain ⟨g, rfl⟩ := e.right_inv.surjective g'
    obtain ⟨x, rfl⟩ := e.domainEquiv.surjective x'
    rw [← e.map_action] at hg'
    rw [hK.free x ((h x).mpr hx') (e.domainEquiv.injective hg'), map_one]
  compact := by
    let q : a.OrbitSpace → a'.OrbitSpace := Quotient.lift (a'.orbitProjection ∘ e.domainEquiv) (by
      rintro x _ ⟨g, rfl⟩
      exact a'.q_eq_q.mpr ⟨e.groupHom g, (e.map_action g x).symm⟩)
    have hq : Continuous q :=
      (a.isOpenMap_q.isQuotientMap a.continuous_q a.surjective_q).continuous_iff.mpr
        (a'.continuous_q.comp e.domainEquiv.continuous)
    have he : K' = e.domainEquiv '' K := by
      rw [show K = e.domainEquiv ⁻¹' K' from Set.ext h,
        image_preimage_eq K' e.domainEquiv.surjective]
    rw [he, ← image_comp, show a'.orbitProjection ∘ e.domainEquiv = q ∘ a.orbitProjection from rfl, image_comp]
    exact hK.compact.image hq
  isolated := by
    intro x' hx'
    have hx : e.domainEquiv.symm x' ∈ K := (h _).mpr (by simpa using hx')
    filter_upwards [e.domainEquiv.symm.continuous.continuousAt.eventually (hK.isolated _ hx)] with y' hy hy'
    obtain ⟨y, rfl⟩ := e.domainEquiv.surjective y'
    rw [e.domainEquiv.symm_apply_apply] at hy
    exact (h _).mp (hy (e.targetEquiv.injective (by rw [e.map_f, map_zero, hy'])))

private def linearPart : X ≃L[ℝ] X' := ChangeOfVariables.linearPart e.domainEquiv

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] [LieGroup G'] [CompleteSpace X'] [CompleteSpace
    Y'] in
private lemma linearPart_action (g : G) (x : X) : e.linearPart (a.lin g x) = a'.lin
    (e.groupHom g) (e.linearPart x) := by
  unfold linearPart
  rw [show a.lin g x = a.act g x - a.act g 0 by simp [AffineAction.act],
      linearPart_sub, e.map_action, e.map_action]
  unfold AffineAction.act
  rw [add_sub_add_right_eq_sub, ← map_sub, ← linearPart_sub, sub_zero]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
private lemma dlie_left : LeftInverse e.inverseHom.dLie e.groupHom.dLie := by
  have hl : e.inverseHom.comp e.groupHom = SmoothGroupHom.id G := by ext g; exact e.left_inv g
  have he := congrArg SmoothGroupHom.dLie hl
  rw [SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_id] at he
  exact fun z => DFunLike.congr_fun he z

private def groupEquiv : Lie G ≃L[ℝ] Lie G' :=
  ContinuousLinearEquiv.equivOfInverse _ _ e.dlie_left e.inverse.dlie_left

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
private lemma pairIso' {x : X} {x' : X'} (h : e.domainEquiv x = x') :
    OperatorPair.Iso (linearization a f x) (linearization a' f' x') e.linearPart e.targetEquiv e.groupEquiv := by
  subst x'
  refine ⟨?_, fun v => (fderiv_square e.domainEquiv e.targetEquiv.toContinuousAffineEquiv e.map_f x v).symm⟩
  intro u
  have hsq : ∀ v, e.domainEquiv (a.act (Lie.exp G v) x) =
      a'.act (Lie.exp G' (e.groupEquiv v)) (e.domainEquiv x) := by
    intro v
    rw [e.map_action, e.groupHom.map_exp]
    rfl
  have hd := fderiv_square (f := fun v => a.act (Lie.exp G v) x)
    (f' := fun v => a'.act (Lie.exp G' v) (e.domainEquiv x))
    e.groupEquiv.toContinuousAffineEquiv e.domainEquiv hsq 0 u
  rw [show e.groupEquiv.toContinuousAffineEquiv 0 = 0 from map_zero e.groupEquiv] at hd
  exact hd.symm

private lemma isGlobal (ha' : a'.Regular) (hb' : b'.CompactDerivative)
    (hf : FredholmEquation a b f i) :
    FredholmEquation a' b' f' i where
  aGood := ha'
  bGood := hb'
  equiv := by
    intro g' x'
    obtain ⟨g, rfl⟩ := e.right_inv.surjective g'
    obtain ⟨x, rfl⟩ := e.domainEquiv.surjective x'
    rw [← e.map_action, ← e.map_f, ← e.map_f, hf.equiv, e.map_representation]
  sm := by
    rw [show f' = e.targetEquiv ∘ f ∘ e.domainEquiv.symm from funext fun y => by
      rw [comp_apply, comp_apply, e.map_f, e.domainEquiv.apply_symm_apply]]
    exact e.targetEquiv.contDiff.comp (hf.sm.comp (contDiff_affineEquiv _))
  fredholm x' := (e.pairIso' (e.domainEquiv.apply_symm_apply x')).isFredholm_iff.mp (hf.fredholm _)
  index x' := by
    rw [← (e.pairIso' (e.domainEquiv.apply_symm_apply x')).index_eq (hf.fredholm _)]
    exact hf.index _

private def move (o : OrientationField a f) : OrientationField a' f' := fun x' =>
  OperatorPair.isoTransport (linearization a f (e.domainEquiv.symm x')) (linearization a' f' x') e.linearPart e.targetEquiv e.groupEquiv (o (e.domainEquiv.symm x'))

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
private lemma move_eq (o : OrientationField a f) {x : X} {x' : X'} (h : e.domainEquiv x = x') :
    OperatorPair.isoTransport (linearization a f x) (linearization a' f' x') e.linearPart e.targetEquiv e.groupEquiv (o x) = e.move o x' := by
  rw [show x = e.domainEquiv.symm x' from by rw [←h, e.domainEquiv.symm_apply_apply]]
  rfl

private lemma continuous_move
    {o : OrientationField a f} (ho : ContinuousOrientation a f o) :
    ContinuousOrientation a' f' (e.move o) := by
  intro x'
  exact PairOrientationLimit.imap
    (xs := fun _ => e.linearPart) (ys := fun _ => e.targetEquiv) (gs := fun _ => e.groupEquiv)
    ((ho (e.domainEquiv.symm x')).comp e.domainEquiv.symm.continuous.continuousAt)
    (e.pairIso' (e.domainEquiv.apply_symm_apply x'))
    (Eventually.of_forall fun x => e.pairIso' (e.domainEquiv.apply_symm_apply x))
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

private lemma positive (hf : FredholmEquation a b f i) (hf' : FredholmEquation a' b' f' i)
    (g : G) (hg : PreservesOrientation a b f g) :
    PreservesOrientation a' b' f' (e.groupHom g) := by
  obtain ⟨o, ho⟩ := hf.exists_orient
  let x : X := 0
  rw [hf'.positive_iff (e.continuous_move ho) (e.domainEquiv x)]
  unfold InvariantOrientation
  rw [← e.move_eq o (x := x) rfl, ← e.move_eq o (e.map_action g x), ← hg o ho x]
  rw [← (e.pairIso' rfl).isoTransport_trans (hf'.equiv.iso _ _) (hf.fredholm x),
    ← (hf.equiv.iso _ _).isoTransport_trans (e.pairIso' (e.map_action g x)) (hf.fredholm x)]
  rw [show (a.lin g).trans e.linearPart = e.linearPart.trans (a'.lin (e.groupHom g)) from
        ContinuousLinearEquiv.ext (funext (e.linearPart_action g)),
      show (b.lin g).trans e.targetEquiv = e.targetEquiv.trans (b'.lin (e.groupHom g)) from
        ContinuousLinearEquiv.ext (funext (e.map_representation g)),
      show (Lie.Ad G g).trans e.groupEquiv = e.groupEquiv.trans (Lie.Ad G' (e.groupHom g)) from
        ContinuousLinearEquiv.ext (funext (e.groupHom.dLie_Ad g))]

end EquationIso

namespace EquationIso
include e

public theorem global_iff (ha : a.Regular) (ha' : a'.Regular) (hb : b.CompactDerivative)
    (hb' : b'.CompactDerivative) :
    FredholmEquation a b f i ↔ FredholmEquation a' b' f' i :=
  ⟨e.isGlobal ha' hb', e.inverse.isGlobal ha hb⟩

public theorem positive_iff (hf : FredholmEquation a b f i) (hf' : FredholmEquation a' b' f' i)
    (g : G) :
    PreservesOrientation a b f g ↔ PreservesOrientation a' b' f' (e.groupHom g) := by
  refine ⟨e.positive hf hf' g, fun h => ?_⟩
  have k : PreservesOrientation a b f (e.inverseHom (e.groupHom g)) := e.inverse.positive hf' hf _ h
  rwa [e.left_inv] at k

public theorem orientable_iff (hf : FredholmEquation a b f i) (hf' : FredholmEquation a' b' f' i) :
    Orientable a b f ↔ Orientable a' b' f' := by
  constructor
  · intro h g'
    obtain ⟨g, rfl⟩ := e.right_inv.surjective g'
    exact (positive_iff e hf hf' g).mp (h g)
  · exact fun h g => (positive_iff e hf hf' g).mpr (h _)

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] [LieGroup G'] [CompleteSpace X'] [CompleteSpace
    Y'] in
public theorem isolatedLocus_iff (h : ∀ x, x ∈ K ↔ e.domainEquiv x ∈ K') :
    IsolatedLocus a f K ↔ IsolatedLocus a' f' K' := by
  refine ⟨e.isolatedLocus h, e.inverse.isolatedLocus ?_⟩
  intro x'
  change _ ↔ e.domainEquiv.symm x' ∈ K
  rw [h, e.domainEquiv.apply_symm_apply]

public theorem absoluteDegree_eq (hf : FredholmEquation a b f 0) (hf' : FredholmEquation a' b' f' 0)
    (ho : Orientable a b f) (hK : IsolatedLocus a f K)
    (h : ∀ x, x ∈ K ↔ e.domainEquiv x ∈ K') :
    absoluteDegree a b f K = absoluteDegree a' b' f' K' := by
  obtain ⟨o, hc⟩ := hf.exists_orient
  have ho' := (orientable_iff e hf hf').mp ho
  have hK' := (isolatedLocus_iff e h).mp hK
  have hc' := e.continuous_move hc
  have hv := hf.valid ho hc hK
  let A : X → Y →L[ℝ] Y' := fun _ => e.targetEquiv
  have hd (x : X) : fderiv ℝ e.domainEquiv x = e.linearPart :=
    (hasFDerivAt_linearPart e.domainEquiv x).fderiv
  have ht : Transfer a b f K a' b' f' K' e.groupHom e.domainEquiv A 1 :=
    { equiv := e.map_action
      equiv_op g _ v := e.map_representation g v
      smooth _ _ := Eventually.of_forall fun _ => (contDiff_affineEquiv _).contDiffAt
      smooth_op _ _ := Eventually.of_forall fun _ => contDiffAt_const
      comm _ _ := Eventually.of_forall fun x => (e.map_f x).symm
      quasi x _ := by
        rw [hd]
        exact (e.pairIso' rfl).quasi
      maps := fun ⦃x⦄ => (h x).mp
      covers := by
        apply covers_one
        · intro x _ z _ he
          obtain ⟨g', hg'⟩ := a'.q_eq_q.mp he
          obtain ⟨g, rfl⟩ := e.right_inv.surjective g'
          exact a.q_eq_q.mpr ⟨g, e.domainEquiv.injective ((e.map_action g x).trans hg')⟩
        · intro y hy
          obtain ⟨x, rfl⟩ := e.domainEquiv.surjective y
          exact ⟨x, (h _).mpr hy, rfl⟩ }
  have hm : Matches a f K a' f' e.domainEquiv A o (e.move o) := by
    intro x hx
    dsimp only [A]
    rw [hd, (e.pairIso' rfl).quasiTransport_eq_isoTransport (hv.linearization_free hx)]
    exact e.move_eq o rfl
  simpa only [one_mul] using ht.absoluteDegree_eq hf hf' ho ho' hK hK' ⟨_, _, hc, hc', hm⟩

end EquationIso
end Yamabe.Degree

end
end OAI
