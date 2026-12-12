module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSpec
public import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Deep.RZ.Place
import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt

/-!
# Connected volume fibers

Geometric connectedness at every volume, by the complex case and specialization.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence

section

variable [EtProperBaseChange.{0}]

open Et

omit [EtProperBaseChange.{0}] in
public lemma Et.connected_iff_constClass (X : Scheme.{0}) :
    ConnectedSpace X ↔ Function.Bijective (constClass X (A := ZMod 2)) := by
  refine ⟨fun _ => bijective_constClass X (ZMod 2), fun h => ?_⟩
  refine @ConnectedSpace.mk _ _ ?_ ?_
  swap
  · by_contra! hn
    apply zero_ne_one' (ZMod 2)
    apply h.injective
    rw [← lcEquiv_const, ← lcEquiv_const]
    exact congrArg _ (LocallyConstant.ext fun x => isEmptyElim x)
  · rw [preconnectedSpace_iff_clopen]
    intro s hs
    obtain ⟨a,ha⟩ := h.surjective (lcEquiv X _ (.charFn _ hs))
    rw [← lcEquiv_const] at ha
    have iff (x) : a = 1 ↔ x ∈ s := by
      rw [← LocallyConstant.charFn_eq_one (ZMod 2) x hs, ← (lcEquiv X _).injective ha]
      rfl
    by_cases he : a = 1
    · exact .inr (Set.eq_univ_of_forall fun x => (iff x).mp he)
    · exact .inl (Set.eq_empty_of_forall_notMem fun x => mt (iff x).mpr he)

public lemma EtProperBaseChange.connected_iff
    {X Y X' Y' : Scheme.{0}} {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
    [IsProper f] (sq : IsPullback j g f i)
    {y : Y} {y' : Y'} (hy : IsStrictCenter y) (hy' : IsStrictCenter y') (he : i y' = y) :
    ConnectedSpace X' ↔ ConnectedSpace X := by
  have h := qiso (A := ZMod 2) sq hy hy' he isOfFinAddOrder_of_finite 0
  rw [connected_iff_constClass, connected_iff_constClass, ← h.of_comp_iff' (constClass X)]
  rw [show (pull _ j).H 0 ∘ constClass X = constClass X' from funext (pull_constClass j)]

namespace SpecializeConnected

variable {A R : Type} [CommRing A] [CommRing R] [IsDomain R]
    {K k : Type} [Field K] [Field k]
    {X : Scheme.{0}} (f : X ⟶ Sp A) [Flat f]

omit [EtProperBaseChange.{0}] in
lemma dom (a : Sp R ⟶ Sp A) (j : R →+* K) (hj : Function.Injective j)
    (hc : ConnectedSpace ↥(pullback f (Sp.map j ≫ a))) :
    ConnectedSpace ↥(pullback f a) := by
  have : ConnectedSpace ↥(pullback (pullback.snd f a) (Sp.map j)) :=
    (pullbackLeftPullbackSndIso f a _).hom.homeomorph.connectedSpace_iff.mpr hc
  have : IsDominant (Sp.map j) := ⟨by
    refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical j).mpr ?_
    rw [(RingHom.injective_iff_ker_eq_bot j).mp hj]
    exact bot_le⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant (Sp.map j)
  let g := pullback.fst (pullback.snd f a) (Sp.map j)
  rw [connectedSpace_iff_univ, ← g.denseRange.closure_range]
  exact (isConnected_range g.continuous).closure

variable [IsAlgClosed K] [IsProper f]

lemma alg [IsAlgClosed k] (a : A →+* K) (b : A →+* k)
    (h : RingHom.ker a ≤ RingHom.ker b)
    (hc : ConnectedSpace ↥(pullback f (Sp.map a))) :
    ConnectedSpace ↥(pullback f (Sp.map b)) := by
  obtain ⟨p,hp⟩ := RZ.Place.exists_maps a b h
  let i := a.codRestrict p.dom fun x => (hp x).mem
  have := Deep.strictHenselian_val p.dom
  rw [show b = p.toHom.comp i from RingHom.ext fun x => (hp x).eval_eq.symm,
    Sp.map_comp,
    ← (pullbackLeftPullbackSndIso f _ _).hom.homeomorph.connectedSpace_iff,
    EtProperBaseChange.connected_iff (.of_hasPullback ..)
      (isStrictCenter_closedPoint _) (isStrictCenter_closedPoint _)
      (IsLocalRing.comap_closedPoint p.toHom)]
  apply dom _ _ p.dom.subtype Subtype.val_injective
  rw [← Sp.map_comp]
  exact hc

/-- Connectedness specializes for proper flat families over an affine base. -/
public theorem connected (a : A →+* K) (b : A →+* k)
    (h : RingHom.ker a ≤ RingHom.ker b)
    (hc : ConnectedSpace ↥(pullback f (Sp.map a))) :
    ConnectedSpace ↥(pullback f (Sp.map b)) := by
  apply dom _ _ (algebraMap k (AlgebraicClosure k)) (RingHom.injective _)
  rw [← Sp.map_comp]
  refine alg f a _ (h.trans ?_) hc
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]

public theorem geometricallyConnected (a : A →+* K) (ha : Function.Injective a)
    (hc : ConnectedSpace ↥(pullback f (Sp.map a))) :
    GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun k _ b => ?_⟩
  rw [← Sp.map_pre b]
  exact connected _ a _ (by rw [(RingHom.injective_iff_ker_eq_bot a).mp ha]; exact bot_le) hc

end SpecializeConnected

end

namespace Modularity.LLC

public theorem StrataSpec.VolumeGC.assemblyStep [EtProperBaseChange.{0}] [Moves] :
    StrataSpec.VolumeGC where
  gc_volume m := by
    let a : Cyclo m →ₐ[ℤ] ℂ := IsAlgClosed.lift
    let := a.toRingHom.toAlgebra
    exact SpecializeConnected.geometricallyConnected _ a.toRingHom
      (Algebra.IsAlgebraic.injective_tower_top _ (FaithfulSMul.algebraMap_injective ℤ ℂ))
      (connected_complex m ⟨_⟩)

end Modularity.LLC
end OAI.NumberTheory.Transcendence
