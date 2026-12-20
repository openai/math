module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Amplification
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights

import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Components
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Weil purity

Degree-descended over ℚ using count invariance under automorphisms.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

attribute [local instance] FrobeniusProfile.finite

variable {k : Type} [Field k]

private lemma slice (X : SchFT k) [Smooth X.π] :
    ∃ (I : Type) (_ : Fintype I) (U : I → SchFT k) (u : ∀ i, U i ⟶ X),
      CycleClass.Partition (fun i => (u i).hom) ∧
      ∀ i, ∃ d, SmoothOfRelativeDimension d (U i).π := by
  let I := Set.range X.π.rdim
  let O (i : I) : X.X.Opens :=
    ⟨_,X.π.isLocallyConstant_rdim {i.val}⟩
  refine ⟨I,X.π.isLocallyConstant_rdim.range_finite.fintype,_, fun i => X.openImm (O i),
    ⟨fun i => inferInstance, fun x => ?_⟩, fun i => ⟨i.val, ?_⟩⟩
  · simp only [SFT.openImm_hom, Scheme.Opens.range_ι]
    exact ⟨⟨_,x,rfl⟩,rfl,fun _ h => Subtype.ext (Eq.symm h)⟩
  rw [← (X.openImm (O i)).over]
  exact Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun y => by
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]; exact y.property⟩

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {X : SchFT k}

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma slice_frob (hx : SP X) {f : X ⟶ X} (hf : IsFrob p n f) :
    ∃ (I : Type) (_ : Fintype I) (U : I → SchFT k) (u : ∀ i, U i ⟶ X),
      CycleClass.Partition (fun i => (u i).hom) ∧
      ∀ i, ∃ d g, Face (U i) d ∧ IsFrob p n g ∧ g ≫ u i = u i ≫ f := by
  obtain ⟨K,_,_,_,pw,σ,Y,c,cf⟩ := hf
  have : Smooth Y.π :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := @AlgebraicGeometry.Surjective ⊓ @Flat ⊓ @QuasiCompact) c.pb.flip
      ⟨⟨⟨Function.surjective_to_subsingleton _⟩, inferInstance⟩, inferInstance⟩ hx.1
  obtain ⟨I,_,V,v,part,pure⟩ := slice Y
  let U i := (V i).baseChange σ
  let a (i) : Cart σ (U i) (V i) := (V i).cart σ
  let u (i) := (a i).liftMap c (v i)
  have cu (i) : (a i).Comm c (u i) (v i) := Cart.comm_liftMap ..
  have pu : CycleClass.Partition (fun i => (u i).hom) :=
    part.baseChange _ _ _ (fun i => (cu i).pb)
  refine ⟨I,inferInstance,U,u,pu, fun i => ?_⟩
  obtain ⟨d,hd⟩ := pure i
  have cg := (a i).comm_liftMap (a i) (ffFrob (V i) pw)
  refine ⟨d,_,⟨hx.piece u pu i, MorphismProperty.of_isPullback
    (P := @SmoothOfRelativeDimension d) (a i).pb hd⟩,
    (isFrob_ffFrob _ _).cart cg, (cg.comp (cu i)).unique ?_⟩
  rw [← ffFrob_naturality]; exact (cu i).comp cf

variable {E : Type} [Field E] [CharZero E]
  (H : Coh.{u} k E) [∀ σ : E →+* ℂ, FrobeniusProfile (H.extend σ)] (σ : E →+* ℂ)

omit [CharZero E] in
lemma spec_conj [IsProjective X.π] (hx : SP X)
    (f : X ⟶ X) (i : ℤ) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    mapAtoms τ (specCycle ((H.extend σ).pull f i)) =
      specCycle ((H.extend (τ.toRingEquiv.toRingHom.comp σ)).pull f i) := by
  have : Module.Finite E (H.g X i) :=
    (bc_finite_iff ((H.extIncl σ SP).isBC hx i)).mpr inferInstance
  have eq (s : E →+* ℂ) : (H.pull f i).charpoly.map s = ((H.extend s).pull f i).charpoly :=
    bc_charpoly ((H.extIncl s SP).isBC hx i) ((H.extIncl s SP).pull hx hx f i)
  rw [specCycle,specCycle,← eq (_root_.RingHom.comp _ σ),← Polynomial.map_map,
    eq σ,rootCycle_map (IsAlgClosed.splits _)]
  rfl

variable [IsAlgClosed k] [FFAlg k] [CharP k p]
  [Geometry] [FixedPointThm.{u}] [∀ σ : E →+* ℂ, Excise (H.extend σ)]

open Deep.Weil (PureCycle)

omit [CharZero E] in
lemma pure_face [IsProjective X.π] {d} (hx : Face X d) {f : End X}
    (hf : IsFrob p n f) (hn : 0 < n) (i : ℤ) :
    PureCycle (p^n) i (specCycle ((H.extend σ).pull f i)) := by
  rw [← spectrum_raw (H.extend σ) (p^n) f]
  refine pureCycle (Counting.one_lt p hn)
    (fun m hm => ⟨_, fixed_count _ p hx hf hn m hm⟩)
    ?_ (spectrum_nonneg _ _ _) i
  intro τ j a ha
  let s := τ.toRingEquiv.toRingHom.comp σ
  let w := amp (p^n) j
  have h : eAtom (w * a) ≤ specCycle ((H.extend σ).pull f j) := by
    rw [← spectrum_raw (H.extend σ) (p^n) f, map_mul]
    exact mul_le_mul_of_nonneg_left ha (eAtom_nonneg _)
  have t := mapAtoms_mono τ h
  rw [mapAtoms_eAtom, map_mul, spec_conj H σ hx.sp] at t
  have e : eAtom (w⁻¹ * (τ w * τ a)) ≤ pc j (profile (H.extend s) (p^n) f) := by
    rw [spectrum, map_mul]
    exact mul_le_mul_of_nonneg_left t (eAtom_nonneg _)
  have c := circle (H.extend s) p hx hf hn e
  have ww : (τ w)^2 = w^2 := by
    rw [← map_pow,Deep.Weil.amp_sq (qpos p n),map_zpow₀,map_natCast]
  have nw : ‖τ w‖ = ‖w‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ww with g|g <;> simp [g]
  rwa [norm_mul,norm_mul,norm_inv,nw,inv_mul_cancel_left₀
    (norm_ne_zero_iff.mpr (Deep.Weil.amp_ne _ _))] at c

omit [CharZero E] in
lemma pure_space [IsProjective X.π] (hx : SP X) {f : End X}
    (hf : IsFrob p n f) (hn : 0 < n) (i : ℤ) :
    PureCycle (p^n) i (specCycle ((H.extend σ).pull f i)) := by
  obtain ⟨I,_,U,u,part,h⟩ := slice_frob p hx hf
  choose d g face frob comm using h
  have proj (j) : IsProjective (U j).π := (face j).sp.2
  obtain ⟨_,_,S⟩ := FrobeniusProfile.strong (H:=H.extend σ)
  have sum := profile_sum (H.extend σ) (p^n) f g u comm
    (S.partition hx (fun j => (face j).sp) u part)
  rw [← spectrum_raw (H.extend σ) (p^n) f,sum,map_sum,Finset.mul_sum]
  refine PureCycle.sum _ _ (fun j _ => ?_)
  rw [spectrum_raw]
  exact pure_face p H σ (face j) (frob j) hn i

include σ in
theorem purity : H.PureFrob p := by
  apply (H.extIncl σ SP).pureFrob_iff.mpr
  constructor
  · intro X hx i
    have := hx.2
    infer_instance
  intro X hx n hn f hf i _
  have := hx.2
  have m := LinearMap.charpoly_monic ((H.extend σ).pull f i)
  obtain ⟨⟨g,eg⟩,roots⟩ := PureCycle.polynomial m (pure_space p H σ hx hf hn i)
    (fun z => (Fields.fixed_iff ℚ z).mp)
  refine ⟨g,?_,eg,fun z hz => roots z ?_⟩
  · rw [← eg] at m
    exact Polynomial.monic_map_iff.mp m
  · rwa [← eg,Polynomial.IsRoot,Polynomial.eval_map_algebraMap]
