module

public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Transcendence.Groups.Affine.Incidence

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {K : Type} [Field K]

lemma geom_integral_of_dominant (π : Y ⟶ Sp K) (f : X ⟶ Y) [QuasiCompact f]
    [IsDominant f] [AlgebraicGeometry.IsReduced Y] (h : GeometricallyIntegral (f ≫ π)) :
    GeometricallyIntegral π := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant _
  exact geomIntegral_of_schemeDominant f π h

lemma geom_integral_of_regular {F : Type} [Field F] [Algebra K F] [CharZero K]
    (h : ∀ x : F, IsAlgebraic K x → ∃ k, algebraMap K F k = x) :
    GeometricallyIntegral (Sp.map (algebraMap K F)) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro E _ _ Y _ _ hp
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : IsDomain (F ⊗[K] E) := OAI.NumberTheory.Transcendence.Groups.tensor_domain_of_regular h
  let e := hp.isoPullback ≪≫ pullbackSpecIso K F E
  have : Nonempty Y := ⟨e.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.hom

variable [IsIntegral X]

lemma geom_integral_of_function (π : X ⟶ Sp K) [CharZero K]
    (h : letI := π.spFn.toAlgebra
         ∀ x : X.Fn, IsAlgebraic K x → ∃ k, π.spFn k = x) :
    GeometricallyIntegral π := by
  apply geom_integral_of_dominant _ X.ptFn.hom
  rw [π.ptFn_comp_sp]
  let := π.spFn.toAlgebra
  exact geom_integral_of_regular h

lemma geom_integral_of_closed (π : X ⟶ Sp K) [CharZero K] [IsAlgClosed K] :
    GeometricallyIntegral π := by
  let := π.spFn.toAlgebra
  refine geom_integral_of_function π (fun x hx => ?_)
  have h := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K X.Fn)] at h
  exact IntermediateField.mem_bot.mp h

lemma regular_of_dense (π : X ⟶ Sp K)
    (h : Dense {z : X | ∃ x : Sp K ⟶ X, x ≫ π = 𝟙 _ ∧ z ∈ Set.range x}) :
    letI := π.spFn.toAlgebra
    ∀ a : X.Fn, IsAlgebraic K a → ∃ k, π.spFn k = a := by
  let := π.spFn.toAlgebra
  intro a ha
  obtain ⟨s, hs, he⟩ := X.exists_regAt (x := genericPoint X) a
  obtain ⟨_, ho, x, hx, b, rfl⟩ := mem_closure_iff_nhds.mp (h _) _ hs.eventually
  let p : X.pt K := ⟨x⟩
  let z := p.support
  have hz : X.RegAt z s := (show x b = z from congrArg x (Subsingleton.elim ..)) ▸ ho
  have hp : π.pt p = Sp.pt (RingHom.id K) :=
    Scheme.pt.ext (hx.trans Sp.map_id.symm)
  let := (π.spOs z).toAlgebra
  let f : X.Os z →ₐ[K] X.Fn := ⟨_, π.toFn_spOs z⟩
  have hf : Function.Injective f := X.toFn_injective z
  have hs : f (s z) = a := hz.toFn.trans he
  let g : X.Os z →ₐ[K] K := ⟨p.evalOs, fun k => by
    change p.eval (π.spCoord k) = k
    rw [π.eval_spCoord, hp, Sp.toRingHom_pt]
    rfl⟩
  let k := g (s z)
  refine ⟨k, ?_⟩
  have h0 : Polynomial.aeval (s z) (minpoly K a) = 0 := by
    apply hf
    rw [map_zero, ← Polynomial.aeval_algHom_apply, hs, minpoly.aeval]
  have hk : Polynomial.aeval k (minpoly K a) = 0 := by
    rw [show k = g _ from rfl, Polynomial.aeval_algHom_apply, h0, map_zero]
  have eq := (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha.isIntegral)
    hk (minpoly.monic ha.isIntegral)).trans (minpoly.eq_X_sub_C _ k)
  have ha := minpoly.aeval K a
  rw [eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at ha
  exact ha.symm

lemma geom_integral_of_dense (π : X ⟶ Sp K) [CharZero K]
    (h : Dense {z : X | ∃ x : Sp K ⟶ X, x ≫ π = 𝟙 _ ∧ z ∈ Set.range x}) :
    GeometricallyIntegral π :=
  geom_integral_of_function π (regular_of_dense π h)

end OAI.NumberTheory.Vojta.Geometry
