module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
public import OAI.NumberTheory.Transcendence.Curves.Cover.RET
public import OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec

import OAI.NumberTheory.Transcendence.Curves.Patching
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.RingTheory.TensorProduct.DirectLimitFG

/-!
# Connected components of smooth affine curves

* Obtain coordinates via finite projections; derive path surjectivity.
* Algebraize a clopen by doing so on a pair of cover charts, then gluing.
  Works directly over algebraically closed subfields since we have the
  statement over those fields for cover charts.
* Geometric vs analytic connectivity: after complex base change, reduce to
  both sides testing triviality of clopens. Include a general lemma for
  testing geometric connectivity over an algebraically closed extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]


private lemma twice (A B : Type) {C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower k A B] [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    {ι : k →+* ℂ} (y : Sol ι C) :
    (y.restrict B).restrict A = y.restrict A :=
  Sol.ext fun a => congrArg _ (IsScalarTower.algebraMap_apply A B C a).symm

lemma exists_projection_through [SmoothCurve k A] (ι : k →+* ℂ)
    (S : Finset (Sol ι A)) :
    ∃ P : Projection k A, ∀ x ∈ S, ∃ y : Sol ι P.B, y.restrict A = x := by
  obtain ⟨T,hT⟩ := Projection.Pair.exists_through ι S
  refine ⟨T.P, fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := hT x hx
  exact ⟨y.restrict T.P.B, twice ..⟩

theorem CurveCoord.assemblyStep : CurveCoord where
  coordinate {k A} _ _ _ _ {ι} x := by
    obtain ⟨P,hP⟩ := exists_projection_through ι {x}
    obtain ⟨y,rfl⟩ := hP x (Finset.mem_singleton_self x)
    have : Algebra.Etale A P.B := .of_isLocalizationAway P.s
    have h : HolIsoAt P.z (y.restrict A) := by
      rw [← (Sol.holIsoAt_restrict A y).comp_iff,
        show _ ∘ Sol.restrict A = P.B.z from funext (P.z_restrict)]
      exact P.B.holIsoAt_z ..
    obtain ⟨e,hx,he⟩ := h.exists_chart
    exact ⟨e,hx,P.t,fun z _ => congrFun he z⟩

theorem CurveTopo.assemblyStep [CurveCoord] : CurveTopo where
  chart x := (CurveCoord.curve).charts x
  loc A _ _ _ _ ι := by
    have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    exact CManifold.lpc _
  finite {_ A} _ _ _ _ {ι _} _ f hf hfin := by
    have h : PureDim (Sol ι A) 1 := isAnalyticCurve_iff.mp CurveCoord.curve
    have := h.cManifold
    exact paths_removal (fun x => by rw [(h x).cdim_eq]; decide) f hf.isInducing hfin.countable

section Clopen

variable {ι : k →+* ℂ}

private lemma pair_cover (T : Projection.Pair k A) (x : Sol ι A) :
    x ∈ Set.range (Sol.restrict A (B := T.P.B)) ∨ x ∈ Set.range (Sol.restrict A (B := T.Q.B)) := by
  rw [Sol.range_restrict_away T.P.s, Sol.range_restrict_away T.Q.s]
  have h : IsCoprime (x T.P.s) (x T.Q.s) := T.coprime.map x.toRingHom
  by_cases e : x T.Q.s = 0
  · rw [e] at h
    exact .inl (isCoprime_zero_right.mp h)
  · exact .inr (isUnit_iff_ne_zero.mpr e)

lemma clopen_algebraic [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    {S : Set (Sol ι A)} (h : IsClopen S) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ x : Sol ι A, x e ≠ 0 ↔ x ∈ S := by
  classical
  let f (x : Sol ι A) : ℂ := if x ∈ S then 1 else 0
  have localE (P : Projection k A) : ∃ e : P.B, ∀ y : Sol ι P.B, y e = f (y.restrict A) := by
    obtain ⟨e,he,hf⟩ := Cover.Clopen.exists_idempotent P.B ι _ (h.preimage (Sol.continuous_restrict A))
    refine ⟨e, fun y => ?_⟩
    unfold f
    split
    · exact (hf y).mpr ‹_›
    · by_contra hn
      exact ‹y.restrict A ∉ S› ((hf y).mp ((mul_eq_left₀ hn).mp (he.map y)))
  obtain ⟨T,-⟩ := Projection.Pair.exists_through (A := A) ι ∅
  obtain ⟨p,hp⟩ := localE T.P
  obtain ⟨q,hq⟩ := localE T.Q
  have eq : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    refine ext_points ι fun y => ?_
    rw [← Sol.restrict_apply, ← Sol.restrict_apply, hp, hq, twice, twice]
  obtain ⟨e,hep,heq⟩ := T.glue_funcs eq
  have he (x : Sol ι A) : x e = f x := by
    rcases pair_cover T x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [Sol.restrict_apply, hep, hp]
    · rw [Sol.restrict_apply, heq, hq]
  refine ⟨e, ext_points ι fun x => ?_, fun x => ?_⟩ <;>
    by_cases hx : x ∈ S <;> simp [he, f, hx]

theorem CurveComponents.assemblyStep [Cover.Clopen] [CurveTopo] : CurveComponents where
  cut {_} _ _ _ {A} _ _ _ {ι} x := by
    have := CurveTopo.loc A ι
    exact clopen_algebraic (S := pathComponent x)
      (by rw [pathComponent_eq_connectedComponent]; exact isClopen_connectedComponent)

end Clopen

open PrimeSpectrum in
lemma connectedSpectrum_iff (R : Type*) [CommRing R] :
    ConnectedSpace (PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro h
    refine ⟨nonempty_iff_nontrivial.mp h.toNonempty, fun e he => ?_⟩
    rcases preconnectedSpace_iff_clopen.mp h.toPreconnectedSpace (basicOpen e)
        (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h'|h'
    · refine .inl (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero (SetLike.ext' ?_))
      simpa using h'
    · refine .inr (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one (SetLike.ext' ?_))
      simpa using h'
  · rintro ⟨hn,h⟩
    refine { toNonempty := nonempty_iff_nontrivial.mpr hn,
             toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
    rcases h e he with rfl|rfl <;> simp

lemma connected_spectrum_iff_sol [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    (ι : k →+* ℂ) :
    ConnectedSpace (PrimeSpectrum A) ↔ ConnectedSpace (Sol ι A) := by
  rw [connectedSpectrum_iff]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨m,hm⟩ := Ideal.exists_maximal A
    obtain ⟨x,_⟩ := Sol.exists_over_maximal ι m
    refine { toNonempty := ⟨x⟩
             toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,he'⟩ := clopen_algebraic hS
    rcases h e he with rfl|rfl
    · left; ext y; simp [← he' y]
    · right; ext y; simp [← he' y]
  · intro hc
    obtain ⟨x⟩ := hc.toNonempty
    refine ⟨⟨0,1,fun h => by simpa using congrArg x h⟩, fun e he => ?_⟩
    have hi (y : Sol ι A) (hy : y e ≠ 0) : y e = 1 := (mul_eq_left₀ hy).mp (he.map y)
    have cl : IsClopen {y : Sol ι A | y e ≠ 0} := by
      refine ⟨?_, isOpen_ne_fun (Sol.continuous_apply e) continuous_const⟩
      have eq (y : Sol ι A) : y e ≠ 0 ↔ y e = 1 := ⟨hi y,fun h => h.symm ▸ one_ne_zero⟩
      simp_rw [eq]
      exact isClosed_eq (Sol.continuous_apply e) continuous_const
    rcases isClopen_iff.mp cl with h|h
    · refine .inl (ext_points ι fun y => ?_)
      rw [map_zero]
      simpa using Set.ext_iff.mp h y
    · refine .inr (ext_points ι fun y => ?_)
      rw [map_one]
      exact hi y ((Set.ext_iff.mp h y).mpr trivial)

open TensorProduct

/-- Specialize preserving finitely many tensor inequations; here two,
with base ring a domain. -/
lemma specialize_tensor_ne {B : Type} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    {x y : B ⊗[k] A} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : B →ₐ[k] K, Algebra.TensorProduct.map f (AlgHom.id k A) x ≠ 0 ∧
      Algebra.TensorProduct.map f (AlgHom.id k A) y ≠ 0 := by
  let b := Module.Free.chooseBasis k A
  let β := (b.baseChange B).repr
  have detect {z} (hz : z ≠ 0) : ∃ i, β z i ≠ 0 := by
    by_contra! h
    exact hz (β.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨i, hi⟩ := detect hx
  obtain ⟨j, hj⟩ := detect hy
  have : ∃ p : Sol (algebraMap k K) B, p (β x i * β y j) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hi hj) (Sol.eq_of_forall (algebraMap k K) (fun p => by rw [map_zero, h]))
  obtain ⟨p,hp⟩ := this
  let f := Sol.equivAlgHom p
  -- base-change coordinate identity as in Deep.Absolute.Tensor
  have eq (z : B ⊗[k] A) (l) :
      f (β z l) =
        (b.baseChange K).repr (Algebra.TensorProduct.map f (AlgHom.id k A) z) l := by
    induction z with
    | tmul => simp [β, Module.Basis.baseChange_repr_tmul]
    | add _ _ h g => simp [h,g]
  change f _ ≠ 0 at hp
  rw [map_mul, eq, eq] at hp
  exact ⟨f, fun h => hp (by simp [h]), fun h => hp (by simp [h])⟩

lemma geoConn_iff_of_isAlgClosed (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum (K ⊗[k] A)) := by
  refine ⟨fun h => h K, ?_⟩
  rw [connectedSpectrum_iff]
  rintro ⟨hn,h⟩ L _ _
  rw [connectedSpectrum_iff]
  have : Nontrivial A := (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom.domain_nontrivial
  refine ⟨inferInstance, ?_⟩
  intro t ht
  obtain ⟨B,hB,z,hz⟩ := TensorProduct.Algebra.exists_of_fg t
  have := B.fg_iff_finiteType.mp hB
  let j := Algebra.TensorProduct.map B.val (AlgHom.id k A)
  have inj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap B.val.toLinearMap Subtype.val_injective
  change j z = t at hz
  subst t
  have hz : IsIdempotentElem z := inj (by rw [map_mul]; exact ht)
  by_contra! bad
  have h0 : z ≠ 0 := fun e => bad.1 (by rw [e,map_zero])
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun e => bad.2 (by rw [e,map_one])
  obtain ⟨f,hf,hf'⟩ := specialize_tensor_ne K h0 h1
  rw [map_sub,map_one] at hf'
  exact (h _ (hz.map (Algebra.TensorProduct.map f (AlgHom.id k A)))).elim hf (sub_ne_zero.mp hf')

lemma GeoConn.iff_connectedSpace [IsAlgClosed k] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum A) :=
  (geoConn_iff_of_isAlgClosed k).trans (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.lid k A).toRingEquiv).connectedSpace_iff

theorem CurveConn.assemblyStep [Cover.Clopen] : CurveConn where
  iff_connected A _ _ _ _ σ := by
    let := σ.toAlgebra
    rw [geoConn_iff_of_isAlgClosed ℂ, connected_spectrum_iff_sol (RingHom.id ℂ)]
    exact Sol.tensorHomeomorph.connectedSpace_iff

end OAI.NumberTheory.Transcendence.Curves
