module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.StalkDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.FieldTheory.Perfect
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.StalkBasic
import OAI.NumberTheory.Langlands.Algebra.Smooth
import OAI.NumberTheory.Langlands.AG.SpaceBase
import Mathlib.RingTheory.Smooth.IntegralClosure

/-!
# Smoothness, regularity, reducedness
-/

public section

section
open Polynomial TensorProduct

private lemma OAI.NumberTheory.Langlands.nilcoeff {R : Type*} [CommRing R] [IsReduced R] {q : R[X]}
    (h : IsIntegral R q) : q.coeff 1 = 0 := by
  obtain ⟨p, hp, e⟩ := h
  change p.comp q = 0 at e
  suffices hd : q.natDegree = 0 from coeff_eq_zero_of_natDegree_lt (by simp [hd])
  by_contra hq
  have hc := coeff_comp_degree_mul_degree (p := p) hq
  rw [e, coeff_zero, hp.leadingCoeff, one_mul] at hc
  exact hq (by rw [leadingCoeff_eq_zero.mp (IsNilpotent.eq_zero ⟨_, hc.symm⟩), natDegree_zero])

/-- Smooth algebras over reduced rings are reduced.
Quick consequence of smooth base change for integral closure:
if s were nilpotent then s⊗X would be integral over S,
but all integrals in R[X] have zero linear coefficient. -/
lemma OAI.NumberTheory.Langlands.Algebra.Smooth.isReduced (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsReduced R] [Algebra.Smooth R S] : IsReduced S := by
  constructor
  rintro s ⟨n, hn⟩
  have hi : IsIntegral S (s ⊗ₜ[R] (X : R[X])) := by
    refine ⟨X ^ n, monic_X_pow _, ?_⟩
    simp [Algebra.TensorProduct.tmul_pow, hn]
  obtain ⟨x, hx⟩ := toIntegralClosure_bijective_of_smooth.2 ⟨_, hi⟩
  simp only [toIntegralClosure, Subtype.ext_iff, AlgHom.coe_codRestrict] at hx
  suffices (lcoeff R 1).lTensor S (s ⊗ₜ[R] X) = 0 by
    simpa using congrArg (_root_.TensorProduct.rid R S) this
  rw [← hx]
  clear hx
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul s y => simp [nilcoeff y.property]

end

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

/-- Reduction commutes with smooth inverse image. -/
lemma Smooth.red_iff {f : X ⟶ Y} (hf : Smooth f) (s : X A) (T : Set Y.Pt) :
    (X.red (ptMap f ⁻¹' T)).mem s ↔ (Y.red T).mem (f.app s) := by
  refine ⟨map_mem_red f (fun _ => id), ?_⟩
  rw [mem_red, mem_red]
  intro h
  refine h.bind ?_
  rintro B φ ⟨R, hR, y, hy, ψ, e⟩
  have := hf.representable (pb.isPullback f (ofPoint y))
  let z : (pb f (ofPoint y)) B := ⟨(X.map φ s, ψ), by rw [f.naturality]; exact e.symm⟩
  refine (zar_factors_chart z).fpqc.mono ?_
  rintro C τ ⟨D, z', hz', σ, e'⟩
  let a : R ⟶ D := z'.1.2
  let := a.hom.toRingHom.toAlgebra
  have : Algebra.Smooth R D := hf.charts (pb.isPullback f (ofPoint y)) z' hz'
  refine ⟨D, Algebra.Smooth.isReduced R D, z'.1.1, ?_, σ, ?_⟩
  · intro p
    rw [Set.mem_preimage, ptMap_point, z'.2]
    change point (Y.map a y) p ∈ _
    rw [point_map]
    exact hy _
  · rw [map_comp]
    exact congrArg (fun w => w.1.1) e'

lemma Smooth.reduced {f : X ⟶ Y} (hf : Smooth f) (h : Reduced Y) :
    Reduced X :=
  fun _ s => (hf.red_iff s Set.univ).mpr (h _)

lemma IsChart.regular_iff [IsScheme X] {s : X A} (h : IsChart s)
    (p : PrimeSpectrum A) :
    IsRegularLocalRing (stalk (point s p)) ↔
      IsRegularLocalRing (Localization.AtPrime p.asIdeal) := by
  let e : stalk (point s p) ≃+* Localization.AtPrime p.asIdeal :=
    (CommAlgCat.algEquivOfIso (h.stalkIso p)).toRingEquiv
  exact ⟨fun _ => .of_ringEquiv e, fun _ => .of_ringEquiv e.symm⟩

lemma Smooth.regular_spec {f : X ⟶ Spec A} (hf : Smooth f)
    [IsRegularRing A] (x : X.Pt) : IsRegularLocalRing (stalk x) := by
  have := hf.representable.scheme
  obtain ⟨B, s, h, p, rfl⟩ := IsScheme.exists_chart x
  let a : A ⟶ B := f.app s
  let := a.hom.toRingHom.toAlgebra
  have : Algebra.Smooth A B := hf.onCharts s h
  have := Algebra.Smooth.regular A B
  rw [h.regular_iff]
  infer_instance

lemma smooth_iff_regular_spec {K : Type} [Field K] [Algebra k K] [PerfectField K]
    {f : X ⟶ Spec (CommAlgCat.of k K)} (hf : LocallyFiniteType f) :
    Smooth f ↔ ∀ x : X.Pt, IsRegularLocalRing (stalk x) := by
  refine ⟨fun h => h.regular_spec, fun h => ?_⟩
  have := hf.representable.scheme
  refine Locally.of_onCharts ?_
  intro B s hs
  let a : CommAlgCat.of k K ⟶ B := f.app s
  let : Algebra K B := a.hom.toRingHom.toAlgebra
  have : Algebra.FiniteType K B := hf.onCharts s hs
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K _
  apply (Algebra.smooth_iff_regular K B).mpr
  exact .mk fun p hp => (hs.regular_iff ⟨p, hp⟩).mp (h _)

variable {k : Type} [Field k] {X : Space k}

lemma Smooth.regular (hf : Smooth (toPt X)) (x : X.Pt) :
    IsRegularLocalRing (stalk x) :=
  Smooth.regular_spec (hf.comp (BaseStable.of_iso Smooth (ptIso k).hom)) x

lemma smooth_iff_regular [PerfectField k] (hf : LocallyFiniteType (toPt X)) :
    Smooth (toPt X) ↔ ∀ x : X.Pt, IsRegularLocalRing (stalk x) := by
  refine ⟨fun h => h.regular, fun h => ?_⟩
  have h' := (smooth_iff_regular_spec (K := k)
    (hf.comp (BaseStable.of_iso LocallyFiniteType (ptIso k).hom))).mpr h
  exact h'.comp (BaseStable.of_iso Smooth (ptIso k).inv)

end OAI.NumberTheory.Langlands.AG
