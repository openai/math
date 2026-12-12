module

public import OAI.NumberTheory.Vojta.Comparison.Fibre
public import OAI.NumberTheory.Vojta.Geometry.Height.ModelHeight
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-! # Hermitian metrics in stalk coordinates -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate HermitianMetric)
open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k} {L : X.Line} {M : X.Modules}

lemma value_eq (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U))
    {F : Type} [CommRing F] [IsLocalRing F] (x : X.pt F) (hx : x.support ∈ U) :
    value (coord e) s x.hom hx = x.eval (raw e s) :=
  value_coord ..

local instance (R : Type) [CommRing R] : TopologicalSpace (R →+* ℂ) :=
  .induced (fun p => (p : R → ℂ)) inferInstance

lemma chart_out {R : Type} [CommRing R] :
    Continuous (fun x : (sp R).pt ℂ => x.toRingHom) :=
  continuous_induced_rng.mpr (Sp.isEmbedding_toRingHom R).continuous

lemma chart_in {R : Type} [CommRing R] :
    Continuous (fun p : R →+* ℂ => Sp.pt p) :=
  Sp.continuous_pt fun r => (continuous_apply r).comp continuous_induced_dom

lemma chart_test [NumberField k] (π : X ⟶ sp k) (U : X.Opens) (f : X.pt ℂ → ℝ)
    (h : ∀ (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i], (∀ y, i y ∈ U) →
      ∀ σ, ContinuousOn (fun p => f (i.pt (Sp.pt p))) {p | (spMap p ≫ i) ≫ π = σ}) :
    ContinuousOn f {x | x.support ∈ U} := by
  intro x hx
  suffices ContinuousAt f x from this.continuousWithinAt
  obtain ⟨V, a, hx', s⟩ := exists_isAffineOpen_mem_and_subset (show x.support ∈ U from hx)
  let R := Γ(X, V)
  let i : sp R ⟶ X := a.fromSpec
  have hi : Set.range i = V := a.range_fromSpec
  obtain ⟨y, rfl⟩ := (Scheme.pt.mem_range_pt_iff i x).mpr (hi.symm ▸ hx')
  apply i.isOpenEmbedding_pt.continuousAt_iff.mp
  let g := i ≫ π
  let S := {z | g.pt z = g.pt y}
  specialize h R i (fun w => s (hi.le (Set.mem_range_self _))) (g.pt y).hom
  have hc : ContinuousOn (f ∘ i.pt) S := by
    refine (h.comp chart_out.continuousOn ?_).congr (fun z _ => ?_)
    · intro z hz
      change ((Sp.pt z.toRingHom).hom ≫ i) ≫ π = _
      rw [Sp.pt_toRingHom, Category.assoc]
      exact congrArg Scheme.pt.hom hz
    · simp only [Function.comp_apply, Sp.pt_toRingHom]
  exact (heightCertificate.cont_iff g ⟨y, rfl⟩ _).mpr
    ((continuousWithinAt_iff_continuousAt_domRestrict _ (show y ∈ S from rfl)).mp (hc y rfl))

lemma continuous_test {X : Scheme.{0}} (L : X.Line) (c : X.pt ℂ → ℝ) :
  (∀ {x : X.pt ℂ} {s : X.Raw}, L.RegAt x.support s → IsUnit (s x.support) →
    ContinuousAt (fun y => c y * ‖y.eval s‖) x) ↔
  ∀ (U : X.Opens) (s : X.Raw), L.RegOn U s → (∀ x ∈ U, IsUnit (s x)) →
    ContinuousOn (fun y => c y * ‖y.eval s‖) {y | y.support ∈ U} := by
  constructor
  · exact fun h _ _ hr hu _ hx => (h (hr hx) (hu _ hx)).continuousWithinAt
  · intro h x s hr hu
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp
      (hr.eventually.and (hr.eventually_isUnit hu))
    exact (h ⟨U, ho⟩ s (fun _ hy => (hU hy).1) (fun _ hy => (hU hy).2)).continuousAt
      ((ho.preimage Scheme.pt.continuous_support).mem_nhds hx)

/-- Metric on a framed line bundle associated to the given Hermitian scale. -/
def metric [NumberField k] (e : M ≅ sheaf L) (H : Hermitian π (coord e)) :
    HermitianMetric L where
  scale x := H.scale x.hom
  pos _ := H.pos _
  conj _ := H.conj _
  continuous := (continuous_test ..).mpr (by
    intro U r reg gen
    obtain ⟨s, hs⟩ := lift_section e reg
    have frame (x : X) (hx : x ∈ U) : Generates M s x hx := by
      rw [raw_generates e, hs x hx]
      exact gen x hx
    refine chart_test π _ _ fun R _ i _ hi σ => ?_
    refine (H.continuous U s frame R i hi σ).congr fun p _ => ?_
    let x := i.pt (Sp.pt p)
    have hx : x.support ∈ U := hi _
    change H.scale x.hom * ‖x.eval r‖ = H.scale x.hom * ‖value _ _ x.hom _‖
    erw [value_eq, x.eval_congr (hs _ hx)])

/-- The Hermitian scale in the stalk coordinates of the chosen presentation. -/
def hermitian (π : X ⟶ sp k) (e : M ≅ sheaf L) (H : HermitianMetric L) :
    Hermitian π (coord e) where
  scale x := H.scale ⟨x⟩
  pos _ := H.pos _
  conj _ := H.conj _
  continuous U s frame R _ i _ hi σ := by
    have hc := (continuous_test L H.scale).mp H.continuous U _ (raw_regOn e s)
      (fun x hx => (raw_generates ..).mp (frame x hx))
    refine (hc.comp (i.continuous_pt.comp chart_in).continuousOn
      (fun p _ => hi _)).congr fun p _ => ?_
    let x := i.pt (Sp.pt p)
    change H.scale x * ‖value _ _ x.hom _‖ = H.scale x * ‖x.eval (raw e s)‖
    erw [value_eq]

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Place.Infinity in
lemma arch [NumberField k] (w : NumberField.InfinitePlace k) :
    ∃ _ : NormedAlgebra ℝ w.Completion, Module.finrank ℝ w.Completion = w.mult := by
  let R := (Place.inf w).Completion
  let e := (equivMathlib w).toRingEquiv
  have he : Isometry e := isometry_equivMathlib w
  let n : NormedAlgebra ℝ w.Completion :=
    { toAlgebra := (e.toRingHom.comp (algebraMap ℝ R)).toAlgebra
      norm_smul_le r x := by
        change ‖e (algebraMap ℝ R r) * x‖ ≤ _
        rw [norm_mul, he.norm_map_of_map_zero (map_zero _), norm_algebraMap'] }
  let i : R ≃ₐ[ℝ] w.Completion := { e with commutes' := fun _ => rfl }
  exact ⟨n, i.toLinearEquiv.finrank_eq.symm.trans (finrank w)⟩

end OAI.NumberTheory.Vojta.Comparison
