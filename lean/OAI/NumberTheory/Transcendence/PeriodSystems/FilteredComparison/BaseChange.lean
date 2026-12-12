module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.Bundle
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.Algebraization
import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Forms
import all OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms.Comparison
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.BaseChange
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Filtered base change

Over a smooth affine base with scalars embeddable in ℂ, the dimensions of
the fibers of relative logarithmic cohomology are locally constant. Descending
induction on the degree gives projectivity and compatibility with base change.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison

/-! ### Local flatness criterion

Given a point p on the smooth base, also consider the generic
point on its component. For a finite module, if the dimension is
the same at these two points the localization is free: take basis
lifts at p; they span locally, thus remain a basis at the generic
point by dimension. This tests independence in the local ring,
since the generic residue field sees the local ring.
Here we formulate it for ℂ-valued points with these supports.
-/

section Ranks
open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement
open Function Set Filter _root_.Topology

variable {A : Type} [CommRing A]

lemma factors_through_localization {p : Ideal A} [p.IsPrime] {y : A →+* ℂ}
    (hy : RingHom.ker y = componentIdeal p) :
    ∃ τ : Localization.AtPrime p →+* ℂ, Injective τ ∧ τ.comp (algebraMap A _) = y := by
  have hp (r : p.primeCompl) : IsUnit (y r) :=
    isUnit_iff_ne_zero.mpr (fun e => r.property (componentIdeal_le p (hy.le e)))
  refine ⟨IsLocalization.lift hp, (IsLocalization.lift_injective_iff hp).mpr (fun a b => ?_),
    RingHom.ext (fun _ => IsLocalization.lift_eq ..)⟩
  rw [← sub_eq_zero, ← sub_eq_zero (a := y a), ← map_sub, ← map_sub]
  exact show a-b ∈ componentIdeal p ↔ a-b ∈ RingHom.ker y by rw [hy]

variable {M V W : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

open Module

lemma local_flat (p : Ideal A) [p.IsPrime]
    {x y : A →+* ℂ} (hx : RingHom.ker x = p) (hy : RingHom.ker y = componentIdeal p)
    {f : M → V} {g : M → W} (bf : IsBC x f) (bg : IsBC y g)
    (rank : finrank ℂ V = finrank ℂ W) :
    Module.Flat A (LocalizedModule p.primeCompl M) := by
  obtain ⟨τ, ti, rfl⟩ := factors_through_localization hy
  have := bf.finite
  obtain ⟨z, hz⟩ := lifts bf.span_range rank
  obtain ⟨r, hr, s⟩ := spans_after bf hz
  let R := Localization.AtPrime p
  have u : IsUnit (algebraMap A R r) :=
    IsLocalization.map_units R (⟨r, fun h => hr (hx.ge h)⟩ : p.primeCompl)
  have li : LinearIndependent ℂ (g ∘ z) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, s.base bg (u.map τ),
      finrank_top, Fintype.card_fin]
  let v := LocalizedModule.mkLinearMap p.primeCompl M
  have bv := (LocalizedModule.isBaseChange p.primeCompl M).isBC
  obtain ⟨L, hL⟩ := bv.exists_liftₛₗ τ bg.linearMap
  have li' : LinearIndependent R (v ∘ z) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ti ?_
    rw [map_zero]
    refine Fintype.linearIndependent_iff.mp li (τ ∘ a) ?_ i
    have e := congrArg L ha
    simpa only [comp_apply, v, map_zero, map_sum, LinearMap.map_smulₛₗ, hL,
      IsBC.linearMap_apply] using e
  have := Module.Free.of_basis (Basis.mk li' (s.base bv u).ge)
  exact Module.Flat.trans A R _

end Ranks

open _root_.AlgebraicGeometry CategoryTheory
open Geo PeriodRelations PeriodRelations.Marked PeriodRelations.LogCharts IteratedPeriods LogRecipe LogForms

variable {k A : Type} [Field k] [CommRing A]

variable (X : Cell (SNC A))

/-! ### Full log cohomology

Descending on degree. If flat above, we have base change here by
derived BC. Field fiber dimensions are locally constant on complex
points by comparison with Betti and path transport. On a slice via
a wide embedding we encounter generics as above arbitrarily close to
each point, giving flatness in this degree.
-/

public lemma stiff [Betti.StiffGeometry] :
    (inside X).Stiff (SFT.anOver _) (.id _) := by
  apply Cell.stiff_of_rigid
  intro j
  change ((SFT.anOver _).obj (X.X j).U).Rigid _
  exact SFT.rigid_of_sncAt _ (X.X j).j
    (fun _ _ => (X.X j).snc.sncAt _) (fun p => ∀ i, ¬ p i) (X.X j).range

variable [Mixed]

lemma betti_dim (x : A →+* ℂ) (i : ℤ) :
    Module.finrank ℂ (LH (outer X x) i) =
      Module.finrank ℂ ((inside X).HB (Sp.pt x) ℂ i) := by
  let y := fiber X x
  have e : (Sp.map x).pt (Sp.pt (.id ℂ)) = Sp.pt x := by
    rw [Sp.map_pt, Sp.toRingHom_pt]; rfl
  exact (((LinearEquiv.ofBijective _ ((outer X x).bijective_fromLog (.id ℂ) i)).trans
    (IsBC.id.liftEquiv (y.cell.isBC_period (.id ℂ) i))).trans
    (y.cart.pullBEquiv ℂ i e).symm).finrank_eq

open Filter _root_.Topology

lemma neighbors [Betti.StiffGeometry] [Algebra k A] [Algebra.Smooth k A]
    {σ : k →+* ℂ} (x : Sol σ A) (i : ℤ) :
    ∀ᶠ y in 𝓝 x,
      Module.finrank ℂ (LH (outer X x.toRingHom) i) =
        Module.finrank ℂ (LH (outer X y.toRingHom) i) := by
  have : Smooth (Sp.map (algebraMap k A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have := Analytic.CManifold.slc ((Sp.map (algebraMap k A)).An (Sp.pt σ))
  let e := Sol.ptHomeo σ A
  refine ((e.continuous.tendsto x).eventually ((IsOpen.pathComponent (e x)).eventually_mem
    (Joined.refl _))).mono ?_
  rintro y ⟨q⟩
  rw [betti_dim, betti_dim]
  exact ((stiff X).tr ℂ i (.mk (q.map continuous_subtype_val))).finrank_eq

attribute [local instance] Cx.ScalarF.comp'
attribute [local irreducible] Cell.coh Cell.cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

lemma flat [Betti.StiffGeometry] [LogFam.EvalFacts] [Algebra k A] [Algebra.Smooth k A]
    (τ : k →+* ℂ) (i : ℤ) :
    Module.Flat A (LH X i) := by
  have := IsRegularRing.of_smooth k A
  obtain ⟨σ, h⟩ := exists_wide τ
  obtain ⟨m, hm⟩ := (finite X).above
  induction i using (measure fun i => (m+1-i).toNat).wf.induction with
  | h i ih =>
    by_cases hi : m < i
    · have : Subsingleton (LH X i) := hm i hi
      infer_instance
    have : Module.Finite A (LH X i) := (finite X).finite i
    have bc (t : A →+* ℂ) : IsBC t ((base X t).H i) :=
      (rbc X t).isBC i (.inr (fun j hj =>
        ih j (show (m+1-j).toNat < (m+1-i).toNat by omega)))
    apply Module.flat_of_localized_maximal
    intro p _
    have := componentIdeal_prime p
    obtain ⟨x, ex⟩ := h.exists_ker p
    obtain ⟨y, ey, q⟩ :=
      ((h.often_ker x ((componentIdeal_le p).trans ex.ge)).and_eventually (neighbors X x i)).exists
    exact local_flat p (x := x.toRingHom) (y := y.toRingHom) ex ey (bc _) (bc _) q

/-! ### Filtered pieces

Repeat descent. Split injectivity into full log cohomology suffices
for flatness. Test it on fibers as in LogForms.
-/

attribute [local instance] Ideal.Quotient.field

open TensorProduct in
omit [Mixed] in
lemma test_projective {I : Ideal A} [I.IsMaximal]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {M' N' : Type} [AddCommGroup M'] [Module (A ⧸ I) M']
    [AddCommGroup N'] [Module (A ⧸ I) N']
    [Module.Finite A M] [Module.Projective A N]
    (f : M →ₗ[A] N) (f' : M' →ₗ[A ⧸ I] N')
    {u : M → M'} (bu : IsBC (Ideal.Quotient.mk I) u)
    {v : N → N'} (bv : IsBC (Ideal.Quotient.mk I) v)
    (sq : ∀ x, v (f x) = f' (u x))
    (inj : Function.Injective f') :
    ¬ splits f ≤ I := by
  obtain ⟨g', hg'⟩ := f'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let a := g'.comp bv.linearMap
  let := Module.compHom M' (Ideal.Quotient.mk I)
  let b : M →ₗ[A] M' :=
    { bu.linearMap with map_smul' := bu.map_smul }
  let c : N →ₗ[A] M' :=
    { a with map_smul' := a.map_smulₛₗ }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property b c
    (bu.surjective Ideal.Quotient.mk_surjective)
  refine splits_not_le f g fun x => ?_
  have z : u (x - g (f x)) = 0 := by
    change b _ = 0
    rw [map_sub, ← LinearMap.comp_apply, hg, sub_eq_zero]
    change u x = g' (v (f x))
    rw [sq, ← LinearMap.comp_apply, hg', LinearMap.id_apply]
  change IsBC (algebraMap A (A ⧸ I)) u at bu
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (quotTensorEquivQuotSMul M I).symm.injective
  apply bu.equiv.injective
  rw [map_zero, map_zero, quotTensorEquivQuotSMul_symm_mk, bu.equiv_apply, z]

public theorem filteredBundle_of_smooth [Betti.StiffGeometry] [LogFam.EvalFacts]
    [Algebra k A] [Algebra.Smooth k A] (s : k →+* ℂ) :
    FilteredBundle X := by
  have := IsRegularRing.of_smooth k A
  have bc {B : Type} [CommRing B] [IsRegularRing B] (t : A →+* B) (i : ℤ) :
      IsBC t ((base X t).H i) :=
    (rbc X t).isBC i (.inr (fun j _ => flat X s j))
  have proj (i) : Module.Projective A (LH X i) := by
    have : Module.Finite A (LH X i) := (finite X).finite i
    have := flat X s i
    have := Module.finitePresentation_of_finite A (LH X i)
    exact Module.Flat.projective_of_finitePresentation
  have at_split (p i) (h : split (inc X p i)) : Module.Flat A (FH X p i) := by
    obtain ⟨g, hg⟩ := h
    have := proj i
    have := Module.Projective.of_split (inc X p i) g hg
    infer_instance
  suffices h : ∀ p i, split (inc X p i) from
    ⟨(finite X).finite, proj, bc, h,
      fun t p i => bc_step X t p i (fun j _ => at_split p j (h p j)), square X⟩
  intro p i
  have fin : (X.coh (LogF A p)).IsHFinite A :=
    Cell.isHFinite_coh _ X (fun _ => finite_app _ (.cut p))
  obtain ⟨m, hm⟩ := fin.above
  induction i using (measure fun i => (m+1-i).toNat).wf.induction with
  | h i ih =>
    by_cases hi : m < i
    · have : Subsingleton (FH X p i) := hm i hi
      exact ⟨0, LinearMap.ext fun _ => Subsingleton.elim ..⟩
    have cut (j) (hj : i < j) : Module.Flat A (FH X p j) :=
      at_split p j (ih _ (show (m+1-j).toNat < (m+1-i).toNat by omega))
    have : Module.Finite A (FH X p i) := fin.finite i
    have := proj i
    apply split_of_good
    intro I _
    let t := Ideal.Quotient.mk I
    refine test_projective _ (inc (outer X t) p i) (bc_step _ t p i cut)
      (bc t i) (square X t p i) ?_
    let := s.toAlgebra
    have : Module.Finite k (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing k _
    let σ : A ⧸ I →ₐ[k] ℂ := IsAlgClosed.lift
    exact (outer X t).injective_cohNat_Loginc σ.toRingHom i p

end OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
