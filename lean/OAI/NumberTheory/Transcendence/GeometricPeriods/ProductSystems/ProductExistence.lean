module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems.Product
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.Topology.ChartRestriction
import OAI.NumberTheory.Transcendence.PeriodSystems.ProductMarkedBase
import OAI.Topology.ProductCovering
import OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient.Dictionary
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Availability of finite products

Construct over the compositum K, extending scalars on the factors to K
and then taking the coproduct of K-algebras.
Check geometric integrality via smoothness and connectedness
(after extending scalars to any field; geometric connectedness
via the complex points). Marking rule via universal-cover
techniques.

Uses/adapts prior work throughout, especially
Iteration/Affine/Solution (generalizing from the algebraic numbers)
and PeriodSystems Rectangles (including extracting a small private lemma
on covers); also MarkedSystems and the earlier product decomposition (smooth connected
criterion via Geo).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems

open PeriodBounds.MarkedSystems
open Function
open scoped TensorProduct

/-! ### Products over a single field
As in Iteration/Affine/Solution. -/
section

open Set
variable {k : Type} [Field k]

def ProductAffine {I : Type} {A : I → Type} {B : Type}
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [CommRing B] [Algebra k B]
    (ι : ∀ i, A i →ₐ[k] B) : Prop :=
  ∀ (C : Type) [CommRing C] [Algebra k C],
    Function.Bijective (fun (f : B →ₐ[k] C) i => f.comp (ι i))

variable {I : Type} {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]

open CategoryTheory Limits in
lemma affine_exists :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (ι : ∀ i, A i →ₐ[k] B), ProductAffine ι := by
  let F i := CommAlgCat.of k (A i)
  refine ⟨(∐ F : CommAlgCat k), inferInstance, inferInstance, fun i => (Sigma.ι F i).hom,
    fun C _ _ => ⟨fun f g h => ?_, fun g => ?_⟩⟩
  · suffices e : (CommAlgCat.ofHom f : ∐ F ⟶ CommAlgCat.of k C) = CommAlgCat.ofHom g from
      congrArg (fun k => k.hom) e
    exact Sigma.hom_ext _ _ fun i => CommAlgCat.hom_ext (congrFun h i)
  · let q (i) : F i ⟶ CommAlgCat.of k C := CommAlgCat.ofHom (g i)
    exact ⟨(Sigma.desc q).hom, funext fun i => congrArg (fun k => k.hom) (CategoryTheory.Limits.Sigma.ι_comp_desc q i)⟩

variable {B : Type} [CommRing B] [Algebra k B] {ι : ∀ i, A i →ₐ[k] B}

lemma affine_gen (h : ProductAffine ι) {J : I → Type} (a : ∀ i, J i → A i)
    (gen : ∀ i, Algebra.adjoin k (range (a i)) = ⊤) :
    Algebra.adjoin k (range fun j : Sigma J => ι _ (a _ j.2)) = ⊤ := by
  let S := Algebra.adjoin k (range fun j : Sigma J => ι _ (a _ j.2))
  have hh (i) : ⊤ ≤ S.comap (ι i) := by
    rw [← gen]
    exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact Algebra.subset_adjoin ⟨⟨i,j⟩, rfl⟩)
  obtain ⟨f, hf⟩ := (h S).2 fun i => (ι i).codRestrict S fun _ => hh i trivial
  have e : S.val.comp f = AlgHom.id _ _ :=
    (h _).1 (funext fun i => congrArg (S.val.comp ·) (congrFun hf i))
  refine top_unique fun x _ => ?_
  rw [← show (f x).val = x from DFunLike.congr_fun e x]
  exact (f x).property

lemma affine_inf [∀ i, Algebra.Smooth k (A i)] (h : ProductAffine ι) :
    Algebra.FormallySmooth k B := by
  refine .of_comp_surjective fun {C} _ _ J hh f => ?_
  choose q hq using fun i => Algebra.FormallySmooth.comp_surjective k _ J hh (f.comp (ι i))
  obtain ⟨g,hg⟩ := (h C).2 q
  refine ⟨g, (h _).1 (funext fun i => ?_)⟩
  exact (congrArg (Ideal.Quotient.mkₐ k J).comp (congrFun hg i)).trans (hq i)

lemma ProductAffine.solve (h : ProductAffine ι) {T : Type} [CommRing T] (σ : k →+* T) :
    Bijective (fun (x : Sol σ B) i => x.comp (ι i)) := by
  let := σ.toAlgebra
  exact (Equiv.piCongrRight (fun _ => Sol.equivAlgHom.symm)).bijective.comp
    ((h T).comp Sol.equivAlgHom.bijective)

lemma ProductAffine.smooth [Finite I] [∀ i, Algebra.Smooth k (A i)] (h : ProductAffine ι)
    (σ : k →+* ℂ) :
    Algebra.Smooth k B ∧ IsHomeomorph (fun (x : Sol σ B) i => x.comp (ι i)) := by
  choose s hs using fun i => Algebra.FiniteType.out (R := k) (A := A i)
  let a (i) (z : s i) := z.val
  have gen := affine_gen h a (by intro i; simpa [a] using hs i)
  constructor
  · have := affine_inf h
    have : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp
      ⟨Subalgebra.fg_def.mpr ⟨_, finite_range _, gen⟩⟩
    exact {}
  · let e := Equiv.ofBijective _ (h.solve σ)
    refine Homeomorph.isHomeomorph ⟨e, continuous_pi (fun i => Sol.continuous_comp (ι i)), ?_⟩
    apply (CurvePeriods.Coefficient.coordinates_embed _ gen).continuous_iff.mpr
    refine continuous_pi fun j => ?_
    change Continuous fun x => e (e.symm x) _ (a _ j.2)
    simp_rw [Equiv.apply_symm_apply]
    exact (Sol.continuous_apply _).comp (continuous_apply _)

end

/-! ### Geometric integrality -/

open AlgebraicGeometry CategoryTheory in
lemma geometric {k B : Type} [Field k] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    (σ : k →+* ℂ) (hc : ConnectedSpace (Sol σ B)) (F : Type) [Field F] [Algebra k F] :
    IsDomain (B ⊗[k] F) := by
  let f := Sp.map (algebraMap k B)
  have hs : Smooth f :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have : GeometricallyConnected f := by
    apply (Scheme.Hom.geometricallyConnected_iff_an (𝟙 _) (Sp.pt σ) f).mpr
    intro p
    have h := p.property
    rw [Scheme.pt.pt_id] at h
    rw [h]
    exact (Sol.ptHomeo σ B).connectedSpace_iff.mp hc
  let g := Sp.map (Algebra.TensorProduct.includeRight : F →ₐ[k] B ⊗[k] F).toRingHom
  have : Smooth g :=
    MorphismProperty.of_isPullback (P := @Smooth) (Sp.pb_tensor k B F) hs
  have : ConnectedSpace (Sp (B ⊗[k] F)) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) _ _ _ (Sp.pb_tensor k B F)
  exact (affine_isIntegral_iff _).mp g.isIntegral_of_smooth

/-! ### Marking spaces -/

-- Copy of a small private lemma (for import size), PeriodSystems.ProductBaseMaps
-- Simplified from Crown.homeo; avoid higher dependency
lemma mutualLift {X Y U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
    [ConnectedSpace X] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → U} {q : Y → U} {g : X → Y} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hg : Continuous g) (e : ∀ x, q (g x) = p x) : IsHomeomorph g := by
  let x : X := Classical.ofNonempty
  obtain ⟨b, ⟨eb,pb⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨_, hq.continuous⟩ (g x) x (e x).symm
  have r : b ∘ g = id :=
    hp.eq_of_comp_eq (b.continuous.comp hg) continuous_id
      (funext fun z => (congrFun pb (g z)).trans (e z)) x eb
  have l : g ∘ b = id :=
    hq.eq_of_comp_eq (hg.comp b.continuous) continuous_id
      (funext fun y => (e (b y)).trans (congrFun pb y)) (g x) (congrArg g eb)
  exact Homeomorph.isHomeomorph (X := X) (Y := Y)
    ⟨⟨g, b, congrFun r, congrFun l⟩, hg, b.continuous⟩

variable {ι : Type} [Finite ι]

lemma marks {J : ι → Hall} {H : Hall} (p : ∀ i, Pass H (J i))
    (hp : IsHomeomorph (fun x i => (p i).pt x)) :
    IsHomeomorph (fun x i => (p i).lift x) := by
  let e := hp.homeomorph _
  have hq := (OAI.Topology.isCoveringMap_pi fun i => (J i).covering).homeomorph_comp e.symm
  have : SimplyConnectedSpace (∀ i, (J i).Mark) := OAI.Topology.simplyConnectedSpace_pi
  have : StronglyLocallyContractibleSpace (∀ i, (J i).Mark) :=
    OAI.Topology.stronglyLocallyContractibleSpace_of_charts.{0} fun x =>
      let ⟨e, hx, _⟩ := hq.isLocalHomeomorph x
      ⟨_, _, inferInstance, e, hx⟩
  refine mutualLift H.covering hq (continuous_pi fun i => (p i).lift.continuous) (fun x => ?_)
  exact e.symm_apply_eq.mpr (funext fun i => (p i).loc_lift x)

/-! ### Putting together -/

lemma hasCamp [Tin] (J : ι → Hall) :
    ∃ H p, @IsCamp ι J H p := by
  let K := ⨆ i, (J i).E
  have hle (i) : (J i).E ≤ K := le_iSup (fun i => (J i).E) i
  let : ∀ i, Algebra (J i).E K :=
    fun i => (IntermediateField.inclusion (hle i)).toRingHom.toAlgebra
  let A (i) := K ⊗[(J i).E] (J i).A
  obtain ⟨B, _, _, j, h⟩ := affine_exists (k := K) (A := A)
  obtain ⟨hsmooth, hpts⟩ := h.smooth (algebraMap K ℂ)
  let e (i) : Sol (algebraMap K ℂ) (A i) ≃ₜ (J i).Pt := Sol.tensorHomeomorph
  have he := (IsHomeomorph.pi_map fun i => (e i).isHomeomorph).comp hpts
  have hc := (he.homeomorph _).connectedSpace_iff.mpr inferInstance
  obtain ⟨a, ha⟩ := he.surjective fun i => (J i).a
  let H : Hall :=
    { E := K
      A := B
      rat := Algebra.compHom B (algebraMap ℚ K)
      geometric := geometric _ hc
      a := a }
  let r (i) : (J i).A →ₐ[(J i).E] A i := Algebra.TensorProduct.includeRight
  let f (i) : Hom H (J i) :=
    ⟨(j i).toRingHom.comp (r i).toRingHom, hle i, fun x => by
      change j i (r i _) = algebraMap K B (algebraMap (J i).E K x)
      rw [(r i).commutes, IsScalarTower.algebraMap_apply (J i).E K (A i), (j i).commutes]⟩
  choose p hp using fun i => Course.above (f i)
  have hp : (fun i => (p i).toHom) = f := funext hp
  have points : IsHomeomorph (fun x i => (p i).pt x) := by
    show (fun g : ∀ i, Hom H (J i) => IsHomeomorph fun x i => (g i).pt x) (fun i => (p i).toHom)
    rw [hp]
    exact he
  refine ⟨H, p, rfl, ?_, points, marks (fun i => (p i).here) points⟩
  intro T _ σ
  show (fun g : ∀ i, Hom H (J i) => Bijective fun x i => project (g i) σ x)
    (fun i => (p i).toHom)
  rw [hp]
  exact (Equiv.piCongrRight fun i : ι =>
    Sol.tensorEquiv (σ := (σ : K →+* T)) (A := (J i).A) (R := (J i).E)).bijective.comp (h.solve σ)

public theorem Camps.of_prerequisites [Tin] : Camps where
  product := hasCamp

end OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems
