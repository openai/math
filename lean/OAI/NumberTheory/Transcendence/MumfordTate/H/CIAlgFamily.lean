module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgFamilySpec
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgMonomial
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCriterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSParam

/-!
# Family of smooth complete intersections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

section

variable {S T U : Scheme.{0}} {X₁ Y₁ : SFT S} {X₂ Y₂ : SFT T} {X₃ Y₃ : SFT U}
  {a : S ⟶ T} {b : T ⟶ U} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃}

private lemma factor {x : SFT.Cart (a ≫ b) X₁ X₃} {x₂ : SFT.Cart b X₂ X₃}
    {y₁ : SFT.Cart a Y₁ Y₂} {y₂ : SFT.Cart b Y₂ Y₃}
    (h : x.Comm (y₁.comp y₂) f₁ f₃) (h₂ : x₂.Comm y₂ f₂ f₃) :
    ∃ x₁ : SFT.Cart a X₁ X₂, x₁.Comm y₁ f₁ f₂ := by
  let l := x₂.pb.lift x.hom (X₁.π ≫ a) (by rw [x.over, Category.assoc])
  have e : l ≫ x₂.hom = x.hom := x₂.pb.lift_fst ..
  have p : l ≫ X₂.π = X₁.π ≫ a := x₂.pb.lift_snd ..
  refine ⟨⟨l, IsPullback.of_right (by rw [e]; exact x.pb) p x₂.pb⟩, ?_⟩
  change f₁.hom ≫ y₁.hom = l ≫ f₂.hom
  apply y₂.pb.hom_ext
  · rw [Category.assoc, Category.assoc, h₂.eq, ← Category.assoc l, e]
    exact h.eq
  · rw [Category.assoc, y₁.over, ← Category.assoc, f₁.over, Category.assoc, f₂.over, p]

end

namespace FamConstruction

open MvPolynomial Eqns

variable (P : Format) (K : Type) [Field K]

local notation "A" => MvPolynomial P.Coeffs K
local notation "G" => universal P K
local notation "V" => locus G

lemma smooth_spec : Smooth (Sp.map (C : K →+* A)) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap K A).Smooth
  exact RingHom.smooth_algebraMap.mpr {}

def baseObj : SchFT K where
  X := V
  π := (V).ι ≫ Sp.map C
  sft := by
    have := smooth_spec P K
    constructor

def total : SFT (V) := (G).scheme.baseChange (V).ι

def proj : total P K ⟶ PSpace.rel P.J V :=
  ((G).scheme.cart _).liftMap (PSpace.relCart _ _) (G).ι

lemma proj_comm :
    ((G).scheme.cart (V).ι).Comm (PSpace.relCart _ _) (proj P K) (G).ι :=
  SFT.Cart.comm_liftMap ..

lemma smooth_total : Smooth (total P K).π := by
  let c := (G).scheme.cart (V).ι
  refine Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x => ?_
  have h : (G).scheme.π (c.hom x) ∈ V := by
    erw [← Scheme.Hom.comp_apply, c.over, Scheme.Hom.comp_apply]
    exact Subtype.property _
  exact (((G).mem_locus _).mp h _ rfl).1.baseChange c.pb

variable {P K} {R : Type} [CommRing R] {f : Eqns P R}
  (p : K →+* R) (hf : f.Good)

def point : Sp R ⟶ (V) :=
  IsOpenImmersion.lift (V).ι (Sp.map (f.classify p)) (by
    rw [Scheme.Opens.range_ι]
    exact Set.range_subset_iff.mpr (((G).good_iff_map _ (f.universal_map_classify p)).mp hf))

lemma point_fac : point p hf ≫ (V).ι = Sp.map (f.classify p) :=
  IsOpenImmersion.lift_fac ..

lemma cart :
    ∃ c : SFT.Cart (point p hf) f.scheme (total P K),
      c.Comm (PSpace.relCart _ _) f.ι (proj P K) := by
  have h := (G).comm_cart (f.classify p) (f.universal_map_classify p)
  suffices ∃ c : SFT.Cart (point p hf ≫ (V).ι) f.scheme (G).scheme,
      c.Comm (PSpace.relCart _ _) f.ι (G).ι by
    rw [PSpace.relCart_comp] at this
    exact factor this.choose_spec (proj_comm P K)
  rw [point_fac]
  exact ⟨_,h⟩

variable (P K)

def fam : Family P K where
  U := baseObj P K
  smooth_U := by
    have := smooth_spec P K
    change Smooth ((V).ι ≫ Sp.map (C : K →+* A))
    infer_instance
  X := total P K
  smooth := smooth_total P K
  proper := MorphismProperty.of_isPullback ((G).scheme.cart (V).ι).pb (by infer_instance)
  ι := proj P K
  closedImmersion := MorphismProperty.of_isPullback (proj_comm P K).pb (by infer_instance)
  point p _ hf := point p hf
  point_over p f hf := by
    change point p hf ≫ (V).ι ≫ Sp.map C = Sp.map p
    rw [← Category.assoc, point_fac, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (f.classify_C p))
  cart p _ hf := (cart p hf).choose
  comm p _ hf := (cart p hf).choose_spec
  point_map a hp _ _ e hf hf' := by
    change Sp.map a ≫ point _ hf = point _ hf'
    rw [← cancel_mono (V).ι, Category.assoc, point_fac, point_fac,
      ← Sp.map_comp, comp_classify, hp, e]

public theorem arch (P : Format) : ∃ F : Family P ℂ, Continuous F.pt := by
  refine ⟨fam P ℂ, ?_⟩
  let W := (universal P ℂ).locus
  change Continuous (fun f : {f : Eqns P ℂ | f.Good} =>
    (⟨point (RingHom.id _) f.property⟩ : W.toScheme.pt ℂ))
  apply W.ι.isEmbedding_pt.continuous_iff.mpr
  refine (Sp.continuous_pt
    (x := fun f : {f : Eqns P ℂ | f.Good} => f.val.classify (RingHom.id _)) ?_).congr
    (fun f => Scheme.pt.ext (point_fac _ f.property).symm)
  intro q
  induction q using MvPolynomial.induction_on with
  | C => simpa only [classify_C] using continuous_const
  | add _ _ h h' => simp only [map_add]; exact h.add h'
  | mul_X _ c h =>
    simp only [map_mul, classify_X]
    exact h.mul ((continuous_apply c).comp
      ((coeffIso P ℂ).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val))

public theorem family (P : Format) (K : Type) [Field K] : Nonempty (Family P K) := ⟨fam P K⟩

end FamConstruction

/-- A good fiber sits over a basic open of goodness. -/
public theorem Eqns.good_basic {P : Format} {R K : Type} [CommRing R] [Field K]
    (f : Eqns P R) (a : R →+* K) (h : (f.map a).Good) :
    ∃ d : R, a d ≠ 0 ∧ ∀ {S : Type} [CommRing S] (b : R →+* S),
      IsUnit (b d) → (f.map b).Good := by
  obtain ⟨_, ⟨d,rfl⟩, hx, hs⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      ((f.good_iff_map _ rfl).mp h (IsLocalRing.closedPoint K)) f.locus.isOpen
  refine ⟨d, fun he => hx ?_, fun b hb => (f.good_iff_map _ rfl).mpr (fun y => hs ?_)⟩
  · change a d ∈ (IsLocalRing.closedPoint K).asIdeal
    exact he.symm ▸ Ideal.zero_mem _
  · exact fun h => y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hb)

open Eqns

public theorem familyParamOpen (P : Format) :
    VHS.ParamOpen {f : Eqns P ℂ | f.Good} := by
  refine ⟨_, coeffIso P ℂ, inferInstance, fun f hf => ?_⟩
  obtain ⟨d,hd,h⟩ := (universal P ℂ).good_basic (f.classify (RingHom.id _))
    (by rwa [universal_map_classify])
  have he (g : Eqns P ℂ) : g.classify (RingHom.id _) d =
      MvPolynomial.eval (coeffIso P ℂ g) d := by rfl
  refine ⟨d, by rwa [← he], fun g hg => ?_⟩
  have := h (g.classify (RingHom.id _)) (by rwa [he, isUnit_iff_ne_zero])
  rwa [universal_map_classify] at this

public theorem familyLine {P : Format} {f : Eqns P ℂ} (hf : f.Good) (δ : Eqns P ℂ) :
    ∃ A : IVHS.Param, (f.line δ A).Good := by
  let g := f.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • δ.map Polynomial.C
  have g0 : g.map (Polynomial.evalRingHom 0) = f := by
    dsimp [g]
    rw [map_add', map_smul', ← map_comp,
      show (Polynomial.evalRingHom (0:ℂ)).comp Polynomial.C = RingHom.id _ from by ext1; simp]
    simp
  obtain ⟨d,hd,h⟩ := g.good_basic (Polynomial.evalRingHom 0) (by rwa [g0])
  let A : IVHS.Param := ⟨d,hd⟩
  have := h (algebraMap _ A.R) A.line.d_unit
  dsimp [g] at this
  rw [map_add', map_smul', ← map_comp, ← map_comp] at this
  exact ⟨A,this⟩

public theorem FamilySpec.assemblyStep : FamilySpec where
  family := FamConstruction.family
  arch := FamConstruction.arch
  paramOpen := familyParamOpen
  isOpen P := (familyParamOpen P).isOpen
  isPreconnected P := (familyParamOpen P).isPreconnected
  line := familyLine

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
