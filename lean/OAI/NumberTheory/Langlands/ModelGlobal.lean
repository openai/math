module

public import OAI.NumberTheory.Langlands.ModelFinite
public import OAI.NumberTheory.Langlands.ModelsAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Transport

/-!
# Common models
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.Filter _root_.NumberField

/-- CM polynomial input. -/
class PolynomialFields [PeriodRings] [LocalWDData] : Prop where
  test {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.Semisimple → ∀ j, ∀ᶠ E in cmFilter (AlgClosure ℚ),
      X.PolynomialsOver j E

class StableBases : Prop where
  stable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (V : FRep K G) : V.IsContinuous → ∀ n, V.dim = n →
      ∃ b : Module.Basis (Fin n) K V, ∀ g i k, ‖V.toMatrix b g i k‖ ≤ 1

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.FRep

open Analysis.Langlands ArithmeticGeometry.Langlands

open _root_.NumberField _root_.Filter GaloisReciprocity

variable [PeriodRings] {F : Type} [Field F] [NumberField F]
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {k : AlgClosure ℚ →+* QpBar q}
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {K : Type} [NormedField K] [CompleteSpace K]
  {σ : E →+* K} {τ : K →+* QpBar q}

variable [GeoAPI] [LocalWDData] [LocalWDTheory]

theorem PolynomialsOver.iso (h : X.PolynomialsOver j E) (x : X.Geometric)
    {Z : FRep (QpBar p) (AbsGal F)} (e : X.Iso Z) : Z.PolynomialsOver j E where
  good v hv i := by
    rw [← charpoly_eq_of_char_eq e.char]
    exact h.good v (e.good_iff.mpr hv) i
  wd v g i := by
    have ew := x.wd_iso (e.geometric_iff.mp x) e v
    rw [← charpoly_eq_of_char_eq ew.r.char]
    exact h.wd v g i

theorem eventually_constituents [PolynomialFields] (x : X.Geometric) :
    ∀ᶠ E in cmFilter (AlgClosure ℚ), ∀ A : FRep (QpBar p) (AbsGal F),
      A.Simple → A.IsSubquotient X → A.PolynomialsOver j E := by
  have hf : ∀ᶠ E in cmFilter (AlgClosure ℚ), ∀ i ∈ X.factors, i.out.PolynomialsOver j E :=
    eventually_all_factors (P := fun Y => Y.PolynomialsOver j) fun _ s h =>
      PolynomialFields.test (x.of_subquotient h) s.semisimple j
  filter_upwards [hf] with E h A s ha
  have hi := (X.irr_mem_factors s).mpr ha
  exact (h _ hi).iso (x.of_subquotient ((X.mem_factors _).mp hi)) (out_cl A)

variable [PolynomialFields] [FieldEnlargement] [StableBases] [CompanionsTheorem]
  [CompanionsOperations] [PNT.FrobeniusDensity]

theorem eventually_modeled (x : X.Geometric) (s : X.Semisimple) :
    ∀ᶠ E : IntermediateField ℚ (AlgClosure ℚ) in cmFilter (AlgClosure ℚ),
      ∀ [NumberField E], X.Modeled j E := by
  filter_upwards [PolynomialFields.test x s j, eventually_constituents (j := j) x,
    FieldEnlargement.test x s j, eventually_descends (j := j) x s] with E h hc t d _
  refine ⟨h,hc _,⟨fun v => Classical.choice ?_⟩⟩
  let q := (resChar v.Comp).val
  obtain ⟨u⟩ : Nonempty (PEmbedding q v.Comp) := PEmbedding.nonempty_iff.mpr rfl
  obtain ⟨k,hk⟩ := extend_coeff (u.1.comp (algebraMap E v.Comp))
  let := normedAlgebraOfIsometry _ (isometry_pClosure v.Comp q rfl)
  let := u.1.toAlgebra
  have : IsScalarTower ℚ_[q] v.Comp (QpBar q) :=
    IsScalarTower.of_algebraMap_eq (fun z => ((PEmbedding.algHomEquiv u).commutes z).symm)
  have : IsGalois v.Comp (QpBar q) := IsGalois.tower_top_of_isGalois ℚ_[q] _ _
  obtain ⟨Y,c⟩ := CompanionsTheorem.exists_right x s j k
  have l : AtEmbedding k (algebraMap E v.Comp) (algebraMap v.Comp (QpBar q)) := ⟨u.2,hk⟩
  exact t.traces.model StableBases.stable c l (d c l)

theorem _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.commonModelsTheorem : CommonModelsTheorem where
  family := by
    intro F _ _ I _ p _ X j h s
    have ht : ∀ᶠ E : IntermediateField ℚ (AlgClosure ℚ) in cmFilter (AlgClosure ℚ),
        ∀ i, ∀ [NumberField E], (X i).Modeled (j i) E :=
      eventually_all.mpr fun i => eventually_modeled (h i) (s i)
    obtain ⟨E, he, hfin, hg, hc⟩ := (ht.and cmFilter_eventually).exists
    have : NumberField E := NumberField.of_module_finite ℚ E
    exact ⟨E, inferInstance, hg, hc, fun i => he i⟩

end OAI.NumberTheory.Langlands.FRep
