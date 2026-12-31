module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Matrix
public import OAI.NumberTheory.Langlands.Endpoint
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.WeightMonodromy.Buoy.TraceTransfer
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.RootBound
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Common component field

P7 constituents, supplement lem:components. For the entire family tested
against a reference as in `TraceIndependence`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Buoy

set_option autoImplicit false

open Degree Module

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Field fixed by the kernel of the component quotient
of matrix monodromy (Zariski closure after choosing a basis). -/
def componentField (X : FRep (QpBar p) (AbsGal F)) (b : Basis n (QpBar p) X) :
    IntermediateField F (AlgClosure F) :=
  IntermediateField.fixedField (quotient X b).ker

/-- Supplement to `TraceIndependence`: same hypotheses, independence
of the component field (including choice of basis); recognition conclusions
after restriction. For coefficients see also `FRep.Recognized.coeff`. -/
def Common : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (a : FRep.TraceMember F) (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ),
  (a.X.ArithmeticBound a.ι E β ∨ a.X.SparseArithmeticBound a.ι E β) →
  Tested a a ∧
  ∃ C, ∀ i, Tested a i →
    (∀ {m : Type} [Fintype m] [DecidableEq m] (b : Basis m (QpBar i.p) i.X),
      componentField i.X b = C ∧
      ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
        connected (i.X.galRes f) b = connected i.X b ∧
        componentField (i.X.galRes f) b = IntermediateField.adjoin K (f.bar '' C)) ∧
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
      (i.X.galRes f).TraceOK ∧ (i.X.galRes f).Recognized i.ι E β ∧
      ∀ j, Tested a j → (i.X.galRes f).RecognizedPair i.ι (j.X.galRes f) j.ι

variable {X : FRep (QpBar p) (AbsGal F)}

open InfiniteGalois

section Galois

variable (b : Basis n (QpBar p) X)

/-- The quotient is continuous onto the component group (discrete). -/
theorem quotient_properties (h : X.IsContinuous) :
    Function.Surjective (quotient X b) ∧ ∀ s, IsOpen (quotient X b ⁻¹' s) :=
  ⟨pi_surj _, fibers_open _ (continuous_mat X b h)⟩

private lemma open_ker (h : X.IsContinuous) :
    IsOpen ((quotient X b).ker : Set (AbsGal F)) :=
  (quotient_properties b h).2 {1}

variable [NumberField F]

theorem fixing (h : X.IsContinuous) :
    (componentField X b).fixingSubgroup = (quotient X b).ker :=
  fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ (open_ker b h)⟩

theorem finite_galois (h : X.IsContinuous) :
    FiniteDimensional F (componentField X b) ∧ IsGalois F (componentField X b) := by
  rw [← isOpen_and_normal_iff_finite_and_isGalois, fixing b h]
  exact ⟨open_ker b h, inferInstance⟩

/-- Components identify with the Galois group, compatibly with restriction. -/
theorem identified (h : X.IsContinuous) :
    ∃ e : comps X b ≃* Gal(componentField X b/F),
      ∀ (σ : AbsGal F) (x : componentField X b), (e (quotient X b σ) x).val = σ x.val := by
  let H : ClosedSubgroup (AbsGal F) :=
    ⟨(quotient X b).ker, Subgroup.isClosed_of_isOpen _ (open_ker b h)⟩
  have : H.toSubgroup.Normal := inferInstanceAs ((quotient X b).ker.Normal)
  let e := QuotientGroup.quotientKerEquivOfSurjective _ (quotient_properties b h).1
  refine ⟨e.symm.trans (normalAutEquivQuotient H), fun σ x => ?_⟩
  change (normalAutEquivQuotient H (e.symm (e σ)) x).val = _
  rw [e.symm_apply_apply, normalAutEquivQuotient_apply]
  exact AlgEquiv.restrictNormalHom_apply _ _ _

end Galois

variable [NumberField F]

section Restriction

variable (b : Basis n (QpBar p) X)
variable {K : Type} [Field K] [NumberField K] (f : ClosureHom F K)

open LAG in
theorem connected_galRes : connected (X.galRes f) b = connected X b := by
  apply GM.idComp_eq
  · apply zClosure_mono
    rintro _ ⟨g, rfl⟩
    exact ⟨f.galMap g, Units.ext rfl⟩
  intro y hy
  let x : hull X b := ⟨y, GM.idComp_le hy⟩
  have hm := component_cover (mat X b) (x := x) (f.isOpen_range f.finite)
    f.range.one_mem (by rw [map_one, proj_one]; exact hy)
  refine zClosure_mono ?_ hm
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨g, Units.ext rfl⟩

omit [NumberField F] [NumberField K] in
private lemma fixes_adjoin (C : IntermediateField F (AlgClosure F)) (σ : AbsGal K) :
    σ ∈ (IntermediateField.adjoin K (f.bar '' C)).fixingSubgroup ↔
      f.galMap σ ∈ C.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    apply f.bar.injective
    rw [f.bar_galMap]
    exact h _ (IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩)
  intro h x hx
  let i := (IntermediateField.adjoin K (f.bar '' C)).val
  suffices e : σ.toAlgHom.comp i = i by
    exact DFunLike.congr_fun e ⟨x, hx⟩
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨y, hy, rfl⟩
  change σ (f.bar y) = f.bar y
  rw [← f.bar_galMap, h y hy]

omit [NumberField F] in
private lemma mem_kernel (g : AbsGal F) :
    g ∈ (quotient X b).ker ↔ mat X b g ∈ connected X b :=
  proj_one (lift _ (mat X b) g)

theorem componentField_galRes (h : X.IsContinuous) :
    componentField (X.galRes f) b = IntermediateField.adjoin K (f.bar '' componentField X b) := by
  have inv : Function.LeftInverse _ (IntermediateField.fixingSubgroup (F := K) (E := AlgClosure K)) :=
    fun L => fixedField_fixingSubgroup L
  apply inv.injective
  ext σ
  have e : mat (X.galRes f) b σ = mat X b (f.galMap σ) := Units.ext rfl
  rw [fixes_adjoin, fixing _ (h.galRes f), fixing b h, mem_kernel, mem_kernel, e,
    connected_galRes]

end Restriction

omit [NumberField F] in
private lemma spectrum (b : Basis n (QpBar p) X) (g : AbsGal F) :
    (GM.taut (hull X b)).roots (lift _ (mat X b) g) = X.roots g :=
  (congrFun (X.iso_ofMatrix b).roots g).symm

open FRep

private theorem same [PNT.FrobeniusDensity] {i j : TraceMember F}
    (h : i.X.RecognizedPair i.ι j.X j.ι)
    {m : Type} [Fintype m] [DecidableEq m]
    (b : Basis n (QpBar i.p) i.X) (c : Basis m (QpBar j.p) j.X) :
    componentField i.X b = componentField j.X c := by
  let S := {v | SameRoots i.ι j.ι (i.X.aFrobRoots v) (j.X.aFrobRoots v)}
  have d := PNT.FrobeniusDensity.dense_arithmetic (s := S)
    (degreeOne_le_cofinite (h.eventually_roots i.ok.2 j.ok.2))
  unfold componentField quotient
  congr 1
  refine ker_pi_eq (ι := i.ι) (ι' := j.ι) (continuous_mat _ _ i.ok.1)
    (continuous_mat _ _ j.ok.1) d ?_
  rintro _ ⟨v, hv, g, rfl⟩
  rw [spectrum, spectrum, roots_conj, roots_conj]
  exact hv

theorem of_recognition [RecognitionTheorem] [PNT.FrobeniusDensity] : Common := by
  intro F _ _ a E β h
  have r := h.elim (RecognitionTheorem.arithmetic a.ok) (RecognitionTheorem.sparse a.ok)
  have t {i} (hi : Tested a i) : a.X.SameTrace a.ι i.X i.ι := by
    rcases hi with ha | hs
    · exact ha
    · exact (RecognitionTheorem.compare a.ok i.ok r hs).sameTrace a.ok.2 i.ok.2
  refine ⟨Or.inl (r.traceField a.ok.2).sameTrace, componentField a.X (finBasis _ _),
    fun i hi => ⟨?_, ?_⟩⟩
  · intro m _ _ b
    rw [same (RecognitionTheorem.pair a.ok i.ok r (t hi)) _ b]
    exact ⟨rfl, fun f => ⟨connected_galRes b f, componentField_galRes b f i.ok.1⟩⟩
  · intro K _ _ f
    have ri := RecognitionTheorem.galRes i.ok
      (RecognitionTheorem.transfer a.ok i.ok r (t hi)) f
    exact ⟨i.ok.galRes f, ri, fun j hj =>
      RecognitionTheorem.pair (i.ok.galRes f) (j.ok.galRes f) ri
        (((t hi).symm.trans (t hj)).galRes f i.ok.2 j.ok.2)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Buoy
