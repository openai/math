module

public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.ProlongExists
public import OAI.NumberTheory.Langlands.TimeGroup.ConjAvg
public import OAI.NumberTheory.Langlands.TimeGroup.Unlambda
import OAI.NumberTheory.Langlands.UnlambdaLemmas

/-!
# Conjugacy-averaged place measures for intrinsic recovery
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve
open TimeGroup _root_.NumberField _root_.MeasureTheory Set

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- fc:rec:average. -/
def nu (v : Place F) : Measure (ZF K ι) :=
  unlambda (conjAvg (Prolong.std K ι v).fieldContact)

theorem nu_finite (v : Place F) : FiniteOffOne (nu K ι v) :=
  (finite_conjAvg _ (Prolong.std K ι v).good_fieldContact.finite).unlambda

variable {K} {ι}

theorem nu_eq (x : PlacePt K) (ι : ClosureHom ℚ F) :
    nu K ι (x.place ι) = conjAvg (unlambda (x.fieldContact ι)) := by
  let P := Prolong.std K ι (x.place ι)
  have h : conjAvg P.fieldContact = conjAvg (x.fieldContact ι) := by
    obtain ⟨z,hz⟩ := (PlacePt.place_eq_place ..).mp P.place.symm
    rw [Prolong.fieldContact, ← hz, PlacePt.fieldContact_smul, conjAvg_map_conj]
  rw [nu, h]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_conjAvg _ hf, unlambda, unlambda,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_conjAvg _ (by fun_prop)]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (by fun_prop)]
  simp

namespace Nu

variable (K) (ι)

/-- Elements stabilizing some point over v. -/
def tags (v : Place F) : Set (ZF K ι) :=
  {z | ∃ x : PlacePt K, x.place ι = v ∧ z ∈ x.DF ι}

/-- Elements stabilizing over v and over no other place. -/
def label (v : Place F) : Set (ZF K ι) :=
  tags K ι v \ ⋃ w, ⋃ (_ : w ≠ v), tags K ι w

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
theorem isClosed_tags (v : Place F) : IsClosed (tags K ι v) := by
  let s : Set (ZF K ι × (placeFiber K ι v)) :=
    {p | ZF.subtype K ι p.1 • p.2.val = p.2.val}
  have hs : IsClosed s := isClosed_eq (by fun_prop) (by fun_prop)
  have h : tags K ι v = Prod.fst '' s := by
    ext z
    constructor
    · rintro ⟨x,hx,hz⟩
      exact ⟨(z,⟨x,hx⟩),hz,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2,p.2.property,hp⟩
  have := isCompact_iff_compactSpace.mp (isCompact_placeFiber K ι v)
  rw [h]; exact isClosedMap_fst_of_compactSpace s hs

omit [HasContact K] in
theorem measurableSet_label (v : Place F) : MeasurableSet (label K ι v) :=
  (isClosed_tags ..).measurableSet.diff (.iUnion fun _ =>
    .iUnion fun _ => (isClosed_tags ..).measurableSet)

end Nu

end OAI.NumberTheory.Langlands.FundamentalCurve
