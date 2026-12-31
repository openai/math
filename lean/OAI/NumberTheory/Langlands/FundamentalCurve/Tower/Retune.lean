module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pass
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.Langlands.FundamentalCurve.Readback
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.CalibersProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveScalarClosure.FieldAlg
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Tune
import OAI.NumberTheory.Langlands.ED.Standard.ClosureMirror

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Sites ED Forms Recovery HeckeLFunctions.Lift
open scoped ED.Standard Forms.Actual


/-- Coefficient assignment with prescribed Gaussian. -/
theorem coefficient_I {k : Type} [Field k] (can : Nonempty (Algebra K0 k))
    (i : k) (hi : i * i = -1) :
    ∃ _a : Algebra K0 k, algebraMap K0 k K0.I = i := by
  obtain ⟨a⟩ := can
  let φ := algebraMap K0 k
  rcases mul_self_eq_mul_self_iff.mp
    (show i * i = φ K0.I * φ K0.I by rw [hi, ← map_mul]; simp) with h | h
  · exact ⟨a,h.symm⟩
  have : K0.I ∉ Set.range (algebraMap ℚ K0) := by
    rintro ⟨q,hq⟩
    have : q*q = -1 := (algebraMap ℚ K0).injective (by rw [map_mul,hq]; simp)
    exact not_le_of_gt (neg_neg_of_pos zero_lt_one) (this ▸ mul_self_nonneg q)
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at this
  obtain ⟨σ,hσ⟩ := not_forall.mp this
  refine ⟨(φ.comp σ.toRingHom).toAlgebra, ?_⟩
  have : σ K0.I = -K0.I :=
    (mul_self_eq_mul_self_iff.mp (by rw [← map_mul]; simp)).resolve_left hσ
  change φ (σ K0.I) = i
  rw [this,map_neg,h]


attribute [local instance] enoughLocal HaveCurve.proved
attribute [local instance] recGalCompact recStabilizers

attribute [local instance] haveReadback haveComponent haveOmega Setup.HaveCalipers.proved

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
         {k : Type} [Field k] (e : Retag k B.k)


omit [B.R.NeutralTensor] in
include e in
theorem position_fields : IsAlgClosed B.k ∧ IsAlgClosed k ∧ Nonempty (Algebra K0 k) := by
  have : IsAlgClosed B.k :=
    letI := HaveScalarClosure.proved
    inferInstance
  let f : K0 →ₐ[ℚ] B.k := IsAlgClosed.lift
  exact ⟨inferInstance, IsAlgClosed.of_ringEquiv _ _ e.equiv.symm,
    ⟨(e.equiv.symm.toRingHom.comp f.toRingHom).toAlgebra⟩⟩

variable [Algebra K0 B.k] [Algebra K0 k] (T : Tower B) [T.Valid]

omit [B.R.NeutralTensor] in
theorem position_tune : ∃ neg, Nonempty (Retune.Tune e neg) := by
  have := (position_fields e).1
  have := (position_fields e).2.1
  exact ⟨_, Actual.tune_nonempty e⟩

omit [Algebra K0 k] in
theorem Level.xPermit (L : T.Level) (o : L.ground.Retained) :
    Permit L.xDeck L.onStack L.harmonic o L.divDeg :=
  L.permit_of_x (L.xSolo_any o)

theorem position {neg : Bool} (t : Retune.Tune e neg) :
    let L : T.Level := Level.full
    Pass (e.deck T.recDeck) (e.marks L.onStack) T.harmonic L.numbered L.divDeg ∧
    Pass (e.deck T.overDeck) (e.marks L.line) T.harmonic L.numbered L.divDeg ∧
    OffLaw T.harmonic.toHilbRep ∧ PicardFinite T.K ∧
    ∀ J : T.Level, Permit (e.deck J.xDeck) (e.marks J.onStack) J.harmonic J.numbered J.divDeg := by
  obtain ⟨x,c,off,fin⟩ := T.fare
  exact ⟨x.position t, c.position t, off, fin, fun J => (J.xPermit T _).position t⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
