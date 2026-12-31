module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeConsequences
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.FactorBounds
import OAI.NumberTheory.Langlands.GoodPrimeTrace
import OAI.NumberTheory.Langlands.FRep.Weight
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Good-prime consequences for nonsimple representations
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open _root_.Filter

variable [PeriodRings] [GeoAPI] [GoodPrimeTheorem]

namespace Good

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}

private lemma field (hg : X.Geometric) (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
      ∀ᶠ v in cofinite, RootsOver ι E (X.aFrobRoots v) :=
  X.field_frob_roots _ _ fun _ sq hs =>
    (GoodPrimeTheorem.simple (hg.of_subquotient sq) hs).field ι

private lemma weights (hg : X.Geometric) :
    ∃ s : Finset ℤ, ∀ᶠ v in cofinite, ∀ x ∈ X.aFrobRoots v, ∃ w ∈ s,
      HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2)) := by
  apply X.label_frob_roots
  intro Y sq hs
  have h := GoodPrimeTheorem.simple (hg.of_subquotient sq) hs
  obtain ⟨w,hw⟩ := h.weight_int
  exact ⟨w, h.goodWeight hw⟩

private lemma integral (hg : X.Geometric) (he : X.Effective) :
    ∀ᶠ v in cofinite, ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x :=
  X.all_frob_roots _ (fun _ x => IsIntegral ℤ x) fun _ sq hs =>
    (GoodPrimeTheorem.simple (hg.of_subquotient sq) hs).integral (he.of_subquotient hg sq)

private lemma goodWeight_iff (hg : X.Geometric) {w : ℤ} :
    X.GoodWeight w ↔
      ∀ Y : FRep _ _, Y.Simple → Y.IsSubquotient X → Y.arithWeight = w := by
  constructor
  · intro hw Y hs sq
    have h := GoodPrimeTheorem.simple (hg.of_subquotient sq) hs
    obtain ⟨i,hi⟩ := h.weight_int
    rwa [(hw.of_isSubquotient sq).unique (h.goodWeight hi) hs.dim_pos]
  · intro ha
    apply X.all_frob_roots
    exact fun Y sq hs =>
      (GoodPrimeTheorem.simple (hg.of_subquotient sq) hs).goodWeight (ha Y hs sq)

private lemma traceField (hg : X.Geometric) (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧ X.TraceField ι E :=
  let ⟨E,fd,h⟩ := field hg ι
  ⟨E, fd, FRep.traceField_of_rootsOver (h.filter_mono degreeOne_le_cofinite)⟩

private lemma integralBound (hg : X.Geometric) (he : X.Effective)
    (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E, ∃ α : ℕ, X.IntegralBound ι E α := by
  obtain ⟨E,fd,ht⟩ := traceField hg ι
  obtain ⟨s,hs⟩ := weights hg
  obtain ⟨M,hM⟩ := s.bddAbove
  obtain ⟨n,hn⟩ := exists_nat_ge ((M : ℝ)/2)
  refine ⟨E, n, FRep.integralBound_iff.mpr
    ⟨fd, by positivity, ht, X.dim, by positivity, ?_⟩⟩
  refine Eventually.filter_mono degreeOne_le_cofinite ?_
  filter_upwards [hs, integral hg he] with v hv hi
  rw [Nat.cast_one, one_mul]
  refine ⟨FRep.integral_aFrobTrace hi, FRep.bound_aFrobTrace (fun x hx => ?_)⟩
  obtain ⟨w,hw,ha⟩ := hv x hx
  have h : (w:ℝ) ≤ M := by exact_mod_cast hM hw
  refine ha.le.mono (Real.rpow_le_rpow_of_exponent_le ?_ (by linarith))
  exact_mod_cast v.one_lt_q.le

end Good

theorem derive_goodPrimeConsequences : GoodPrimeConsequences where
  field := Good.field
  weights := Good.weights
  integral := Good.integral
  goodWeight_iff := Good.goodWeight_iff
  traceField := Good.traceField
  integralBound := Good.integralBound

theorem derive_awayConsequences [LocalWDData] [AwayTheorem] : AwayConsequences where
  field {F} _ _ {p} _ {X} hg ι :=
    X.field_frob_roots (𝓟 {v | X.Good v}) ι (by
      intro Y sq hs
      obtain ⟨E,fd,h⟩ := (AwayTheorem.away (hg.of_subquotient sq) hs).field ι
      exact ⟨E, fd, fun v hv => h v (FRep.Good.of_subquotient hv sq)⟩)
  weights {F} _ _ {p} _ {X} hg :=
    X.label_frob_roots (𝓟 {v | X.Good v})
      (fun v x w => HasAllNorm x ((v.q : ℝ) ^ (((w:ℤ) : ℝ)/2))) (by
        intro Y sq hs
        have hy := hg.of_subquotient sq
        obtain ⟨w,hw⟩ := (GoodPrimeTheorem.simple hy hs).weight_int
        refine ⟨w, fun v hv => ?_⟩
        simpa [hw] using (AwayTheorem.away hy hs).weight v (FRep.Good.of_subquotient hv sq))
  integral {F} _ _ {p} _ {X} hg he :=
    X.all_frob_roots (𝓟 {v | X.Good v}) (fun _ x => IsIntegral ℤ x)
      fun _ sq hs v hv => (AwayTheorem.away (hg.of_subquotient sq) hs).integral
        (he.of_subquotient hg sq) v (FRep.Good.of_subquotient hv sq)
  weight {F} _ _ {p} _ {X} hg {w} hw :=
    X.all_frob_roots (𝓟 {v | X.Good v})
      (fun v x => HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ)/2))) fun Y sq hs v hv => by
        have e := (Good.goodWeight_iff hg).mp hw Y hs sq
        simpa [e] using (AwayTheorem.away (hg.of_subquotient sq) hs).weight v
          (FRep.Good.of_subquotient hv sq)

end OAI.NumberTheory.Langlands.WeightMonodromy
