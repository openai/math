module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Dismantle
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Smooth.SmoothAPI
import OAI.NumberTheory.Langlands.TranslatesBasic
import OAI.NumberTheory.Langlands.TranslatesOps
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.GoodPrimeTrace
import OAI.NumberTheory.Langlands.PlacesRational

/-!
The input for the uniform estimate: an effective twist of an irreducible trace.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open FRep _root_.Filter PNT

variable {p : ℕ} [Fact p.Prime]
variable (ι : QpBar p →+* ℂ) (w : ℤ) (X : FRep (QpBar p) (AbsGal ℚ))

/-- Variant of `seq` parametrized by a ring homomorphism. -/
@[expose] public noncomputable def traceSeq (v : FinPlace ℚ) : ℂ :=
  ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι (X.aFrobTrace v)

private lemma seq_tate (n : ℤ) : traceSeq ι (w + 2*n) (X.tate n) =ᶠ[cofinite] traceSeq ι w X := by
  filter_upwards [tendsto_bigGoodPrime.eventually (eventually_cofinite_ne p)] with v hv
  have h : 0 < (v.q : ℝ) := (ideals ℚ).pos v
  have e : -(w : ℝ) / 2 = -((w + 2*n : ℤ) : ℝ) / 2 + n := by push_cast; ring
  rw [traceSeq, traceSeq, aFrobTrace_tate X n hv, map_mul, map_zpow₀, map_natCast, e,
    Real.rpow_add h, Real.rpow_intCast, mul_smul, @Complex.real_smul ((v.q : ℝ) ^ n),
    Complex.ofReal_zpow, Complex.ofReal_natCast]

variable {w X}

public lemma tate_line (n : ℤ) :
    traceSeq ι (2*n) (tateLine ℚ p n) =ᶠ[cofinite] 1 := by
  have h := seq_tate ι 0 1 n
  have : traceSeq ι 0 1 = 1 := by ext; simp [traceSeq, aFrobTrace, char_one]
  rw [zero_add, this] at h
  exact h

private lemma noTate.twist (h : noTate w X) (n : ℤ) :
    noTate (w+2*n) (X.tate n) := by
  intro k hk e
  change (X.tate n).Iso ((1 : FRep (QpBar p) (AbsGal ℚ)).tate k) at e
  have e' := e.tate (-n)
  rw [tate_tate, add_neg_cancel, tate_zero, tate_tate] at e'
  exact h (k + -n) (by omega) e'

variable [PeriodRings] [GeoAPI]

private lemma noTate.excludes (h : noTate w X) (hs : X.Simple) (hw : X.arithWeight = w) (j : ℤ) :
    ⇑(cycloPow ℚ p j) ∉ translateSpan X.char := by
  intro hm
  have e : X.Iso (tateLine ℚ p j) := by
    have q := translateRep_subquotient_copies X (LinearMap.trace _ X) (fun _ => rfl)
      X.finiteTranslates_char
    have hl := ((line_embeds_translateRep X.finiteTranslates_char _).mpr hm).trans
      (q.embeds (hs.semisimple.copies _))
    have pos := (simple_line _).embeds_iff.mp hl
    rw [homDim_copies_right, Nat.mul_pos_iff_of_pos_left hs.dim_pos] at pos
    exact ((simple_line _).homDim_pos_iff hs |>.mp pos).symm
  rw [e.arithWeight, arithWeight_tateLine] at hw
  exact h j (by exact_mod_cast hw.symm) e

variable [GoodPrimeTheorem]

/-- Ready for the smooth theorem with fixed cyclotomic exclusion and
one normalized target sequence `a`. β here is half-weight after twisting. -/
@[expose] public def Prepared (p : ℕ) [Fact p.Prime] (a : FinPlace ℚ → ℂ) : Prop :=
  ∃ (f : AbsGal ℚ → QpBar p) (i : AlgClosure ℚ →+* QpBar p)
    (E : IntermediateField ℚ (AlgClosure ℚ)) (t : FinPlace ℚ → E)
    (C β : ℝ) (σ : AlgClosure ℚ →+* ℂ), FrobeniusFunction f ∧
    (∀ j : ℕ, ⇑(cycloPow ℚ p j) ∉ translateSpan f) ∧
    FiniteDimensional ℚ E ∧ 0 ≤ β ∧
    (∀ᶠ v in cofinite, f v.aFrob = i (t v) ∧ IsIntegral ℤ (t v) ∧
      AllNormLe (t v) (C * (v.q : ℝ) ^ β)) ∧
    (∀ᶠ v in cofinite, a v = ((v.q : ℝ) ^ (-β)) • σ (t v))

private lemma prep (hs : X.Simple) (hg : X.Geometric) (he : X.Effective)
    (hw : X.arithWeight = w) (hn : noTate w X)
    (a : FinPlace ℚ → ℂ) (ha : traceSeq ι w X =ᶠ[cofinite] a) :
    Prepared p a := by
  let i := (ClosureHom.of (algebraMap ℚ ℚ_[p])).bar
  obtain ⟨E,b⟩ := (GoodPrimeTheorem.simple hg hs).integralBound he i
  rw [hw, Rat.cast_intCast] at b
  have := b.finite
  obtain ⟨C,-,h⟩ := b.bound
  rw [eventually_degreeOne_iff] at h
  have : ∀ᶠ v : FinPlace ℚ in cofinite, ∃ t : E, X.char v.aFrob = i t ∧
      IsIntegral ℤ t ∧ AllNormLe t (C * (v.q : ℝ)^((w : ℝ)/2)) := by
    filter_upwards [h] with v hv
    obtain ⟨t, ht, eq, hi, hn⟩ := hv v.q_rat
    exact ⟨⟨t,ht⟩, eq, (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp hi,
      (allNormLe_map_iff E.val).mp hn⟩
  obtain ⟨t,ht⟩ := this.choice
  have hf : FrobeniusFunction X.char := .of_char hg.isContinuous hg.finitelyRamified
  refine ⟨_,i,E,t,C,_,ι.comp i,hf,(fun j => hn.excludes hs hw j),
    b.finite,b.nonneg,ht,?_⟩
  filter_upwards [ha, ht] with v hv ht
  rw [← hv, traceSeq, aFrobTrace, ht.1, neg_div]
  rfl

public theorem prepare (hs : X.Simple) (hg : X.Geometric)
    (hw : X.arithWeight = w) (hn : noTate w X) :
    Prepared p (traceSeq ι w X) := by
  obtain ⟨n,he⟩ := hg.exists_effective_tate
  have : (X.tate n).arithWeight = (w + 2*n : ℤ) := by
    rw [hg.arithWeight_tate hs.dim_pos.ne', hw]
    push_cast
    rfl
  exact prep ι (hs.twist _) (hg.tate n) he this (hn.twist n) _ (seq_tate ι w X n)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
