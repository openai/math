module

public import OAI.NumberTheory.Langlands.WeightMonodromy.CompareAPI
public import OAI.NumberTheory.Langlands.TraceSpectra
import OAI.NumberTheory.Langlands.FRep.TestJordan
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Polynomial tests (thm:J)

This comparison allows denominators and only needs polynomial bounds.
The headline recognition uses only the integral case of the comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy

open _root_.Filter Polynomial

/-- Some positive integer denominator; same bound on denominator and
on all archimedean absolute values of the cleared numerator. -/
def Clears {K : Type} [Field K] [CharZero K] (x : K) (B : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ↑m ≤ B ∧ IsIntegral ℤ (m * x) ∧ AllNormLe (m * x) B

lemma Clears.mono {K : Type} [Field K] [CharZero K] {x : K} {B C}
    (h : Clears x B) (e : B ≤ C) : Clears x C := by
  obtain ⟨m,hm,hb,hi,hx⟩ := h
  exact ⟨m, hm, hb.trans e, hi, hx.mono e⟩

namespace Chorus

variable {F : Type} [Field F] [NumberField F]
  {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {I I' : Type} [Fintype I] [Fintype I']
  (c : Chorus (QpBar p) (AbsGal F) I) (ι : AlgClosure ℚ →+* QpBar p)
  (c' : Chorus (QpBar p') (AbsGal F) I') (ι' : AlgClosure ℚ →+* QpBar p')

def PolyMatches (l : Filter (FinPlace F)) : Prop :=
  ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
    ∃ β C : ℝ, 0 ≤ β ∧ 0 ≤ C ∧ ∀ᶠ v in l, ∃ t ∈ E,
      c.char v.aFrob = ι t ∧ c'.char v.aFrob = ι' t ∧ Clears t (C * (v.q : ℝ) ^ β)

def PolySample : Prop :=
  ∃ S u, SampleSet S u ∧ c.PolyMatches ι c' ι' (cofinite ⊓ 𝓟 S)

lemma rank_translations (v : FinPlace F) (f) :
    c.rank ι v f = c.translations.testRank v.aFrob (f.map ι) := by
  simp [rank, translations, FRep.testRank_pi, FRep.testRank_copies]

variable {c ι c' ι'}

lemma Matches.poly {l} (h : c.Matches ι c' ι' l) : c.PolyMatches ι c' ι' l := by
  obtain ⟨E,hE,β,C,hβ,hC,h⟩ := h
  refine ⟨E,hE,β,C+1,hβ,by positivity,?_⟩
  filter_upwards [h] with v ⟨t,ht,h₁,h₂,hi,hx⟩
  refine ⟨t,ht,h₁,h₂,1,one_pos,?_,?_⟩
  · rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_rpow (by exact_mod_cast v.one_lt_q.le) hβ)
  rw [Nat.cast_one, one_mul]
  exact ⟨hi, hx.mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

lemma ok_of_simple (h : ∀ i, (c.V i).Simple) (hd : Pairwise fun i j => ¬ (c.V i).Iso (c.V j))
    (hn : ∀ i, c.a i ≠ 0) (hc : ∀ i, (c.V i).IsContinuous)
    (hr : ∀ i, (c.V i).FinitelyRamified) : c.OK :=
  ⟨⟨FRep.span_range_simple _ h hd, fun i => (h i).dim_pos, hn⟩, hc, hr⟩

open FinPlace in
private lemma jointly (h : c.OK) (h' : c'.OK) : ∃ v, c.Good v ∧ c'.Good v := by
  have e : ∀ᶠ w in cofinite, w.absRamIdx = 1 ∧
      (∀ i, (c.V i).UnramifiedAt w) ∧ ∀ i, (c'.V i).UnramifiedAt w := by
    filter_upwards [almost_every_ramIdx (algebraMap ℚ F),
      eventually_all.mpr h.ram, eventually_all.mpr h'.ram]
    intro w hw h₁ h₂
    rw [ramIdxOf_algebraMap, ramIdx_rat] at hw
    exact ⟨hw, h₁, h₂⟩
  obtain ⟨p,hp⟩ := ((eventually_cofinite.mp e).image FinPlace.p).exists_notMem
  obtain ⟨v,rfl⟩ := p_surjective (K := F) p
  have good (w : FinPlace F) (hw : w.p.val = v.p.val) : w.absRamIdx = 1 ∧
      (∀ i, (c.V i).UnramifiedAt w) ∧ ∀ i, (c'.V i).UnramifiedAt w :=
    Classical.byContradiction fun hn => hp ⟨w, hn, Subtype.ext hw⟩
  exact ⟨v, fun w hw => (good w hw).imp_right And.left,
    fun w hw => (good w hw).imp_right And.right⟩

end Chorus

structure JTests : Prop where
  eq {F : Type} [Field F] [NumberField F]
    {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    {I I' : Type} [Fintype I] [Fintype I']
    {c : Chorus (QpBar p) (AbsGal F) I} {ι : AlgClosure ℚ →+* QpBar p}
    {c' : Chorus (QpBar p') (AbsGal F) I'} {ι' : AlgClosure ℚ →+* QpBar p'}
    (h : c.OK) (h' : c'.OK) (hs : c.PolySample ι c' ι')
    {v} (hv : c.Good v) (hv' : c'.Good v) (f : Polynomial (AlgClosure ℚ)) :
    c.translations.testRank v.aFrob (f.map ι) = c'.translations.testRank v.aFrob (f.map ι')

namespace JTests

theorem rank (j : JTests) : Trace.RankJ := by
  constructor
  intro F _ _ p p' _ _ I I' _ _ c ι c' ι' h h' hs v hv hv' f
  obtain ⟨_,_,hu,hm⟩ := hs
  rw [Chorus.rank_translations, Chorus.rank_translations]
  exact j.eq h h' ⟨_,_,hu,hm.poly⟩ hv hv' f

variable {F : Type} [Field F] [NumberField F]
    {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    {I I' : Type} [Fintype I] [Fintype I']
    {c : Chorus (QpBar p) (AbsGal F) I} {ι : AlgClosure ℚ →+* QpBar p}
    {c' : Chorus (QpBar p') (AbsGal F) I'} {ι' : AlgClosure ℚ →+* QpBar p'}

theorem dim (j : JTests) (h : c.OK) (h' : c'.OK) (hs : c.PolySample ι c' ι') :
    c.translations.dim = c'.translations.dim := by
  obtain ⟨v,hv,hv'⟩ := Chorus.jointly h h'
  simpa only [Polynomial.map_one, FRep.testRank_one] using j.eq h h' hs hv hv' 1

theorem jordan (j : JTests) (h : c.OK) (h' : c'.OK) (hs : c.PolySample ι c' ι')
    {v} (hv : c.Good v) (hv' : c'.Good v)
    (halg : ∀ x ∈ c.translations.roots v.aFrob, x ∈ Set.range ι) :
    SameJordan ι ι' (c.translations.ρ v.aFrob) (c'.translations.ρ v.aFrob) :=
  FRep.sameJordan_of_testRank _ _ _ _ _ _ halg (j.eq h h' hs hv hv')

end JTests

end OAI.NumberTheory.Langlands.WeightMonodromy
