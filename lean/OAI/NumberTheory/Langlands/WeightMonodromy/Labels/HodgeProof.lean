module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeConsequences
public import OAI.NumberTheory.Langlands.WeightMonodromy.GenericAPI.GenericAPI
public import OAI.NumberTheory.Langlands.Labelled
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.ArithmeticTheorem.Arithmetic
public import OAI.ArithmeticGeometry.Langlands.AvatarAPI.GlobalAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI

import OAI.NumberTheory.Langlands.Consequences
import OAI.NumberTheory.Langlands.WeightMonodromy.Labels.Recovery
import OAI.NumberTheory.Langlands.FRep.Exterior
import OAI.NumberTheory.Langlands.FRep.GeoFactors
import OAI.NumberTheory.Langlands.FRep.UnramifiedAt.FrobRes
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.RootBound
import OAI.ArithmeticGeometry.Langlands.SplitGenericBasic
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Proof of labelled recovery

* Derive the split-prime effectivity criterion from the arithmetic theorem,
  by passing to a Galois number field on which sufficiently many degree-one
  traces are integral up to a multiplier.
* If an effective representation has a zero label, generic nondivisibility
  of its first trace follows by the dichotomy; hence a unit slope.
* Now apply the minimum-label recovery argument and its exterior powers.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Labels

open ArithmeticGeometry.Langlands

open _root_.Filter Hodge.Weighted

variable [PeriodRings]
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
variable {X : FRep (QpBar p) (AbsGal F)}

omit [PeriodRings] in
private lemma trace_ss (v : FinPlace F) : X.ss.aFrobTrace v = X.aFrobTrace v := by
  simp only [FRep.aFrobTrace, X.char_ss]

variable [GeoAPI]

private lemma ok_ss (hx : X.Geometric) : X.ss.TraceOK :=
  ⟨hx.ss.isContinuous, hx.ss.finitelyRamified, X.semisimple_ss⟩


variable [GoodPrimeConsequences] [ArithmeticTheorem]

private lemma effective_of_many (hx : X.Geometric) {m : ℕ} (hm : 0 < m)
    (h : ∀ᶠ v in primeDensityPlaces F, IsIntegral ℤ (m * X.aFrobTrace v)) :
    X.Effective := by
  let i : AlgClosure ℚ →+* QpBar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨E, he, ht⟩ := GoodPrimeConsequences.traceField hx i
  obtain ⟨s, hnorm⟩ := GoodPrimeConsequences.weights hx
  obtain ⟨β, hb⟩ := ((s.finite_toSet).image fun w : ℤ ↦ (w : ℝ) / 2).bddAbove
  suffices X.ss.Effective by
    rwa [FRep.Effective, hx.ht_ss] at this
  refine (ArithmeticTheorem.bound (ok_ss hx) i E he m hm X.dim β ?_).2
  unfold FRep.TraceField at ht
  filter_upwards [h, ht.filter_mono primeDensityPlaces_le_degreeOne,
    hnorm.filter_mono (primeDensityPlaces_le_degreeOne.trans degreeOne_le_cofinite)]
    with v hi hfield hw
  obtain ⟨t, ht', e⟩ := hfield
  rw [trace_ss]
  refine ⟨t, ht', e, ?_, ?_⟩
  · rw [e, ← map_natCast i m, ← map_mul] at hi
    exact (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp hi
  refine (allNormLe_map_iff i).mp ?_
  rw [← e]
  apply FRep.bound_aFrobTrace_of_roots
  intro x hx'
  obtain ⟨w, hw', hnorm'⟩ := hw x hx'
  exact hnorm'.le.mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast v.one_lt_q.le) (hb ⟨w, hw', rfl⟩))


private lemma effective_of_split (hx : X.Geometric) {m : ℕ} (hm : 0 < m)
    (h : ∀ᶠ v in splitGenericPlaces F, IsIntegral ℤ (m * X.aFrobTrace v)) :
    X.Effective := by
  obtain ⟨K, _, _, j, -, h⟩ := eventually_splitGenericPlaces_powerSaving_iff.mp h
  let f := ClosureHom.of j
  have res : (X.galRes f).Effective := by
    refine effective_of_many (hx.galRes f) hm ?_
    filter_upwards [h.filter_mono primeDensityPlaces_le_powerSavingPlaces,
      (hx.finitelyRamified.eventually_aFrobTrace_galRes f).filter_mono
        primeDensityPlaces_le_degreeOne] with w hi e
    rw [e.1]
    exact hi
  intro τ a ha
  obtain ⟨σ, e⟩ := exists_extension_emb f.base τ
  exact res σ a (by rwa [hx.ht_galRes, e])

private lemma criterion (hx : X.Geometric)
    (l : Filter (FinPlace F)) (lower : splitGenericPlaces F ≤ l) (upper : l ≤ cofinite) :
    X.Effective ↔ ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in l, IsIntegral ℤ (m * X.aFrobTrace v) := by
  constructor
  · intro he
    refine ⟨1, Nat.one_pos, ?_⟩
    filter_upwards [(GoodPrimeConsequences.integral hx he).filter_mono upper] with v hi
    rw [Nat.cast_one, one_mul]
    exact FRep.integral_aFrobTrace_of_roots hi
  · rintro ⟨m, hm, h⟩
    exact effective_of_split hx hm (h.filter_mono lower)


variable [GenericAPI]

private lemma nondiv (hx : X.Geometric) (he : X.Effective) {τ} (hz : 0 ∈ X.ht τ) :
    ∀ᶠ v in splitGenericPlaces F, ¬IsIntegral ℤ (X.aFrobTrace v / v.q) := by
  let i : AlgClosure ℚ →+* QpBar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have he' : X.ss.Effective := by rwa [FRep.Effective, hx.ht_ss]
  obtain ⟨_, _, hb⟩ := GoodPrimeConsequences.integralBound hx.ss he' i
  have hd := (eventually_degreeOne (F := F)).filter_mono splitGenericPlaces_le_degreeOne
  cases GenericAPI.polar (ok_ss hx) hb with
  | inl h =>
    have he'' : (X.tate (-1)).Effective := by
      refine effective_of_split (hx.tate _) Nat.one_pos ?_
      filter_upwards [FinPlace.tendsto_splitGeneric.eventually h, hd,
        hx.eventually_good.filter_mono splitGenericPlaces_le_cofinite] with v hi hq hg
      specialize hi v rfl
      rw [trace_ss] at hi
      rwa [Nat.cast_one, one_mul, X.aFrobTrace_tate _ hg.1, hq, zpow_neg, zpow_one, ← div_eq_inv_mul]
    exact absurd (he'' τ (-1)
      (by rw [hx.ht_tate]; exact Multiset.mem_map.mpr ⟨0, hz, zero_add _⟩)) (by decide)
  | inr h =>
    filter_upwards [FinPlace.tendsto_splitGeneric.eventually h, hd] with v hi hq
    specialize hi v rfl
    rw [trace_ss] at hi
    rwa [hq]


private lemma attain (hx : X.Geometric) (he : X.Effective) {τ} (hz : 0 ∈ X.ht τ) :
    ∀ᶠ v in splitGenericPlaces F, ∃ t, v.p = t.q ∧ 0 ∈ slopes X v t := by
  let i : AlgClosure ℚ →+* QpBar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨E, _, ht⟩ := GoodPrimeConsequences.traceField hx i
  let : NumberField E := {}
  unfold FRep.TraceField at ht
  filter_upwards [nondiv hx he hz, ht.filter_mono splitGenericPlaces_le_degreeOne,
    eventually_degreeOne.filter_mono splitGenericPlaces_le_degreeOne,
    FinPlace.tendsto_splitGeneric.eventually (eventually_completelySplit_splitGeneric E),
    (GoodPrimeConsequences.integral hx he).filter_mono splitGenericPlaces_le_cofinite]
    with v hn ht' hq hs hi
  have esum : X.aFrobTrace v = (X.aFrobRoots v).sum := (X.sum_roots _).symm
  obtain ⟨a, ha, ea⟩ := ht'
  rw [esum] at ea hn
  obtain ⟨P, x, hx', ex⟩ := exists_padSlope_zero v hq hi (i.comp E.val.toRingHom)
    ⟨⟨a, ha⟩, ea.symm⟩ hs hn
  exact ⟨⟨v.p, P⟩, rfl, Multiset.mem_map.mpr ⟨x, hx', ex⟩⟩


private lemma laws (hx : X.Geometric) : Laws X where
  card := hx.ht_card
  tensor hy := ⟨hx.tensor hy, hx.ht_tensor hy⟩
  exterior m := ⟨hx.exterior m, hx.ht_exterior m⟩
  extension i := by
    let f := ClosureHom.of i
    refine ⟨_, hx.galRes f, rfl, hx.ht_galRes f, ?_⟩
    filter_upwards [eventually_degreeOne.filter_mono splitGenericPlaces_le_degreeOne,
      (tendsto_splitGenericPlaces_restrict f.base).eventually
        (hx.eventually_good.filter_mono splitGenericPlaces_le_cofinite)] with w hd hg
    change _ = X.aFrobRoots (w.restrict f.base)
    simpa [(FinPlace.degreeOne_restrict f.base hd).2] using
      hg.2.aFrobRoots_galRes f (w := w) rfl
  integral he := (GoodPrimeConsequences.integral hx he).filter_mono splitGenericPlaces_le_cofinite
  attain := attain hx
  field i := by
    obtain ⟨E, he, hf⟩ := GoodPrimeConsequences.field hx i
    exact ⟨E, he, hf.filter_mono splitGenericPlaces_le_cofinite⟩
  cm := by
    obtain ⟨_, hw⟩ := GoodPrimeConsequences.weights hx
    filter_upwards [hw.filter_mono splitGenericPlaces_le_cofinite] with v hw' x hx'
    obtain ⟨_, _, hn⟩ := hw' x hx'
    exact hn.mem_maximalCM_weil v.one_lt_q


variable [LocalWDData] [LocalWDTheory] [AvatarAPI]

open WeilDegree in
private lemma input : RecoveryInput := by
  refine ⟨fun hx ↦ laws hx, ?_⟩
  intro p hp F _ _ f w hf
  obtain ⟨Y, hy, hd, ht⟩ := AvatarAPI.exists_line hf
  refine ⟨Y, hy, hd, ht, ?_⟩
  filter_upwards [hy.eventually_good.filter_mono splitGenericPlaces_le_cofinite,
    eventually_split_splitGenericPlaces] with v hg hs
  have card : (Y.aFrobRoots v).card = 1 := (Y.card_roots _).trans hd
  obtain ⟨x, ex⟩ := Multiset.card_eq_one.mp card
  have char : (Y.wd v).r.char (frob _) = x := by
    rw [hy.wd_char_frob hg, show Y.aFrobTrace v = (Y.aFrobRoots v).sum from (Y.sum_roots _).symm,
      ex, Multiset.sum_singleton]
  intro t et τ hτ
  have e := congrArg Subtype.val et
  rw [slopes, ex, Multiset.map_singleton, ← char, AvatarAPI.slope hy hd t.P v e,
    hs.labelFiber_eq e hτ, Finset.expect_singleton, ht, Multiset.sum_singleton, deg_frob,
    Int.cast_one, one_mul]


variable [splitGeneric.NeBot]

private lemma recover (hx : X.Geometric) : ∀ᶠ v in splitGenericPlaces F, X.LabelledAt v := by
  have := input
  obtain ⟨_, hw⟩ := GoodPrimeConsequences.weights hx
  filter_upwards [recovery hx, hx.eventually_good.filter_mono splitGenericPlaces_le_cofinite,
    hw.filter_mono splitGenericPlaces_le_cofinite] with v h hg hw'
  refine ⟨hg, fun x hx' ↦ ?_, ?_⟩
  · obtain ⟨_, _, hn⟩ := hw' x hx'
    exact hn.1
  intro ℓ _ he P τ hτ
  subst ℓ
  exact h τ ⟨v.p, P⟩ rfl hτ

public theorem labelled [GoodPrimeTheorem] : LabelledAPI where
  recover := recover
  effective_iff := criterion
  descent hx _ _ h := by
    obtain ⟨_, hv, hm⟩ := ((recover hx).and (laws hx).cm).exists
    exact hv.descent hm h
  conjugate hx hs _ hw i _ _ h := by
    obtain ⟨_, hv, hn⟩ := ((recover hx).and ((GoodPrimeTheorem.simple hx hs).weight.filter_mono
      splitGenericPlaces_le_cofinite)).exists
    rw [hw, Rat.cast_intCast] at hn
    exact hv.conjugate hn i h
  compare hx _ _ _ hy _ _ h τ := by
    obtain ⟨_, hv, hv', hs⟩ := ((recover hx).and ((recover hy).and
      (h.filter_mono splitGenericPlaces_le_degreeOne))).exists
    exact hv.compare hv' hs τ

end OAI.NumberTheory.Langlands.WeightMonodromy.Labels

