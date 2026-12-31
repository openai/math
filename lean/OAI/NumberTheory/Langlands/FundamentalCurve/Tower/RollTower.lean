module

import OAI.NumberTheory.Langlands.LieAlg.LieExp
public import OAI.NumberTheory.Langlands.Roll.Records
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.ArtinBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Deck
import OAI.NumberTheory.Langlands.Reel.Focal
public import OAI.NumberTheory.Langlands.ArtinPrime

/-!
# Energies at arithmetic levels
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open MeasureTheory.Langlands
open ArithmeticIntersections Wave TimeGroup Analysis.Langlands.Age _root_.MeasureTheory _root_.Filter Set

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

lemma logTail [HaveWave] [HaveTails] (q : LieQuotient T.K) :
    LogTail (omega q.G) := by
  rw [← (push q).omega_eq]
  exact Tails.bound q


/-- The mode measure at a level. -/
@[expose] def track (q : LieQuotient T.K) :=
  modeMeasure (T.motion q).retainedᶜ (T.motion q).law

omit [B.Valid] [T.Valid] in
lemma mass_track [HaveLevelWave] (q : LieQuotient T.K) (ρ) :
    mass (track q) ρ = freq ρ := (freq_lie q ρ).symm

section
variable [HaveWave] [HaveTails] [HavePureJump] [WaveTheory.{0}]

lemma lawful (q : LieQuotient T.K) : Lawful (track q) (omega q.G) :=
  (motion_wave q).lawful (HavePureJump.level (Valid.level _)) (logTail q)

variable (T) in
private theorem hasDeck :
    ∃ S : Roll T.K, ∀ q, (S.score q).Hears (track q) := by
  choose s e v using fun q : LieQuotient T.K => (lawful q).exists_score
  refine ⟨⟨s,v,fun {q r} h => deck_compatible (e q) (e r) (v q) (v r) _ _ (fun X => ?_)⟩, e⟩
  rw [mass_track,mass_track]
  exact (push_le h).freq_eq _ _ (fun k => X.char_comp _ _ _)

end

variable [HaveRestoration] {S : Roll T.K}

private theorem grounded (q : LieQuotient T.K) (O : Origins T.K) :
    ∀ᶠ p in cofinite, p ∉ (T.motion q).retainedᶜ →
      ∀ᵐ g ∂(T.motion q).law p, IsConj g (q.proj (O.lift p)) :=
  Eventually.of_forall fun p hp => T.motion_ae_isConj q (not_not.mp hp) (O.rational p)


theorem records_iff [HaveLevelWave] : S.Records ↔ ∀ q, (S.score q).Hears (track q) := by
  constructor
  · intro h q
    exact h q _ (motion_wave q).spectrum (grounded q (Classical.ofNonempty))
  intro h q O s μ sp e f
  rw [modeEnergy,sp.sync (motion_wave q).spectrum _ e (grounded q O)]
  exact h q f

theorem records_atoms [HaveWave] [HaveTails] [HavePureJump] [WaveTheory.{0}] (s : S.Records) (q) : (S.score q).Atoms freq := by
  rw [← funext (mass_track q)]
  exact (records_iff.mp s q).atoms (lawful q).point


variable [StabProjection T.K] [PNT.DiscBound] {C : Reel T.K} {O : Origins T.K}
  {ℓ : Nat.Primes}

private lemma rd (r : C.Realizes O) (v : C.Quality ℓ) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ k, PNT.logRD (C.F k) ≤ d * (1+k) := by
  let s := v.cofinite.toFinset
  let a : ℝ := ∑ p ∈ s, Real.log (p:ℕ)
  obtain ⟨c,hc⟩ := v.growth
  refine ⟨|c|+|a|,by positivity,fun k => ?_⟩
  have u : UnramifiedOutside (C.F k) s := by
    intro p hp
    have g : p.p ∈ C.good := by simpa [s] using hp
    have h := r.good g k
    rw [Reel.q,LieQuotient.kernel_sup,
      show FinPlace.ratEquiv.symm p.p = p from FinPlace.ratEquiv.symm_apply_apply p] at h
    exact (goodPrime_artin_iff T.K ..).mp fun x e y i => (h x e y i).2
  refine (PNT.DiscBound.upper u).trans ?_
  rw [add_mul]
  exact add_le_add ((hc k).trans (by gcongr; exact le_abs_self c))
    ((le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg _) (by simp)))


variable [HaveWave] [HaveTails] [ArtinBound T.K]

private theorem tail (r : C.Realizes O) (v : C.Quality ℓ) (L : ℝ) :
    ∃ D, 0 ≤ D ∧ ∀ k, (C.near k).Tail (omega (C.G k)) L D k := by
  obtain ⟨d,d0,d'⟩ := rd r v
  obtain ⟨a,a0,A⟩ := ArtinBound.bound (K := T.K) L
  obtain ⟨b,b0,B⟩ := logTail C.base L
  refine ⟨d+a+b,by positivity,fun k t ht => ?_⟩
  have one : (1 : TimeGroup C.base.G) ∈ expBox t :=
    ⟨by simpa using ht.1.le,0,by simpa using ht.1.le,LieAlg.exp_zero⟩
  have n := PNT.logRD_nonneg (C.F k)
  have l : 0 ≤ Real.log (2/t) :=
    Real.log_nonneg ((one_le_div ht.1).mpr (ht.2.trans (by norm_num)))
  have ar : ENNReal.ofReal (b * Real.log (2/t)) + ENNReal.ofReal (PNT.logRD (C.F k) + a) ≤
      ENNReal.ofReal ((d+a+b)*(1+k+Real.log (2/t))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : (0:ℝ) ≤ k := by positivity
    nlinarith [d' k]
  refine (measure_mono (C.outlier_subset k L t)).trans ((measure_union_le ..).trans
    ((add_le_add ?_ ?_).trans ar))

  · refine le_trans ?_ (B t ht.1 ht.2)
    rw [← (push_le (C.base_le k)).omega_eq,mapOffOne,
      Measure.restrict_apply' (measurableSet_singleton _).compl,
      inter_eq_left.mpr (subset_compl_singleton_iff.mpr (fun h => h.2 one))]
    rw [mapOrZero_eq_map (by fun_prop)]
    exact Measure.le_map_apply (C.blur k).continuous.aemeasurable _
  · rw [← (push (C.q k)).omega_eq,mapOffOne_apply (by fun_prop) _ (by simp)]
    · refine (measure_mono ?_).trans (A (C.F k).base)
      rintro z ⟨w,h⟩
      refine ⟨w,fun hz => h ?_⟩
      rw [show (TimeGroup.map (C.q k).proj z).2 = (C.q k).proj z.2 from rfl,
        Reel.label_proj, GalCompact.artin_apply]
      exact (GField.proj_eq_one _).mpr ((mem_KF ..).mp hz)
    · exact (measurableSet_le (by fun_prop) measurable_const).inter
        (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl

variable [HavePureJump] [WaveTheory.{0}]

theorem ready (h : S.Records) : S.Ready := by
  refine ⟨h,fun C _ _ r v => ?_⟩
  exact Reel.budget_of_tail _ _ (fun k => records_iff.mp h (C.q k))
    (fun k => (lawful (C.q k)).jump) (tail r v)

variable (T) in
theorem exists_roll : ∃ S : Roll T.K, S.Ready := by
  obtain ⟨S,e⟩ := hasDeck T
  exact ⟨S,ready (records_iff.mpr e)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
