module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Pitch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Phase rigidity and restoration via core motion laws. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Jet Level _root_.MeasureTheory

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid] (q : LieQuotient T.K)

section lie

variable [(lie q).CompactLaws]

/-- The jet core stabilizer means fixing the tangent point. -/
@[expose] def TracksCore : Prop :=
  ∀ (p : Nat.Primes) (e : B.P.Eval p) (z : (lie q).Z),
    CoreStab (T.motion q).sample p e z ↔
      z • (lie q).compactPt (some p) e = (lie q).compactPt (some p) e

omit [B.Valid] [T.Valid] [(lie q).CompactLaws] in
private theorem pitch_mem {p : Nat.Primes} {g k : q.G}
    (h : pitch p k ∈ Subgroup.zpowers (pitch p g)) : g = k := by
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp h
  have he : (j : ℝ) * logPrime p = 1 * logPrime p := by
    simpa [pitch] using congrArg (fun z => z.1.toAdd) hj
  rw [mul_left_inj' (logPrime_pos p).ne'] at he
  have hj' : j = 1 := by exact_mod_cast he
  subst j
  simpa [pitch] using congrArg Prod.snd hj

theorem pitchRigidity [B.R.Ambient] [SetupAPI] [MotionAPI]
    (hc : T.TracksCore q) : T.PitchRigidity q := by
  obtain ⟨_,_,hf,h⟩ := (Valid.level q).exists_witness
  intro p hp e k hk
  exact pitch_mem T q ((phase_stab h hf hp e _).mp ((hc p e _).mpr hk))

end lie

variable [HaveCompact] [HaveStabilizers]

/-- Surjectivity statement on stabilizers. -/
@[expose] def LiftsStab : Prop :=
  ∀ (q : LieQuotient T.K) (p : Nat.Primes) (e : B.P.Eval p) (z : (lie q).Z),
    z • (lie q).compactPt (some p) e = (lie q).compactPt (some p) e ↔
      ∃ y ∈ (T.primePt p e).D, TimeGroup.map q.proj y = z

theorem projectsPitch (h : T.LiftsStab) : T.ProjectsPitch :=
  fun q p e _ hk => (h q p e _).mpr ⟨_, hk, rfl⟩

theorem coreVisible_of_good (hc : T.TracksCore q) (hl : T.LiftsStab)
    {p} (hp : p ∈ (T.restored q).retained) (e) :
    CoreVisible (T.motion q).sample p e := by
  intro g hg
  obtain ⟨⟨s,k⟩,hk,he⟩ := (hl q p e _).mp ((hc p e _).mp hg)
  change (s,q.proj k) = (1,g) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ((T.mem_restored q p).mp hp) _ (T.rational_primePt p e) k hk

theorem restored_pitch_mem (hc : T.TracksCore q) (hl : T.LiftsStab)
    {p} (hp : p ∈ (T.restored q).retained) (e) :
    CoreStab (T.motion q).sample p e (pitch p ((T.restored q).h p e)) := by
  have h := (T.primePt p e).displacement_mem
  rw [T.rational_primePt, Place.finite_period, FinPlace.q_rat,
      FinPlace.p_ratEquiv_symm] at h
  rw [T.restored_h q hp]
  exact (hc _ _ _).mpr ((hl _ _ _ _).mpr ⟨_,h,rfl⟩)

theorem restored_localAt [B.R.Ambient] [SetupAPI] [MotionAPI]
    (hc : T.TracksCore q) (hl : T.LiftsStab)
    {L} {t : Tape B.P L} {l : t.Label q.G}
    (h : l.Phase (T.motion q)) (hf : t.Full)
    {p} (hu : p ∈ t.uses) (hp : p ∈ (T.restored q).retained) :
    l.LocalAt p ((T.restored q).h p) := by
  have hm := MotionAPI.motion h.jetSetup hf
  obtain ⟨k,-,hk⟩ := hm.restore hu (T.coreVisible_of_good q hc hl hp)
  have he : k = (T.restored q).h p :=
    funext fun e => pitch_mem T q ((hm.local_iff hu hk e _).mp
      (T.restored_pitch_mem q hc hl hp e))
  exact he ▸ hk

section
variable [T.Restores]

theorem restored_horizon : (T.restored q).Horizon := by
  have hmass (m : PrimeMotion B.P q.G) (hm : ∀ p, Measurable (m.h p)) (p) :
      (m.measure p).real Set.univ ≤ 1 := by
    by_cases hp : p ∈ m.retained
    · rw [m.measure_of_mem hp]
      have : IsProbabilityMeasure (m.law p) := by
        rw [m.law_eq_map p (hm p).aemeasurable]
        exact (Measure.isProbabilityMeasure_map_iff (hm p).aemeasurable).mpr inferInstance
      simp
    · rw [m.measure_of_notMem hp]
      simp
  have hh := Valid.level q
  refine HorizonLaw.congr_sparse hh.horizon (hmass _ hh.measurable_h)
    (hmass _ (fun p => (T.restored_continuous_h q p).measurable))
    hh.valid.sparse (fun p hp => ?_)
  have hp' := Set.notMem_compl_iff.mp hp
  rw [PrimeMotion.measure_of_mem _ hp', PrimeMotion.measure_of_mem _ (T.motion_retained_subset q hp'),
    PrimeMotion.law, PrimeMotion.law, T.restored_h_eq_motion q hp']

theorem restores_tape [B.R.Ambient] [SetupAPI] [MotionAPI]
    (hc : T.TracksCore q) (hl : T.LiftsStab)
    {L} {t : Tape B.P L} {l : t.Label q.G}
    (h : l.Phase (T.motion q)) (hf : t.Full)
    (hs : (T.restored q).retained ⊆ t.uses) :
    l.Phase (T.restored q) where
  tape := h.tape
  motion :=
    { places := h.tape.places.mono hs
      sparse := show (T.restored q).retained ∈ cosparse from
        Filter.mem_of_superset (Valid.level q).retained_mem (T.motion_retained_subset q)
      continuous := fun _ => T.restored_continuous_h _ _
      measurable := fun p => (T.restored_continuous_h _ p).measurable }
  label := h.label
  separation := h.separation
  subset := hs
  localAt hp := T.restored_localAt _ hc hl h hf (hs hp) hp
  horizon := T.restored_horizon _

end

theorem restoresPhase_of_atlas [B.R.Ambient] [SetupAPI] [MotionAPI] [HaveAtlas]
    (hc : ∀ q, T.TracksCore q) (hl : T.LiftsStab) : T.RestoresPhase := by
  have : T.Restores :=
    T.restores_of_pitch (fun q => T.pitchRigidity q (hc q)) (T.projectsPitch hl)
  constructor
  · intro q
    obtain ⟨A,_,_⟩ := HaveAtlas.valid T
    exact (T.restores_tape q (hc q) hl (A.phase q) A.full (by rw [A.uses]; exact Set.subset_univ _)).isLevel A.full
  · intro q _ _ _ h hf hu
    exact T.restores_tape q (hc q) hl h hf (by rw [hu]; exact Set.subset_univ _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
