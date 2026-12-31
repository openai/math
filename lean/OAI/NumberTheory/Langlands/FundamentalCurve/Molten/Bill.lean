module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Contact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Cost
import OAI.NumberTheory.Langlands.Profile.GroupRoof
import OAI.NumberTheory.Langlands.WaveHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# The contact bill

The smooth height price bounds the increment; extend, localize and
force equality via the row lower bound.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open LieTheory.Langlands Langlands

open _root_.MeasureTheory Langlands.ArithmeticIntersections Arith Set Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
variable {l : t.Label G} {m : PrimeMotion P G}
variable {p : Nat.Primes} {j : ℤ} {A B C : Box L} {w d : ℝ}
variable {W : LieWave G}

private theorem atom (q : Nat.Primes × ℕ+) :
    betaMeasure univ {primeTime q} = ENNReal.ofReal (primeWeight q) := by
  have zero : archMeasure (1/2) {primeTime q} = 0 := by
    unfold archMeasure
    apply withDensity_absolutelyContinuous
    exact measure_singleton _
  rw [betaMeasure, Measure.add_apply, zero, zero_add, primeMeasure,
    Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single ⟨q,trivial⟩]
  · simp
  intro i ne
  have : primeTime i ≠ primeTime q :=
    fun h => ne (Subtype.ext (primeTime_injective h))
  simp [this]

public theorem mass (wave : IsLieWave m.retainedᶜ m.law W)
    (p : Nat.Primes) (j : ℤ) (hj : 0 < j) :
    W.Ω (stamp (j * logPrime p)) =
      ENNReal.ofReal (logPrime p * Real.exp (-(j * logPrime p) / 2)) := by
  let q : Nat.Primes × ℕ+ := (p, ⟨j.toNat, by omega⟩)
  have cast : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj.le
  rw [← show primeTime q = j * logPrime p by simp [q,primeTime,cast]]
  have h := atom q
  rw [← wave.marginal, Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_Ioi.mpr (primeTime_pos q))),
    Measure.map_apply continuous_fst.toAdd.measurable (measurableSet_singleton _)] at h
  exact h

private theorem full_bill (r : Range p j A B C w d)
    (wave : IsLieWave m.retainedᶜ m.law W) :
    sumWave (W.Ω.restrict (stamp (j * logPrime p))) A.profile B.profile =
      A.age * B.age * logPrime p * A.band.moment := by
  let x := j * logPrime p
  have meas : MeasurableSet (stamp (G := G) x) :=
    (measurableSet_singleton _).preimage continuous_fst.toAdd.measurable
  have eq : EqOn (pairing A.profile B.profile)
      (fun _ : TimeGroup G => Real.exp (x/2) * (A.moment * B.age)) (stamp x) := by
    intro z (hz : z.1.toAdd = x)
    dsimp only
    rw [← hz]
    exact pairing_full _ (hz.symm ▸ r.move)
  have hh : Real.exp (-x/2) * Real.exp (x/2) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  rw [sumWave, setIntegral_congr_fun meas eq, setIntegral_const, smul_eq_mul, measureReal_def,
    mass wave p j r.forward, ENNReal.toReal_ofReal (mul_nonneg (logPrime_pos _).le (Real.exp_pos _).le),
    Box.moment]
  linear_combination A.age * B.age * logPrime p * A.band.moment * hh

variable [Ambient R]

private theorem lower [HaveTapeRow]
    (phase : l.Phase m) (hp : p ∈ t.uses) (r : Range p j A B C w d)
    (wave : IsLieWave m.retainedᶜ m.law W) (e : P.Eval p) :
    t.mult * sumWave (W.Ω.restrict (stamp (j * logPrime p))) A.profile B.profile ≤
      contact l e w d A.profile B.profile := by
  have v := phase.tape.trivial_at Unit hp (fun _ => 1)
  rw [full_bill r wave, contact_gap]
  have row := v.row.pair e r.width.le r.forward r.move
    (by simpa using r.long)
    (Or.inl (phase.tape.evR_epic hp r.broadLeft.le (-d) 0))
  unfold Tape.Label.spKernel at row ⊢
  rw [v.label.kernel_profile v.tape r.width.le, v.label.kernel_profile v.tape r.width.le] at row
  rwa [phase.label.kernel_profile phase.tape r.width.le,
    phase.label.kernel_profile phase.tape r.width.le]

private theorem correl (f g : Profile G) :
    corr f.signal g.signal = pairing f g := by
  funext z
  rw [corr, pairing, Profile.interaction, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Profile.signal_apply, Profile.signal_apply, mul_mul_mul_comm, ← Real.exp_add]
  have e : x.1.toAdd / 2 + (x * z).1.toAdd / 2 = z.1.toAdd / 2 + x.1.toAdd := by
    change _ + (x.1.toAdd + z.1.toAdd) / 2 = _
    ring
  rw [e, Real.exp_add, TimeGroup.scale]
  ring

variable [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}]
  [HaveTapeRank] [Excess R]
  [EvalRank] [RankQuotients.{0}]

private theorem price
    (phase : l.Phase m) (hp : p ∈ t.uses) (hw : 0 ≤ w)
    (wave : IsLieWave m.retainedᶜ m.law W)
    (sep : Disjoint (tsupport (A.profile (G := G))) (tsupport B.profile))
    (room : A.mass + B.mass < w) :
    Bounds (average l p w d) W.Ω A.profile B.profile := by
  refine via_paint phase.tape phase.label hp hw d wave.finiteOffOne
    Profile.fillsRoofs_groupTest ?_ _ _ sep (by rwa [Box.mass_profile, Box.mass_profile])
  intro a b c sa sb sc dj space
  have hab : Smooth ((a+b : Profile G).toFun) := IsC.add sa.smooth sb.smooth
  have ht := phase.affine.modeEnergy phase.spectral_energy
  have le : a ≤ a+b := le_self_add
  have hx : (a+b).mass < w :=
    (le_add_of_nonneg_right c.mass_nonneg).trans_lt space
  have space' : (a+c).mass < w := by
    rw [Profile.mass_add]
    rw [Profile.mass_add] at space
    linarith only [space,b.mass_nonneg]
  obtain ⟨_,ib,eb⟩ := ht.wave_disjoint wave.cost (by rwa [Profile.mass_add]) hab sc.smooth dj
  obtain ⟨fin,ia,ea⟩ := ht.wave_disjoint wave.cost space' sa.smooth sc.smooth
    (dj.mono_left (profile_support_mono le))
  rw [correl] at ia ea ib eb
  have sub := sumWave_sub le c ia ib
  rw [add_tsub_cancel_left] at sub
  have fin' := (ht.finite_iff_signal hx).mpr (wave.cost.finite (Profile.isGroupTest_signal hab))
  refine (increment_le_cost phase.tape phase.label phase.interpolates hp hw d dj space
    ((Tape.Label.height_ne_top_iff phase.tape hw _).mp fin')
    ((Tape.Label.height_ne_top_iff phase.tape hw _).mp fin)).trans_eq ?_
  rw [sub, sumWave, sumWave, ← ea, ← eb]
  simp only [Tape.Label.height_toReal phase.tape hw]
  ring

public theorem expected [HaveTapeRow]
    {D : P.Eval p → Set (TimeGroup G)}
    (phase : l.Phase m) (hp : p ∈ t.uses) (r : Range p j A B C w d)
    (inc : ∀ e, Mixed l e (D e) j A B w d)
    (wave : IsLieWave m.retainedᶜ m.law W) :
    Expected l p (W.Ω.restrict (stamp (j * logPrime p))) A B w d := by
  have sep := r.separated (phase.tape.lt_logPrime p)
  have dj := disjoint (G := G) le_rfl le_rfl sep
  have room := r.room (phase.tape.lt_logPrime p)
  exact balance phase.tape phase.label hp r.width.le inc sep wave.finiteOffOne
    ⟨measurable_inv, wave.map_inv_eq⟩
    (price phase hp r.width.le wave dj room)
    (price phase hp r.width.le wave dj.symm (by rwa [add_comm]))
    (lower phase hp r wave)

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
