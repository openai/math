module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Batch.Sizing
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Elevator
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Motion
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Playback
import Mathlib.Algebra.Module.ZMod

/-!
# A spill test yields ASC trial data

Given valid spill instructions and assuming ample numerical room,
instantiate a recipe at adequate precision. The phase signals
are from pad sensor phases; use the hypothesis that contacts
recover arithmetic traces at this precision.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Batch.Stage

open GaloisReciprocity ArithmeticGeometry.Langlands.Pack Playback

variable [PeriodRings] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (s : Stage ℓ)
attribute [local instance] neZero_radix neZero_J

def shift (v : s.a.Word) : ℤ_[ℓ] := ⟨s.a.shift v, s.valid.shift v⟩

def gain (i : s.I) (j : Fin (s.a.digits i)) : ℤ_[ℓ] :=
  ⟨(ℓ : ℚ_[ℓ])^s.k * s.a.sensor i j, by
    have hm := s.valid.sensors i j
    have hd : Real.exp (s.a.depth / 2) ≤ s.Q :=
      (Real.le_log_iff_exp_le s.Q_pos).mp (by linarith [s.depth_pos, s.logQ])
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast, ← Nat.cast_pow,
      inv_mul_le_iff₀ s.Q_pos, mul_one]
    exact hm.trans hd⟩

open PadicInt

abbrev digit (i : s.I) := block (s.a.digits i) (s.a.radix i)

abbrev mix : Mixing s.Y s.Q s.I where
  V := Lab.fpi s.digit
  b v := toZModPow s.k (s.shift v) • eye s.X.ι s.Q
  d i := s.a.digits i
  L := s.L
  msg i v := encode s.Q (v i)
  mix i := {
    toFun x j := toZModPow s.k (s.gain i j) * diagSum x
    map_zero' := by funext j; simp [diagSum]
    map_add' _ _ := by funext j; simp [diagSum, Finset.sum_add_distrib, mul_add]
  }
  theta := s.theta

variable {K : Sky} (M : K.G → Knob s.Y s.Q)

abbrev R := s.mix.make M

abbrev receipt : (s.R M).Receipt where
  digit := s.digit
  split := .refl _
  msg _ := encode s.Q
  perm i := scramble (s.a.radix i)

theorem hot :
    sizeAt (s.R M).theta (s.R M).Hot = s.theta^2 * (s.dim * Real.log s.Q) := by
  have hc : Nat.card (s.R M).Hot = s.Q ^ Fintype.card s.Y := by
    change Nat.card (s.Y → ZMod s.Q) = _
    classical
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [sizeAt, hc, Nat.cast_pow, Real.log_pow]
  rfl

theorem word :
    sizeAt (s.R M).theta (s.R M).V = 1 := by
  have hc : Nat.card (s.R M).V = ∏ i, Nat.card (s.digit i) := by
    change Nat.card ((i : s.I) → s.digit i) = _
    classical
    let (i : s.I) := Fintype.ofFinite (s.digit i)
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
  rw [sizeAt, hc, Nat.cast_prod, Real.log_prod]
  · rw [← s.unit]
    congr 1
    unfold Spill.total
    apply Finset.sum_congr rfl
    intro i _
    rw [digit, card_block, Nat.cast_pow, Real.log_pow]; rfl
  · exact fun i _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'

theorem quota (i : s.I) : (s.R M).quota i ≤ s.theta^2 * s.a.size i := by
  rw [Recipe.quota_eq, Spill.size, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.fee i)
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem cost (i : s.I) : (s.R M).quota i ≤ sizeAt s.theta (s.digit i) := by
  rw [sizeAt, digit, card_block, Nat.cast_pow, Real.log_pow]
  exact s.quota M i

theorem card : Fintype.card s.I = s.a.J := Fintype.card_fin _

theorem accord : (s.R M).Accord s.B where
  pos := zero_lt_one.trans_le s.B_one
  theta := s.theta_pos
  theta_le := s.theta_le
  unit := s.word M
  min_hot := by rw [s.hot]; exact s.min_hot
  max_hot := by rw [s.hot]; exact s.max_hot
  divides := s.Ldvd
  sensor i := by rw [s.card]; exact (s.quota M i).trans (s.comparable i)

variable {S : Static} {C : Climate S}

theorem recovers [EN.PredictionResults] (hc : C.Valid) :
    (s.receipt M).Good C (slack s.T) where
  nonneg := s.slack_nn
  message _ _ := rfl
  err i := by
    rw [s.card]
    apply le_of_sq_le_sq _ (div_nonneg s.slack_nn (Real.sqrt_nonneg _))
    exact (replay (s.R M) i hc (s.Ldvd i) s.theta_pos.le (s.noise i) (s.cost M i)).trans
      (s.replay_error i)

private theorem pulse_diag (g h : K.G) (w : ZMod s.Q) :
    diagSum (M h ((M g).symm (w • eye s.X.ι s.Q))) =
      pulse (M g) (M h) * w := by
  rw [ZMod.map_smul, ZMod.map_smul, mul_comm]
  simp [pulse, diagSum, Finset.mul_sum]

theorem voice_act (rep : Repeats s.X s.good s.k M) (i : s.I) (g h : K.G)
    {p} (hp : p ∈ s.good) (meet : Meets K p g h) (v : s.a.Word) (j : Fin (s.a.digits i)) :
    ZMod.toAddCircle ((s.R M).voice i g h v j) =
      s.a.act (pfrac ℓ) s.X.s v p i j := by
  change ZMod.toAddCircle (toZModPow s.k (s.gain i j) *
    diagSum (M h ((M g).symm (toZModPow s.k (s.shift v) • eye _ _)))) = _
  rw [s.pulse_diag, (rep p hp).2 g h meet, ← map_mul, ← map_mul,
    PhaseGrid.toAddCircle_toZModPow, coe_mul, coe_mul]
  have he : (ℓ : ℚ_[ℓ]) ^ s.k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.out.ne_zero)
  change pfrac ℓ (((ℓ : ℚ_[ℓ])^s.k * _) * _ / _) = _
  rw [mul_assoc, mul_div_cancel_left₀ _ he]
  rfl

theorem message_cell (i : s.I) (v : s.a.Word) (j : Fin (s.a.digits i)) :
    dist (ZMod.toAddCircle ((s.R M).msg i v j)) (cell (v i j)) ≤ s.a.tol s.T i := by
  have he : ZMod.toAddCircle (ZMod.finEquiv _ (v i j)) = cell (v i j) := by
    rw [finEquiv_apply, ZMod.toAddCircle_natCast]
    rfl
  rw [← he]
  exact (PhaseGrid.dist_close ..).trans (s.rounding i)

theorem prime_good (i : s.I) : s.a.prime i ∈ s.good := by
  obtain ⟨ha, hb⟩ := mem_band.mp (s.valid.banded i)
  exact s.room.band _ (mem_band.mpr ⟨by linarith, by linarith⟩)

variable [EN.PredictionResults]

theorem motion (hc : C.Valid) (i : s.I)
    (e : (s.R M).V → (s.R M).Phase i)
    (he : ∀ v j, ‖ZMod.toAddCircle (e v j)‖ ≤ 2 * s.a.tol s.T i) :
    (s.R M).movement C i (A := (s.R M).V) e ≤ Real.exp (-(10 * s.T)) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  apply le_trans _ (s.motion_error i)
  apply (s.R M).movement_bound i hc e s.theta_pos.le (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (sq_nonneg s.T)))
  intro v j
  obtain ⟨r, hr, ha⟩ := PhaseGrid.circle_lift (e v j)
  refine ⟨r, hr.symm, ?_⟩
  rw [ha]
  exact (mul_le_mul_of_nonneg_right (he v j) s.Q_pos.le).trans (s.motion_scale i)

theorem trial (hc : C.Valid) (rep : Repeats s.X s.good s.k M) :
    Trial ((s.R M).palette C) s.a.prime s.T s.ε s.B (slack s.T) where
  sound := (s.receipt M).sound hc (s.accord M) (s.recovers M hc)
  many := by rw [s.card]; exact s.valid.many
  distinct := s.valid.distinct
  banded := s.valid.banded
  good p hp := (rep p (s.room.band p hp)).1
  hit i g h meet := by
    apply Recipe.palette_matches
    apply s.motion M hc
    intro v j
    rw [Pi.sub_apply, map_sub, ← dist_eq_norm,
      s.voice_act M rep _ _ _ (s.prime_good i) meet, two_mul]
    exact (dist_triangle_right ..).trans
      (add_le_add (s.valid.reads v i j) (s.message_cell M i v j))
  miss i := by
    rw [s.card]
    obtain ⟨bad, bound, far⟩ := s.valid.usually i
    refine ⟨bad, bound, ?_⟩
    intro p hp hb g h meet
    apply Recipe.palette_misses
    apply s.motion M hc
    intro v j
    rw [s.voice_act M rep _ _ _ (s.room.band p hp) meet, ← dist_zero_right, two_mul]
    exact (far p hp hb v j).trans (le_add_of_nonneg_right (s.tol_pos i).le)

public theorem rehearse (story : Story s.X s.C s.good s.k) :
    Good s.T s.ε s.C s.B (slack s.T) := by
  obtain ⟨K, hK, S, H, N, hc, rep, power⟩ := story
  have event := s.trial N hc rep
  have fee : 10*s.C ∈ Set.Icc (10*s.C) s.B := ⟨le_rfl, s.B_fee⟩
  obtain ⟨F, E, pe⟩ := power s.I s.mix s.B _ _
    s.valid.digits fee ((s.accord N).frame hc) event.sound
  exact ⟨s.B_log, K, hK, S, F, s.I, inferInstance, _, s.a.prime, E, _, fee, pe, event⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Batch.Stage
