module

public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Defs

/-! Elementary lemmas on resolution and rise matrices. -/

public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open OAI.Analysis.MatrixNorm

open Filter MovingFlags Growth Register
open scoped Alphabet

variable {ι α : Type}

section

variable (M : DigitScale ι)

theorem cut_le (c) : cut M c ≤ M.width := fun _ => min_le_left ..

theorem N_le_cut (c) : M.N ≤ cut M c :=
  fun _ => le_min (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem cut_mono : Monotone (cut M) := by
  intro c d h i
  have := (M.r_pos i).le
  unfold cut
  gcongr

theorem cut_eventually (c) : ∀ᶠ i in M.U, cut M c i = M.N i + ⌈c * M.r i⌉₊ := by
  filter_upwards [M.deep_log c] with i hi
  exact min_eq_right (Nat.add_le_add_left (Nat.ceil_le.mpr hi) _)

end

section
open LimitState
variable [StateSpace.Facts] [Finite α] {M : DigitScale ι} {x y z : FullRegister M α}

theorem Resolved.refl (x : FullRegister M α) : Resolved x x := ⟨0, by simp⟩

theorem Resolved.eventually (h : Resolved x y) :
    ∀ᶠ c : ℝ in atTop, D (lowBits (cut M c) y) (lowBits (cut M c) x) = D y x := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [eventually_ge_atTop c] with d hd
  exact le_antisymm (D_lowBits (cut_le M _) ..) (hc.symm.trans_le
    (D_lowBits_mono (cut_le M _) (cut_le M _) (.of_forall (cut_mono M hd)) y x))

theorem low_high_iff {B : ScaledFamily ι} {a b n : ι → ℕ} (e : n = a + b)
    {x y : Register B n α} (hxy : x ≤ y) :
    D (lowBits a y) (lowBits a x) = D y x ↔ highBits b x = highBits b y := by
  rw [D_of_le (lowBits_mono (by rw [e]; exact le_self_add) hxy), D_of_le hxy,
    ← length_bits e y, ← length_bits e x]
  constructor
  · intro h
    exact eq_of_length_le (highBits_mono (by rw [e]; exact le_add_self) hxy) (by linarith)
  · intro h
    rw [h, add_sub_add_right_eq_sub]

theorem resolved_iff_high (hxy : x ≤ y) : Resolved x y ↔
    ∀ᶠ c : ℝ in atTop,
      highBits (M.width - cut M c) x = highBits (M.width - cut M c) y := by
  simp only [← low_high_iff (eq_add_sub_bits (cut_le M _)) hxy]
  exact ⟨fun h => h.eventually, Eventually.exists⟩

theorem Resolved.trans (h : Resolved x y) (h' : Resolved y z) (hxy : x ≤ y) (hyz : y ≤ z) :
    Resolved x z := by
  rw [resolved_iff_high hxy] at h
  rw [resolved_iff_high hyz] at h'
  rw [resolved_iff_high (hxy.trans hyz)]
  filter_upwards [h, h'] with _ using Eq.trans

theorem Resolved.sub {w : FullRegister M α} (h : Resolved w z)
    (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    Resolved x y := by
  rw [resolved_iff_high (hwx.trans (hxy.trans hyz))] at h
  rw [resolved_iff_high hxy]
  filter_upwards [h] with c hh
  have hm : M.width - cut M c ≤ M.width := fun _ => Nat.sub_le ..
  exact le_antisymm (highBits_mono hm hxy)
    ((highBits_mono hm hyz).trans (hh.ge.trans (highBits_mono hm hwx)))

end

section

variable {R : Type*}

@[simp] theorem rise_zero [One R] [Zero R] : rise (0 : R) = 1 :=
  Matrix.fromBlocks_one

@[simp] theorem rise_mul [Semiring R] (z w : R) :
    rise z * rise w = rise (z+w) := by
  simp only [rise, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add]
  rw [add_comm]
  rfl

theorem inversePair_rise [Ring R] (z : R) : InversePair (rise z) (rise (-z)) :=
  InversePair.upper _

theorem flicker_rise [One R] [Zero R] (u : Ultrafilter ι) (z : ι → R) :
    matrixGerm u (fun i => rise (z i)) = rise (seqGerm u z) := by
  ext (a|a) (b|b) <;> cases a <;> cases b <;> rfl

theorem map_rise [Semiring R] {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (z : R) : (rise z).map f = rise (f z) := by
  ext (a|a) (b|b) <;> simp [rise]

theorem rise_fromBlocks [Semiring R] (z : R) :
    rise z = Matrix.fromBlocks 1 (z • (1 : Matrix Unit Unit R)) 0 1 := by
  ext (a|a) (b|b) <;> simp [rise]

variable {M : DigitScale ι} [SeminormedRing R] {z : UltraGerm M.U R}

theorem small_rise (h : M.K.log.Sub z) : M.Small (rise z) := by
  rintro (_|_) (_|_)
  · exact M.K.log.sub_one
  · exact h
  · exact M.K.log.good_zero
  · exact M.K.log.sub_one

theorem gl_rise (h : M.K.log.Sub z) : M.SmallGL (rise z) (rise (-z)) :=
  ⟨inversePair_rise z, small_rise h, small_rise h.neg⟩

end

theorem continuous_rise : Continuous (rise (R := ℂ)) := by
  apply continuous_matrix
  rintro (a|a) (b|b) <;> simp [rise] <;> fun_prop

theorem small_slope (M : DigitScale ι) {f : ι → ℂ → ℂ}
    (h : ∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) (z : ι → ClosedUnitDisc) :
    M.K.log.Sub (seqGerm M.U fun i => f i (z i)) := by
  obtain ⟨C,h⟩ := h
  exact M.K.log.sub_of_bounded C (.of_forall fun i =>
    h i _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using (z i).property))

theorem small_star_slope (M : DigitScale ι) {f : ι → ℂ → ℂ}
    (h : ∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) (z : ι → ClosedUnitDisc) :
    M.K.log.Sub (seqGerm M.U fun i => star (f i (z i))) :=
  small_slope M (f := fun i w => star (f i w)) (by simpa) z

end OAI.NumberTheory.Transcendence.Schanuel.Signs
