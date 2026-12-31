module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Weather
public import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Octave geometry

Scaling of epochs (age and log-frequency). Given octave index `j`
and prime `p`, write `-log (octave j)` as `current p j` periods
plus the phase. Root arcs have fixed location on the physical
log-frequency line, regardless of octave. Deep pitches
are numbered relative to these arcs.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

open Real

def drift (j : ℕ) : ℝ := -log (octave j)

/-- Scaling a box into the physical picture. -/
@[simps]
def physical (j : ℕ) {L} (b : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L) : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L where
  band := b.band.shift (drift j)
  age := octave j * b.age
  pos := mul_pos (octave_pos j) b.pos

def current (p : Nat.Primes) (j : ℕ) : ℤ := ⌊drift j / logPrime p⌋

def phase (p : Nat.Primes) (j : ℕ) : ℝ :=
  drift j - current p j * logPrime p

/-- Alignment at pitch i. -/
def pitched (p : Nat.Primes) (a : Arc) (i : ℤ) : Arc :=
  a.shift (i * logPrime p)

def overhead (p : Nat.Primes) (D : ℝ) (a : Arc) (i : ℤ) : ℝ :=
  D / (logPrime p * (pitched p a i).lower)

/-- Translate a final arc back to the phase interval, forming the
moving subarc of a fixed weather request at its root. -/
def phased (p : Nat.Primes) (j : ℕ) (a : Arc) : Arc :=
  a.shift (phase p j)


namespace Scale
variable (s : Scale)

/-- Deep pitch for a request indexed by a fixed offset `k`. -/
def deep (p : Nat.Primes) (k : ℤ) := current p (s.m ^ 70) + k

/-- Deep box used in deep price bound, leading to top price for
the plateau. -/
@[simps]
def depth (p : Nat.Primes) (a : Arc) (k : ℤ) : Box where
  band := pitched p a (s.deep p k)
  age := (2*s.M + 1) * octave (s.m ^ 70)
  pos := mul_pos (by unfold M; positivity) (octave_pos _)

end Scale

variable (p : Nat.Primes) (j : ℕ) {L : ℝ}

lemma drift_eq : drift j = -(j * log 2) := by rw [drift, octave, log_pow]

@[simp]
lemma physical_mass (b : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L) :
    (physical j b).mass = octave j * b.mass := by simp [Box.mass, physical, mul_assoc]

lemma physical_shift (b : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L) (x) :
    physical j (b.shift x) = (physical j b).shift x := by
  apply Box.ext
  · simp only [physical, Box.shift_band]
    rw [← FBand.shift_add, ← FBand.shift_add, add_comm]
  · rfl

lemma shifted_lower (a : FBand L) :
    (a.shift (drift j)).lower = a.lower / octave j := by
  simp [FBand.lower, drift, exp_add, exp_neg, exp_log (octave_pos _), div_eq_mul_inv]

lemma shifted_upper (a : FBand L) :
    (a.shift (drift j)).upper = a.upper / octave j := by
  simp [FBand.upper, drift, exp_add, exp_neg, exp_log (octave_pos _), div_eq_mul_inv]

lemma phase_nonneg : 0 ≤ phase p j :=
  sub_nonneg.mpr ((le_div_iff₀ (logPrime_pos p)).mp (Int.floor_le _))

lemma phase_lt : phase p j < logPrime p := by
  have h := (div_lt_iff₀ (logPrime_pos p)).mp (Int.lt_floor_add_one (drift j / logPrime p))
  unfold phase current; linarith

lemma pitch_add (a : Arc) (i k) :
    pitched p a (i+k) = pitched p (pitched p a i) k := by
  rw [pitched, Int.cast_add, add_mul, FBand.shift_add]
  rfl

@[simp] lemma pitch_len (a : Arc) (i) : (pitched p a i).len = a.len := a.shift_len _

@[simp] lemma phased_len (a) : (phased p j a).len = a.len := a.shift_len _

@[simp] lemma pitch_zero (a) : pitched p a 0 = a := by simp [pitched]

lemma pitch_current (a) :
    pitched p (phased p j a) (current p j) = a.shift (drift j) := by
  rw [pitched, phased, ← FBand.shift_add, phase, sub_add_cancel]

lemma pitch_current_add (a) (i) :
    pitched p (phased p j a) (current p j + i) =
      (pitched p a i).shift (drift j) := by
  rw [pitch_add, pitch_current]
  unfold pitched
  rw [← FBand.shift_add, ← FBand.shift_add, add_comm]

lemma overhead_current (a) (i) (D) :
    overhead p D (phased p j a) (current p j + i) = octave j * overhead p D a i := by
  unfold overhead
  rw [pitch_current_add, shifted_lower, ← mul_div_assoc, div_div_eq_mul_div, mul_comm D,
    mul_div_assoc]

lemma root_overhead (a) {D} (hD : 0 ≤ D) :
    overhead p D (phased p j a) 0 ≤ octave j * overhead p D a 0 := by
  unfold overhead
  rw [pitch_zero, pitch_zero]
  have h : a.lower ≤ (phased p j a).lower := by
    unfold FBand.lower phased
    rw [exp_le_exp, FBand.shift_lo]
    linarith [phase_nonneg p j]
  have := a.lower_pos; have := logPrime_pos p
  apply le_trans (div_le_div_of_nonneg_left hD (by positivity)
    (mul_le_mul_of_nonneg_left h this.le))
  exact le_mul_of_one_le_left (by positivity) (octave_zero ▸ octave_mono (Nat.zero_le _))

lemma current_antitone : Antitone (current p) := by
  intro a b h
  apply Int.floor_mono
  apply div_le_div_of_nonneg_right _ (logPrime_pos p).le
  exact neg_le_neg (log_le_log (octave_pos _) (octave_mono h))

lemma half_log_two : 1/2 ≤ log 2 := by
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

lemma half_log_prime : 1/2 ≤ logPrime p :=
  half_log_two.trans (log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le))

lemma drift_bounds : -(j:ℝ) ≤ drift j ∧ drift j ≤ -(j:ℝ) / 2 := by
  rw [drift_eq]
  have hj : 0 ≤ (j : ℝ) := by positivity
  constructor
  · nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · linarith [mul_le_mul_of_nonneg_left half_log_two hj]

lemma current_bounds : -(j : ℤ) ≤ current p j ∧ current p j ≤ 0 := by
  constructor
  · rw [current, Int.le_floor, le_div_iff₀ (logPrime_pos p), drift_eq]
    push_cast
    have h : log 2 ≤ logPrime p := log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j)]
  · simpa [current, drift_eq] using current_antitone p (Nat.zero_le j)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
