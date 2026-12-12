module

public import OAI.Algebra.IntegerPolynomialEncoding
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusCoordinates
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Encoding integer polynomials with bounded coefficients

Replace an integer polynomial by an encoding with smaller coefficients. Its
response after substituting the truncated polylogarithm series recovers the
original polynomial at the designated binary and factorial coordinates,
including when those coordinates differ by nilpotent terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding

open OAI.Algebra MvPolynomial Calibration PolyAction
open scoped MvPolynomialNorm

abbrev IntegerEncodingPolynomial (n : ℕ) := MvPolynomial (ThetaLimit n) ℤ
abbrev Exponent (n : ℕ) := ThetaLimit n →₀ ℕ

variable {n : ℕ}

/-! ## Implant a gadget at one variable -/

def implant (q : ThetaLimit n) : UnivariateIntegerPolynomial →ₐ[ℤ] IntegerEncodingPolynomial n := rename (fun _ => q)

variable {A : Type} [CommRing A]

lemma aeval_implant (x : ThetaLimit n → A) (q) (g) : aeval x (implant q g) = aevalUnivariate (x q) g :=
  aeval_rename ..

lemma implant_support {q : ThetaLimit n} {g} {m} (h : m ∈ (implant q g).support) :
    ∃ i ≤ g.totalDegree, Finsupp.single () i ∈ g.support ∧ m = Finsupp.single q i := by
  rw [implant, support_rename_of_injective (fun _ _ _ => rfl)] at h
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨i, rfl⟩ : ∃ i, d = Finsupp.single () i := ⟨_, Finsupp.unique_single d⟩
  exact ⟨i, by simpa using degree_le_totalDegree hd, hd, Finsupp.mapDomain_single⟩

lemma norm_implant (q : ThetaLimit n) (g) : ‖implant q g‖ ≤ ‖g‖ :=
  norm_rename_le ..

lemma aeval_term (x : ThetaLimit n → A) (m) (z : ℤ) :
    aeval x (monomial m z) = z * monoEval m x :=
  aeval_monomial ..

lemma mono_nsmul (x : ThetaLimit n → A) (m) (d : ℕ) :
    monoEval (d • m) x = monoEval m x ^ d := by
  induction d with
  | zero => rw [zero_smul, monoEval_zero, pow_zero]
  | succ d ih => rw [succ_nsmul, monoEval_add, ih, pow_succ]

/-! ## Response -/

section
variable [Algebra ℚ A]

def bounce (x : ThetaLimit n → A) (r : ℕ) (m : Exponent n) (d : ℕ) : A :=
  ((d : ℚ)^r)⁻¹ • monoEval m x ^ d

def pulses (x : ThetaLimit n → A) (r K : ℕ) (m : Exponent n) :=
  ∑ d ∈ Finset.Icc 1 (K / m .u), bounce x r m d

/-- Substitute for each monomial the sum of its echoes (including the
monomial itself if within cutoff). -/
def response (x : ThetaLimit n → A) (r K : ℕ) (t : IntegerEncodingPolynomial n) :=
  ∑ m ∈ t.support, t.coeff m * pulses x r K m

lemma response_sub (x : ThetaLimit n → A) (r K : ℕ) (t u) :
    response x r K (t - u) = response x r K t - response x r K u :=
  Finsupp.sum_sub_index (f := AddMonoidAlgebra.coeff t) (g := AddMonoidAlgebra.coeff u)
    (h := fun m z => z * pulses x r K m) (fun _ _ _ => by rw [Int.cast_sub, sub_mul])

lemma pulses_unfold {K} {m : Exponent n} (hu : 0 < m .u) (hK : m .u ≤ K)
    (x : ThetaLimit n → A) (r : ℕ) :
    pulses x r K m = monoEval m x + ∑ d ∈ Finset.Icc 2 (K / m .u), bounce x r m d := by
  have h : 1 ≤ K / m .u := Nat.div_pos hK hu
  rw [pulses, ← Finset.insert_Icc_add_one_left_eq_Icc h,
    Finset.sum_insert (by simp)]
  simp [bounce]

end

/-! ## Parameters

Key parameters:
* `cutoff` (= K), for polylog repeats: on monomial `m` we keep
  terms of index up to K divided by ramp degree
  (for the tapes used, ramp degree lies in [1,K]).
* `crown` (= H), the factorial coordinate center.
* `pitch`: exponent of bit budget N. Small enough that 2N fits in
  the b-coordinate slope band, large enough that coefficients
  of the seed are smaller than 2^N in magnitude.
* `width`, `room`: polynomial bounds on exponents and number of monomials.
* `fee`, `bill`: polynomial norm budgets for a compressed tape,
  resp. the final output. The `fund` condition allows
  the echo polynomial of a compressed tape to have controlled
  norm (< 2^N) so it can again be compressed, etc.

We only do finite algebra here; elsewhere, asymptotics ensure
all needed budget conditions.
-/

def seat (extra : Bool) : ThetaLimit n := if extra then .w else .v

def cutoff (k a : ℝ) := ⌈k ^ a⌉₊

def crown (R K : ℕ) := K.factorial ^ R

def pitch (extra : Bool) (a : ℝ) := if extra then 1 - 2 * a / 5 else 4 * a

def width (k a : ℝ) : ℝ := k * cutoff k a

def room (n : ℕ) (k a : ℝ) := (width k a + 1) ^ Fintype.card (ThetaLimit n)

/-- Final exponent constraints. -/
structure Pass (extra : Bool) (k a : ℝ) (m : Exponent n) : Prop where
  ok : ExpOK extra k a m
  short : m .u ≤ cutoff k a

lemma width_nonneg {k : ℝ} (hk : 0 ≤ k) (a : ℝ) : 0 ≤ width k a := by
  unfold width
  positivity

lemma room_nonneg (n) {k : ℝ} (hk : 0 ≤ k) (a : ℝ) : 0 ≤ room n k a :=
  pow_nonneg (by have := width_nonneg hk a; positivity) _

lemma room_card {s : Finset (Exponent n)} {k a : ℝ} (hk : 0 ≤ k)
    (hs : ∀ m ∈ s, ∀ q, (m q : ℝ) ≤ width k a) :
    (s.card : ℝ) ≤ room n k a := by
  have l : s.card ≤ (⌊width k a⌋₊ + 1) ^ Fintype.card (ThetaLimit n) := by
    simpa using Finsupp.card_le_of_apply_le (b := fun _ => ⌊width k a⌋₊)
      (fun m hm q => Nat.le_floor (hs m hm q))
  apply (Nat.cast_le (α := ℝ) |>.mpr l).trans
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.floor_le (width_nonneg hk a)) _) _

structure Mild (k a : ℝ) : Prop where
  one : 1 ≤ k
  a_lo : 0 ≤ a
  a_hi : a ≤ 1 / 24

lemma Mild.nonneg {k a} (h : Mild k a) : 0 ≤ k := zero_le_one.trans h.one

lemma Pass.bound {k a} {extra} {m : Exponent n} (h : Pass extra k a m)
    (mild : Mild k a) (q) : (m q : ℝ) ≤ width k a := by
  refine (h.ok.fits q).trans (mul_le_mul ?_ (Nat.cast_le.mpr h.short) (by positivity) mild.nonneg)
  have hr (r : ℝ) (hle : r ≤ 1) : k ^ r ≤ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le mild.one hle
  unfold band
  split_ifs
  · exact hr _ (by linarith [mild.a_hi])
  · exact mild.nonneg
  · exact hr _ (by linarith [mild.a_hi])
  · exact hr _ (by linarith [mild.a_lo])

/-- Parameters of a slot. -/
structure EncodingParameters where
  k : ℝ
  a : ℝ
  e : Bool
  r : ℕ
  R : ℕ

@[simp] lemma seat_ne_b (e) : seat (n := n) e ≠ .b := by cases e <;> simp [seat]
@[simp] lemma seat_ne_j (e) : seat (n := n) e ≠ .j := by cases e <;> simp [seat]

namespace EncodingParameters

variable (g : EncodingParameters)

abbrev K := cutoff g.k g.a
abbrev H := crown g.R g.K
def N := ⌈g.k ^ pitch g.e g.a⌉₊

def fee (n : ℕ) := room n g.k g.a * integerEncodingNormBound g.R g.N

def bill (n : ℕ) := g.K * g.fee n

structure Funded (n : ℕ) : Prop where
  mild : Mild g.k g.a
  r_pos : 0 < g.r
  r_le : g.r ≤ g.R
  fund : g.fee n * (g.K * integerDivisionNormBound g.R g.H) < (2:ℝ) ^ g.N

/-- Intermediate-state invariant on exponents. `s` is required slack
in the b-coordinate, `l` the minimum ramp degree. -/
structure Safe (l s : ℕ) (m : Exponent n) : Prop where
  pos : 0 < m .u
  lo : l ≤ m .u
  hi : m .u ≤ g.K
  active : 0 < m (seat g.e)
  quiet : m (seat !g.e) = 0
  spare : g.R ≤ m .j
  bound (q) : (↑(m q + if q = .b then s else 0) : ℝ) ≤ band g.e g.k g.a q * m .u

structure Ready (l : ℕ) (t : IntegerEncodingPolynomial n) : Prop where
  safe : ∀ m ∈ t.support, g.Safe l (2*g.N) m
  cost : ‖t‖ < (2:ℝ) ^ g.N

structure Light (l : ℕ) (t : IntegerEncodingPolynomial n) : Prop where
  safe : ∀ m ∈ t.support, g.Safe l g.N m
  cost : ‖t‖ ≤ g.fee n

variable {g} {l s : ℕ} {m : Exponent n} {t : IntegerEncodingPolynomial n}

lemma Safe.pass (h : g.Safe l s m) : Pass g.e g.k g.a m := by
  refine ⟨⟨?_, h.pos, h.active, ?_⟩, h.hi⟩
  · intro q
    exact (Nat.cast_le.mpr (Nat.le_add_right ..)).trans (h.bound q)
  · cases he : g.e <;> simpa [seat, he] using h.quiet

/-! ## Compress to a light tape

A ready tape can be compressed: replace each coefficient by a
gadget in b. The gadget has degree at most N, so b retains
at least N slack.
-/

lemma Safe.pack (h : g.Safe l (2*g.N) m) {i} (hi : i ≤ g.N) :
    g.Safe l g.N (m + Finsupp.single .b i) := by
  have same (q) (hq : q ≠ ThetaLimit.b) :
      (m + Finsupp.single .b i : Exponent n) q = m q := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hq, add_zero]
  have eu := same .u (by simp)
  constructor
  · rw [eu]; exact h.pos
  · rw [eu]; exact h.lo
  · rw [eu]; exact h.hi
  · rw [same _ (seat_ne_b _)]; exact h.active
  · rw [same _ (seat_ne_b _)]; exact h.quiet
  · rw [same .j (by simp)]; exact h.spare
  · intro q
    rw [eu]
    refine (Nat.cast_le.mpr ?_).trans (h.bound q)
    split
    · subst q
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rename_i hn
      rw [same q hn]

def squeeze (g : EncodingParameters) (t : IntegerEncodingPolynomial n) : IntegerEncodingPolynomial n :=
  ∑ m ∈ t.support, monomial m 1 * implant .b (integerEncoding g.R (t.coeff m))

lemma Ready.packed (h : g.Ready l t) (m) :
    RepresentsInteger g.R g.N (t.coeff m) (integerEncoding g.R (t.coeff m)) :=
  representsInteger_integerEncoding _ ((norm_coeff_le _ _).trans_lt h.cost)

lemma Ready.squeeze (h : g.Ready l t) (mild : Mild g.k g.a) :
    g.Light l (g.squeeze t) := by
  constructor
  · intro w hw
    obtain ⟨m, hm, hw⟩ := mem_support_sum hw
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := mem_support_mul hw
    obtain ⟨i, hi, -, rfl⟩ := implant_support hw₂
    rw [eq_of_mem_support_monomial hw₁]
    exact (h.safe m hm).pack (hi.trans (h.packed m).degree)
  · refine norm_sum_le_card_mul (room_card mild.nonneg
      (fun m hm => (h.safe m hm).pass.bound mild)) (integerEncodingNormBound_nonneg ..) fun m _ => ?_
    refine (norm_mul_le _ _).trans ?_
    rw [norm_monomial, norm_one, one_mul]
    exact (norm_implant ..).trans (h.packed m).norm

lemma Ready.eval_squeeze (h : g.Ready l t) (x : ThetaLimit n → A) (hb : (2-x .b)^g.R = 0) :
    aeval x (g.squeeze t) = aeval x t := by
  conv_rhs => rw [t.as_sum]
  rw [EncodingParameters.squeeze, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [map_mul, aeval_term, aeval_term, Int.cast_one, one_mul, aeval_implant,
      (h.packed m).aeval_eq _ hb, mul_comm]

/-! ## The repeat polynomial

For a light compressed tape and any term in its response with
repeat index d > 1, represent the term by a polynomial via the
integerDivisionPolynomial gadget, using that d^r divides H. In this step a monomial m
is replaced by monomials with exponents

  d • m - R e_j + i e_j,   0 ≤ i ≤ R,

where e_j picks out the factorial coordinate. Its exponent stays
at least R. The b-coordinate slack grows at least twofold
(as d ≥ 2), so we get a ready tape again, at strictly higher
minimum required ramp degree.
-/

def calls (g : EncodingParameters) (m : Exponent n) := Finset.Icc 2 (g.K / m .u)

def shaved (g : EncodingParameters) (m : Exponent n) (d : ℕ) : Exponent n :=
  d • m - Finsupp.single .j g.R

def echo (g : EncodingParameters) (m : Exponent n) (z : ℤ) (d : ℕ) : IntegerEncodingPolynomial n :=
  monomial (g.shaved m d) z * implant .j (integerDivisionPolynomial g.R g.H (d ^ g.r))

def echoes (g : EncodingParameters) (t : IntegerEncodingPolynomial n) : IntegerEncodingPolynomial n :=
  ∑ m ∈ t.support, ∑ d ∈ g.calls m, g.echo m (t.coeff m) d

variable {d : ℕ}

lemma Safe.repeat_spare (h : g.Safe l s m) (hd : 2 ≤ d) :
    2*g.R ≤ d * m .j := Nat.mul_le_mul hd h.spare

lemma Safe.shaved_add (h : g.Safe l s m) (hd : 2 ≤ d) :
    g.shaved m d + Finsupp.single .j g.R = d • m := by
  refine tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ?_)
  rw [Finsupp.smul_apply, smul_eq_mul]
  have := h.repeat_spare hd
  omega

lemma Safe.repeat (h : g.Safe l g.N m) (hd : d ∈ g.calls m) {i : ℕ} (hi : i ≤ g.R) :
    g.Safe (l+1) (2*g.N) (g.shaved m d + Finsupp.single .j i) := by
  obtain ⟨hd, hd'⟩ := Finset.mem_Icc.mp hd
  let w := g.shaved m d + Finsupp.single .j i
  have wle : w ≤ d • m := by
    rw [← h.shaved_add hd]
    exact add_le_add_right (Finsupp.single_le_single.mpr hi) _
  have wd (q) (hne : q ≠ ThetaLimit.j) : w q = d * m q := by
    unfold w shaved
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne,
      Nat.sub_zero, Finsupp.single_eq_of_ne hne, Nat.add_zero, Finsupp.smul_apply, smul_eq_mul]
  have eu := wd .u (by simp)
  have dpos : 0 < d := by omega
  change g.Safe _ _ w
  constructor
  · rw [eu]; exact Nat.mul_pos dpos h.pos
  · rw [eu]
    exact Nat.succ_le_of_lt (h.lo.trans_lt (by
      simpa using Nat.mul_lt_mul_of_pos_right hd h.pos))
  · rw [eu]; exact (Nat.le_div_iff_mul_le h.pos).mp hd'
  · rw [wd _ (seat_ne_j _)]; exact Nat.mul_pos dpos h.active
  · rw [wd _ (seat_ne_j _), h.quiet, Nat.mul_zero]
  · have := h.repeat_spare hd
    unfold w shaved
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.smul_apply, smul_eq_mul]
    omega
  · intro q
    rw [eu, Nat.cast_mul, mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.bound q) (Nat.cast_nonneg d))
    rw [← Nat.cast_mul, Nat.cast_le, Nat.left_distrib]
    refine Nat.add_le_add ?_ ?_
    · simpa only [Finsupp.smul_apply, smul_eq_mul] using wle q
    · split
      · exact Nat.mul_le_mul_right _ hd
      · exact Nat.zero_le _

lemma echoes_norm (g : EncodingParameters) (t : IntegerEncodingPolynomial n) :
    ‖g.echoes t‖ ≤ ‖t‖ * (g.K * integerDivisionNormBound g.R g.H) := by
  rw [MvPolynomial.norm_eq_sum t, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun m _ => ?_)
  rw [mul_left_comm]
  refine norm_sum_le_card_mul ?_ (mul_nonneg (norm_nonneg _) (integerDivisionNormBound_nonneg ..)) fun d _ => ?_
  · rw [Nat.cast_le, calls, Nat.card_Icc]
    have := Nat.div_le_self g.K (m .u)
    omega
  exact norm_mul_le_of_le (norm_monomial ..).le
    ((norm_implant ..).trans norm_integerDivisionPolynomial_le)

lemma Light.echoes (h : g.Light l t) (funded : g.Funded n) :
    g.Ready (l+1) (g.echoes t) := by
  constructor
  · intro w hw
    obtain ⟨m, hm, hw⟩ := mem_support_sum hw
    obtain ⟨d, hd, hw⟩ := mem_support_sum hw
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := mem_support_mul hw
    obtain ⟨i, hi, -, rfl⟩ := implant_support hw₂
    rw [eq_of_mem_support_monomial hw₁]
    exact (h.safe m hm).repeat hd (hi.trans totalDegree_integerDivisionPolynomial_le)
  · exact lt_of_le_of_lt (g.echoes_norm t) <| lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      h.cost (mul_nonneg (Nat.cast_nonneg _) (integerDivisionNormBound_nonneg ..))) funded.fund

section

variable [Algebra ℚ A] (x : ThetaLimit n → A)

lemma Safe.echo_eval (h : g.Safe l s m) (hr : g.r ≤ g.R) (hj : (x .j - g.H)^g.R = 0)
    (z : ℤ) (hd : d ∈ g.calls m) :
    aeval x (g.echo m z d) = z * bounce x g.r m d := by
  obtain ⟨hd, hd'⟩ := Finset.mem_Icc.mp hd
  have dpos : 0 < d := by omega
  have dvd : d ^ g.r ∣ g.H :=
    pow_dvd_pow_of_dvd_of_le (Nat.dvd_factorial dpos (hd'.trans (Nat.div_le_self ..))) hr
  rw [echo, map_mul, aeval_term, aeval_implant, bounce, ← mono_nsmul, ← h.shaved_add hd,
    monoEval_add, monoEval_single, ← aeval_integerDivisionPolynomial dvd hj,
    ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_assoc,
    ← mul_smul_comm, inv_smul_smul₀ (by positivity)]

lemma Light.response_eq (h : g.Light l t) (hr : g.r ≤ g.R) (hj : (x .j - g.H)^g.R = 0) :
    response x g.r g.K t = aeval x t + aeval x (g.echoes t) := by
  conv_rhs => lhs; rw [t.as_sum]
  rw [EncodingParameters.echoes, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have safe := h.safe m hm
  rw [pulses_unfold safe.pos safe.hi, mul_add, aeval_term,
    map_sum, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun d hd =>
    (safe.echo_eval x hr hj _ hd).symm)

end

/-! ## Encoding by induction -/

structure Encodes (g : EncodingParameters) (feeLimit : ℝ) (t u : IntegerEncodingPolynomial n) : Prop where
  pass : ∀ m ∈ u.support, Pass g.e g.k g.a m
  cost : ‖u‖ ≤ feeLimit
  pay {A : Type} [CommRing A] [Algebra ℚ A] (x : ThetaLimit n → A)
    (hb : (2-x .b)^g.R = 0) (hj : (x .j - g.H)^g.R = 0) :
    response x g.r g.K u = aeval x t

lemma encode_aux (funded : g.Funded n) (ready : g.Ready l t)
    (c : ℕ) (hc : g.K < l + c) :
    ∃ u, g.Encodes (c * g.fee n) t u := by
  induction c generalizing l t with
  | zero =>
    have hz : t = 0 := by
      ext m
      rw [AddMonoidAlgebra.coeff_zero]
      by_contra hm
      have safe := ready.safe m (mem_support_iff.mpr hm)
      have := safe.lo.trans safe.hi
      omega
    refine ⟨0, by simp, by simp, ?_⟩
    intro A _ _ x _ _
    simp [response, hz]
  | succ c ih =>
    -- First approximation: compress the input.
    have light := ready.squeeze funded.mild
    -- Correct for its echoes.
    obtain ⟨v, hv⟩ := ih (light.echoes funded) (by omega)
    refine ⟨g.squeeze t - v, ?_, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h | h
      · exact (light.safe m h).pass
      · exact hv.pass m h
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (norm_sub_le ..).trans (add_le_add light.cost hv.cost)
    · intro A _ _ x hb hj
      rw [response_sub, light.response_eq x funded.r_le hj, hv.pay x hb hj,
        add_sub_cancel_right, ready.eval_squeeze x hb]

theorem encode (funded : g.Funded n) (ready : g.Ready 1 t) :
    ∃ u, g.Encodes (g.bill n) t u :=
  encode_aux funded ready g.K (by omega)

end EncodingParameters

/-! ## Seeding from payloads

Pay the payload denominator with the c gadget as necessary; apply
all normalizations and the shutter polynomial; then send the result
as a seed. Here `port` matches the embedding used for the payload
interface; we don't import that interface here or vice versa.
-/

def spanPower (extra : Bool) (a : ℝ) := if extra then 1 - a / 3 else 20 * a

namespace EncodingParameters

abbrev Key (n : ℕ) := Option (Fin n ⊕ Fin n)
def port : Key n → ThetaLimit n := (·.elim .t ThetaLimit.x)

variable (g : EncodingParameters)

/-- Tune the factorial so the overall multiplier will be common. -/
def tune := g.R.factorial / (g.r-1).factorial

def core : Exponent n := Finsupp.single .u 1 + Finsupp.single .j g.R

def divisor (D : ℕ) := if g.e then D else 1

def solvent (D : ℕ) := if g.e then reciprocalPolynomial g.R D else 1

def seed (D : ℕ) (p : MvPolynomial (Key n) ℤ) : IntegerEncodingPolynomial n :=
  monomial g.core (g.tune : ℤ) *
    implant (seat g.e) (selectorPolynomial g.R) *
    (implant .c (g.solvent D) * rename port p)

def price (D : ℕ) (f : MvPolynomial (Key n) ℚ) : ℝ :=
  g.tune * ‖selectorPolynomial g.R‖ *
    ((1 + g.R * (1 + (g.divisor D:ℝ)) ^ g.R) * (g.divisor D * ‖f‖))

structure AdmissibleJetPolynomial (D : ℕ) (f : MvPolynomial (Key n) ℚ) : Prop extends g.Funded n where
  cleared : ∃ p : MvPolynomial (Key n) ℤ,
    map (algebraMap ℤ ℚ) p = C (g.divisor D : ℚ) * f
  wide : ↑(f.totalDegree + (selectorPolynomial g.R).totalDegree + 2*g.N + 1) ≤ g.k ^ spanPower g.e g.a
  jwide : g.R ≤ g.k ^ (20 * g.a)
  cwide : (1 + g.R : ℝ) ≤ g.k ^ (g.a / 8)
  affordable : g.price D f < 2 ^ g.N

lemma solvent_degree (D) : (g.solvent D).totalDegree ≤ if g.e then 1 + g.R else 0 := by
  unfold solvent
  split
  · exact totalDegree_reciprocalPolynomial_le
  · simp

lemma solvent_norm (D) :
    ‖g.solvent D‖ ≤ 1 + g.R * (1 + (g.divisor D:ℝ)) ^ g.R := by
  unfold solvent divisor
  split
  · exact norm_reciprocalPolynomial_le.trans (le_add_of_nonneg_left zero_le_one)
  · rw [norm_one]
    exact le_add_of_nonneg_right (by positivity)

variable {g} {D : ℕ} {p : MvPolynomial (Key n) ℤ} {f : MvPolynomial (Key n) ℚ}

lemma seed_cost (hp : map (algebraMap ℤ ℚ) p = C (g.divisor D : ℚ) * f) :
    ‖g.seed D p‖ ≤ g.price D f := by
  refine norm_mul_le_of_le (norm_mul_le_of_le ?_ (norm_implant ..))
    (norm_mul_le_of_le ((norm_implant ..).trans (solvent_norm ..)) ((norm_rename_le ..).trans ?_))
  · rw [norm_monomial]
    simp
  rw [← MvPolynomial.norm_map (φ := algebraMap ℤ ℚ) (by simp) p, hp]
  exact norm_mul_le_of_le (by rw [norm_C, ← Rat.norm_cast_real, Rat.cast_natCast, norm_natCast]) le_rfl

lemma payload_bound (hp : map (algebraMap ℤ ℚ) p = C (g.divisor D : ℚ) * f)
    {m} (hm : m ∈ (rename port p).support) (q) : m q ≤ f.totalDegree := by
  refine le_trans (((Finsupp.le_degree q m).trans (degree_le_totalDegree hm)).trans
    (totalDegree_rename_le _ _)) ?_
  have he : p.totalDegree = (map (algebraMap ℤ ℚ) p).totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective p (FaithfulSMul.algebraMap_injective ℤ ℚ)]
  rw [he, hp]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

lemma payload_zero {m} (hm : m ∈ (rename port p).support) {q} (hq : q ∉ Set.range port) :
    m q = 0 := by
  rw [support_rename_of_injective (by rintro (_|_) (_|_) <;> simp [port])] at hm
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm
  exact Finsupp.mapDomain_of_notMem_range _ _ hq

lemma cutoff_pos (mild : Mild g.k g.a) : 0 < g.K :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le mild.one) _)

lemma band_main (g : EncodingParameters) {q : ThetaLimit n} (hc : q ≠ .c) (hj : q ≠ .j) :
    band g.e g.k g.a q = g.k ^ spanPower g.e g.a := by
  cases he : g.e <;> simp [band, hc, hj, spanPower]

lemma AdmissibleJetPolynomial.safe (h : g.AdmissibleJetPolynomial D f) (hp : map (algebraMap ℤ ℚ) p = C (g.divisor D : ℚ) * f)
    {m} (hm : m ∈ (g.seed D p).support) : g.Safe 1 (2*g.N) m := by
  obtain ⟨_, hL, _, hR, he⟩ := mem_support_mul hm
  obtain ⟨w₀, h₀, _, h₁, rfl⟩ := mem_support_mul hL
  obtain ⟨_, h₂, w, hw, rfl⟩ := mem_support_mul hR
  obtain ⟨i, hi, his, rfl⟩ := implant_support h₁
  obtain ⟨b, hb, -, rfl⟩ := implant_support h₂
  rw [eq_of_mem_support_monomial h₀] at he
  clear hm hL hR h₁ h₂ h₀ w₀
  have ipos : 0 < i := by
    by_contra! hiz
    rw [Nat.eq_zero_of_le_zero hiz, Finsupp.single_zero, mem_support_iff] at his
    exact his (constantCoeff_selectorPolynomial (h.r_pos.trans_le h.r_le).ne')
  have value (q) :
      m q = (((if .u = q then 1 else 0) + if .j = q then g.R else 0) +
        if seat g.e = q then i else 0) + ((if .c = q then b else 0) + w q) := by
    rw [← he]
    simp only [Finsupp.add_apply, core, Finsupp.single_apply]
  have eu : m .u = 1 := by
    rw [value, payload_zero hw (by rintro ⟨_|_, h⟩ <;> cases h)]
    cases g.e <;> simp [seat]
  have ej : m .j = g.R := by
    rw [value, payload_zero hw (by rintro ⟨_|_, h⟩ <;> cases h)]
    simp
  constructor
  · simp [eu]
  · exact eu.ge
  · exact eu.le.trans (cutoff_pos h.mild)
  · rw [value, ite_eq_left rfl]; omega
  · rw [value, payload_zero hw (by cases g.e <;> rintro ⟨_|_, h⟩ <;> cases h)]
    cases g.e <;> simp [seat]
  · exact ej.ge
  · intro q
    rw [eu, Nat.cast_one, mul_one]
    by_cases hc : q = .c
    · subst q
      have ec : m .c = b := by
        rw [value, payload_zero hw (by rintro ⟨_|_, h⟩ <;> cases h)]
        cases g.e <;> simp [seat]
      rw [ec, ite_eq_right (by simp), Nat.add_zero]
      refine (Nat.cast_le.mpr (hb.trans (solvent_degree ..))).trans ?_
      cases g.e
      · simp [band]
      · simpa [band] using h.cwide
    by_cases hj : q = .j
    · simp [hj, band, ej, h.jwide]
    rw [g.band_main hc hj]
    refine le_trans (Nat.cast_le.mpr ?_) h.wide
    rw [value, ite_eq_right (Ne.symm hj), ite_eq_right (Ne.symm hc)]
    have := payload_bound hp hw q
    have h₁ : (if .u = q then (1:ℕ) else 0) ≤ 1 := by split <;> simp
    have h₂ : (if seat g.e = q then i else 0) ≤ i := by split <;> simp
    have h₃ : (if q = .b then 2*g.N else 0) ≤ 2*g.N := by split <;> simp
    omega

/-- A flat digit setting (in a nilpotent extension, typically). -/
structure NilpotentCoordinateConditions (g : EncodingParameters) (D : ℕ) (on : Bool) (x : ThetaLimit n → A) : Prop where
  binary : (2 - x .b)^g.R = 0
  crown : (x .j - g.H)^g.R = 0
  divisor : (1 - D * x .c)^g.R = 0
  shutter : ((if on then 1 else 2) - x (seat g.e))^g.R = 0

lemma NilpotentCoordinateConditions.solvent {on} {x : ThetaLimit n → A} (h : g.NilpotentCoordinateConditions D on x) :
    aevalUnivariate (x .c) (g.solvent D) * g.divisor D = 1 := by
  rw [EncodingParameters.solvent, EncodingParameters.divisor]
  split
  · rw [mul_comm, aeval_reciprocalPolynomial h.divisor]
  · simp

lemma NilpotentCoordinateConditions.eval_selectorPolynomial {on} {x : ThetaLimit n → A} (h : g.NilpotentCoordinateConditions D on x) :
    aevalUnivariate (x (seat g.e)) (selectorPolynomial g.R) = if on then 1 else 0 := by
  cases on
  · exact aeval_selectorPolynomial_two h.shutter
  · exact aeval_selectorPolynomial_one h.shutter

lemma seed_eval [Algebra ℚ A] (hp : map (algebraMap ℤ ℚ) p = C (g.divisor D : ℚ) * f)
    (hr : g.r ≤ g.R) {on} {x : ThetaLimit n → A} (flat : g.NilpotentCoordinateConditions D on x) :
    (g.r-1).factorial * aeval x (g.seed D p) =
      if on then
        g.R.factorial * x .u * x .j ^ g.R * aeval (x ∘ port) f
      else 0 := by
  have fac : ((g.r-1).factorial : A) * g.tune = g.R.factorial := by
    rw [tune, ← Nat.cast_mul, Nat.mul_div_cancel'
      (Nat.factorial_dvd_factorial (Nat.le_trans (Nat.sub_le ..) hr))]
  have hf : aeval (x ∘ port) p = g.divisor D * aeval (x ∘ port) f := by
    rw [← aeval_map_algebraMap ℚ, hp, map_mul, aeval_C, map_natCast]
  rw [seed, map_mul, map_mul, map_mul, aeval_term, Int.cast_natCast, core, monoEval_add,
    monoEval_single, monoEval_single, pow_one, aeval_implant, aeval_implant, aeval_rename, hf,
    ← mul_assoc (aevalUnivariate (x .c) _), flat.solvent, one_mul, flat.eval_selectorPolynomial]
  split
  · simp only [mul_one, ← mul_assoc, fac]
  · rw [mul_zero, zero_mul, mul_zero]

/-- Successful finite transmission. -/
structure RealizesTruncatedResponse (g : EncodingParameters) (D : ℕ) (f : MvPolynomial (Key n) ℚ)
    (t : IntegerEncodingPolynomial n) : Prop where
  pass : ∀ m ∈ t.support, Pass g.e g.k g.a m
  cost : ‖t‖ ≤ g.bill n
  pay {A : Type} [CommRing A] [Algebra ℚ A] {on} {x : ThetaLimit n → A}
    (flat : g.NilpotentCoordinateConditions D on x) :
    (g.r-1).factorial * response x g.r g.K t =
      if on then
        g.R.factorial * x .u * x .j ^ g.R * aeval (x ∘ port) f
      else 0

/-- Prepare a tape for one payload. -/
theorem AdmissibleJetPolynomial.transmit (h : g.AdmissibleJetPolynomial D f) : ∃ t, g.RealizesTruncatedResponse D f t := by
  obtain ⟨p, hp⟩ := h.cleared
  have ready : g.Ready 1 (g.seed D p) :=
    ⟨fun _ => h.safe hp, (seed_cost hp).trans_lt h.affordable⟩
  obtain ⟨t, ht⟩ := encode h.toFunded ready
  refine ⟨t, ht.pass, ht.cost, ?_⟩
  intro _ _ _ on x flat
  rw [ht.pay x flat.binary flat.crown, seed_eval hp h.r_le flat]

end EncodingParameters

end OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding
