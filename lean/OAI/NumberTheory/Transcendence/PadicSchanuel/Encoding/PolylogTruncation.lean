module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.JetRealization
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolynomialEncoding
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PowerSeries
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds

/-!
# Truncation estimates for polylogarithm lifts

The finite sum for the truncated lift agrees with the polynomial encoding when
evaluated in the jet ring. The discarded terms are estimated in coefficient
ℓ¹ norm. This gives the prescribed jets up to the tail bound and also controls
the common multiplier jet.
-/

@[expose] public noncomputable section

open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding

open OAI.Algebra MvPolynomial PolyAction Calibration Polylogarithm
open scoped MvPolynomialNorm
local notation "τ" => tatePeriod

variable {n : ℕ}

/-! ## Finite polylog sums -/

def liCut (r l : ℕ) (z : ℂ) :=
  ∑ d ∈ Finset.Icc 1 l, z ^ d / (d:ℂ)^r

def truncatedPolylogFactor (r j l : ℕ) (z : ℂ) : ℂ :=
  (r-1).factorial * (liCut (r-j) l z / τ ^ (r-j)) / j.factorial

def seriesCut (r K : ℕ) (m : Exponent n) (q : ThetaLimit n → ℂ) :
    MvPolynomial (ThetaLimit n) ℂ :=
  ∑ j ∈ Finset.range r, C (truncatedPolylogFactor r j (K / m .u) (monoEval m q)) * dot m X ^ j

def truncatedPolylogLift (r K : ℕ) (t : IntegerEncodingPolynomial n) (q : ThetaLimit n → ℂ) : MvPolynomial (ThetaLimit n) ℂ :=
  ∑ m ∈ t.support, C (↑(t.coeff m) : ℂ) * seriesCut r K m q

lemma qCut_nil (r : ℕ) (t : IntegerEncodingPolynomial n) (q) : truncatedPolylogLift r 0 t q = 0 := by
  simp [truncatedPolylogLift, seriesCut, truncatedPolylogFactor, liCut]

/-! ## Tails -/

variable {z : ℂ} {δ W : ℝ}

lemma factor_error (r j l) (hz : ‖z‖ ≤ 1/2) (h : ‖z‖^(l+1) ≤ δ) :
    ‖factor r j z - truncatedPolylogFactor r j l z‖ ≤ (r-1).factorial * (2*δ) := by
  rw [factor, truncatedPolylogFactor, ← sub_div, ← mul_sub, ← sub_div, norm_div]
  have hj : 1 ≤ ‖(j.factorial:ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.factorial_pos j
  apply (div_le_self (norm_nonneg _) hj).trans
  rw [norm_mul, Complex.norm_natCast, norm_div, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_self (norm_nonneg _) (one_le_pow₀ one_le_norm_tau)).trans
  rw [liCut, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1, Nat.cast_add, Nat.cast_one]
  exact (li_tail _ _ hz).trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- Tail cost, given an exponent bound W. -/
def tailCost (n r : ℕ) (W : ℝ) : ℝ :=
  r * ((r-1).factorial * 2) * (1 + Fintype.card (ThetaLimit n) * W) ^ r

lemma tailCost_nonneg (n r) (hW : 0 ≤ W) : 0 ≤ tailCost n r W := by
  unfold tailCost; positivity

lemma lift_error (r K) (t : IntegerEncodingPolynomial n) (q : ThetaLimit n → ℂ)
    (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hw : ∀ m ∈ t.support, ∀ i, (m i : ℝ) ≤ W)
    (hz : ∀ m ∈ t.support, ‖monoEval m q‖ ≤ 1/2)
    (hp : ∀ m ∈ t.support, ‖monoEval m q‖ ^ (K / m .u + 1) ≤ δ) :
    ‖qLift r t q - truncatedPolylogLift r K t q‖ ≤ ‖t‖ * (tailCost n r W * δ) := by
  rw [qLift, truncatedPolylogLift, ← Finset.sum_sub_distrib, MvPolynomial.norm_eq_sum t, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [← mul_sub]
  refine norm_mul_le_of_le (by rw [norm_C]; simp [Int.norm_eq_abs]) ?_
  rw [seriesCut, ← Finset.sum_sub_distrib, tailCost,
    mul_right_comm _ (_ ^ r) δ, mul_assoc (r:ℝ), mul_assoc (r:ℝ)]
  refine norm_sum_le_card_mul (by rw [Finset.card_range]) (by positivity) fun j hj => ?_
  rw [← sub_mul, ← map_sub, mul_assoc _ 2 δ]
  refine norm_mul_le_of_le (by rw [norm_C]; exact factor_error _ _ _ (hz m hm) (hp m hm)) ?_
  refine norm_pow_le_of_le ?_ (le_add_of_nonneg_right (by positivity)) (Finset.mem_range.mp hj).le
  apply (norm_dot_le m (fun i => (norm_X i).le)).trans
  rw [mul_one]
  exact (degree_le_card_mul (hw m hm)).trans (le_add_of_nonneg_left zero_le_one)

/-! ## Jet calculation -/

lemma dot_constant (r : ℕ) (m : Exponent n) :
    (Jet.constant (dot m (Jet.X r)) : ℂ) = 0 := by
  rw [map_dot]
  have e : (Jet.constant ∘ Jet.X r : ThetaLimit n → ℂ) = 0 := funext fun i => Jet.constant_X i
  rw [e, dot_zero]

lemma mono_wave (r : ℕ) (q : ThetaLimit n → ℂ) (m) :
    monoEval m (Jet.expCoordinate r τ q) =
      monoEval m q • IsNilpotent.exp (τ • dot m (Jet.X r)) := by
  induction m using Finsupp.induction_single_one with
  | zero => rw [monoEval_zero, monoEval_zero, one_smul, zero_dot, smul_zero, IsNilpotent.exp_zero]
  | step m i ih =>
    rw [monoEval_add, ih, monoEval_single, pow_one, Jet.expCoordinate, smul_mul_smul_comm,
      monoEval_add, monoEval_single, pow_one, add_dot, single_dot, Nat.cast_one, one_mul,
      smul_add, IsNilpotent.exp_add_of_commute (Commute.all _ _)]
    · exact Jet.isNilpotent (by rw [map_smul, dot_constant, smul_zero])
    · exact Jet.isNilpotent (by rw [map_smul, Jet.constant_X, smul_zero])

lemma mono_wave_pow (r : ℕ) (q : ThetaLimit n → ℂ) (m : Exponent n) (d : ℕ) :
    monoEval m (Jet.expCoordinate r τ q) ^ d =
      monoEval m q ^ d • IsNilpotent.exp ((τ*d) • dot m (Jet.X r)) := by
  rw [← mono_nsmul, mono_wave, mono_nsmul]
  rw [mul_smul, Nat.cast_smul_eq_nsmul]
  simp only [dot, map_nsmul]

def tone (r j d : ℕ) (z : ℂ) : ℂ :=
  (r-1).factorial * ((z ^ d / (d:ℂ) ^ (r-j)) / τ ^ (r-j)) / j.factorial

lemma factorCut_eq (r j l) (z : ℂ) :
    truncatedPolylogFactor r j l z = ∑ d ∈ Finset.Icc 1 l, tone r j d z := by
  rw [truncatedPolylogFactor, liCut, Finset.sum_div, Finset.mul_sum, Finset.sum_div]; rfl

def prefactor (r : ℕ) : ℂ := τ⁻¹ ^ r * (r-1).factorial

variable {r j d : ℕ}

lemma tone_mul (hj : j < r) (hd : 0 < d) (z : ℂ) :
    tone r j d z =
      prefactor r * (((d:ℂ)^r)⁻¹ * (z^d * ((j.factorial:ℂ)⁻¹ * (τ*d)^j))) := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hτ := tatePeriod_ne_zero
  rw [tone, pow_sub₀ _ hd' hj.le, pow_sub₀ _ hτ hj.le, prefactor, inv_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma rational_scale (r : ℕ) (c : ℚ) (z : Jet (ThetaLimit n) r ℂ) :
    c • z = (c:ℂ) • z :=
  (Rat.cast_smul_eq_qsmul ℂ c z).symm

lemma bounce_eq (hr : 0 < r) (hd : 0 < d) (m : Exponent n) (q : ThetaLimit n → ℂ) :
    prefactor r • bounce (Jet.expCoordinate (r-1) τ q) r m d =
      ∑ j ∈ Finset.range r, tone r j d (monoEval m q) • dot m (Jet.X (r-1)) ^ j := by
  have ez : (Jet.constant ((τ*d) • dot m (Jet.X (r-1))) : ℂ) = 0 := by
    rw [map_smul, dot_constant, smul_zero]
  rw [bounce, mono_wave_pow, Jet.exp_eq_sum ez, Nat.sub_add_cancel hr]
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [tone_mul (Finset.mem_range.mp hj) hd, rational_scale,
    Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, smul_pow, mul_pow, mul_smul]

lemma mk_seriesCut (hr : 0 < r) (K : ℕ) (m : Exponent n) (q : ThetaLimit n → ℂ) :
    Jet.mk (r-1) (seriesCut r K m q) =
      prefactor r • pulses (Jet.expCoordinate (r-1) τ q) r K m := by
  simp only [seriesCut, map_sum, map_mul, Jet.mk_C, map_pow, map_dot,
    ← Algebra.smul_def, factorCut_eq, Finset.sum_mul]
  rw [Finset.sum_comm, pulses, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact (bounce_eq hr (Finset.mem_Icc.mp hd).1 m q).symm

lemma mk_qCut (hr : 0 < r) (K : ℕ) (t : IntegerEncodingPolynomial n) (q : ThetaLimit n → ℂ) :
    Jet.mk (r-1) (truncatedPolylogLift r K t q) =
      prefactor r • response (Jet.expCoordinate (r-1) τ q) r K t := by
  rw [truncatedPolylogLift, map_sum, response, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [map_mul, Jet.mk_C, map_intCast, mk_seriesCut hr, mul_smul_comm]

lemma trunc_response {a b : ℕ} (h : a ≤ b) (r K) (t : IntegerEncodingPolynomial n) (q : ThetaLimit n → ℂ) :
    Jet.trunc h (response (Jet.expCoordinate b τ q) r K t) =
      response (Jet.expCoordinate a τ q) r K t := by
  simp only [response, pulses, bounce, map_sum, map_mul, map_intCast, map_rat_smul,
    map_pow, map_monoEval, Jet.trunc_expCoordinate]

/-! ## Algebraic part of exact playback -/

def setting (extra v w : Bool) := if extra then w else v

namespace EncodingParameters

variable {g : EncodingParameters} {X : TorusCenters n} {arc v w : Bool}

lemma nilpotentConditions_torusCenters (hR : 0 < g.R) (hJ : X.J = g.H) (hD : 0 < X.D) :
    g.NilpotentCoordinateConditions X.D (setting g.e v w) (Jet.expCoordinate (g.R-1) τ (X.q arc v w)) := by
  have nil (z : Jet (ThetaLimit n) (g.R-1) ℂ) (hz : Jet.constant z = 0) :
      z ^ g.R = 0 := by
    simpa only [Nat.sub_add_cancel hR] using Jet.pow_eq_zero hz
  constructor
  · exact nil _ (by simp [TorusCenters.q, map_ofNat])
  · exact nil _ (by simp [TorusCenters.q, hJ])
  · have hD' : (X.D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    exact nil _ (by simp [TorusCenters.q, hD'])
  · refine nil _ ?_
    cases g.e <;> simp [TorusCenters.q, seat, setting, apply_ite Jet.constant, map_ofNat]

variable {D : ℕ} {f : JetPolynomial n} {t : IntegerEncodingPolynomial n}

lemma RealizesTruncatedResponse.coeff_cut (ht : g.RealizesTruncatedResponse D f t)
    (hg : g.Funded n) {q : ThetaLimit n → ℂ} {on : Bool}
    (flat : g.NilpotentCoordinateConditions D on (Jet.expCoordinate (g.R-1) τ q))
    (m : Exponent n) (hm : m.degree < g.r) :
    (truncatedPolylogLift g.r g.K t q).coeff m =
      if on then Jet.coeff m (target g.R g.r q f) else 0 := by
  have paid :
      prefactor g.r • response (Jet.expCoordinate (g.R-1) τ q) g.r g.K t =
      if on then target g.R g.r q f else 0 := by
    rw [prefactor, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, ht.pay flat]
    split
    · rfl
    · exact smul_zero _
  have hm' : m.degree ≤ g.r - 1 := by omega
  have le := Nat.sub_le_sub_right hg.r_le 1
  rw [← Jet.coeff_mk hm', mk_qCut hg.r_pos, ← trunc_response le, ← map_smul,
    Jet.coeff_trunc le hm', paid]
  split
  · rfl
  · exact map_zero _

end EncodingParameters

/-! ## Polynomial evaluation at the torus centers -/

def decay (k s : ℝ) (K : ℕ) := Real.exp (-(k^s / 2 * (K + 1 : ℝ)))

def fine (k a : ℝ) := Real.exp (-(k ^ (1 + a / 8)))

lemma fine_nonneg (k a) : 0 ≤ fine k a := (Real.exp_pos _).le

lemma Pass.fits {extra arc} {k a} {m : Exponent n} (hm : Pass extra k a m)
    (mild : Mild k a) (he : extra ≤ arc) :
    Fits arc k a m := by
  cases extra <;> cases arc
  · exact hm.ok.fits
  · exact hm.ok.fits.arc mild.one mild.a_hi
  · exact False.elim ((by decide : ¬true ≤ false) he)
  · exact hm.ok.fits

lemma trace_decay {X : TorusCenters n} {k a s} (mild : Mild k a) (exists_regularSplit : X.RegularSplit k a s)
    {extra arc} (he : extra ≤ arc) (v w) (K : ℕ)
    {m : Exponent n} (hm : Pass extra k a m) :
    ‖monoEval m (X.q arc v w)‖ ^ (K / m .u + 1) ≤ decay k s K := by
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (exists_regularSplit.decay arc v w m (hm.fits mild he)) _).trans
  rw [← Real.exp_nat_mul, decay, Real.exp_le_exp, mul_neg, neg_le_neg_iff,
    mul_comm (↑(K / m .u + 1) : ℝ), mul_assoc]
  have := mild.nonneg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Nat.lt_mul_div_succ K hm.ok.pos

namespace EncodingParameters

def toll (g : EncodingParameters) (n : ℕ) :=
  g.bill n * tailCost n g.r (width g.k g.a)

/-- Sufficient bounds. -/
structure Clear (g : EncodingParameters) (n : ℕ) (s : ℝ) : Prop where
  half : decay g.k s 0 ≤ 1/2
  coarse : g.toll n * decay g.k s 0 ≤ Real.exp (-(g.k ^ s / 4))
  fine : g.toll n * decay g.k s g.K ≤ fine g.k g.a

variable {g : EncodingParameters} {D : ℕ} {f : JetPolynomial n} {t : IntegerEncodingPolynomial n}
variable {s : ℝ} {X : TorusCenters n} {arc : Bool}

lemma RealizesTruncatedResponse.trace (ht : g.RealizesTruncatedResponse D f t)
    (mild : Mild g.k g.a) (clear : g.Clear n s)
    (exists_regularSplit : X.RegularSplit g.k g.a s) (he : g.e ≤ arc)
    (v w) (K : ℕ) :
    ‖qLift g.r t (X.q arc v w) - truncatedPolylogLift g.r K t (X.q arc v w)‖ ≤
      g.toll n * decay g.k s K := by
  have hw := width_nonneg mild.nonneg g.a
  have hd : 0 ≤ decay g.k s K := (Real.exp_pos _).le
  rw [toll, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht.cost
    (mul_nonneg (tailCost_nonneg _ _ hw) hd))
  refine lift_error _ _ _ _ hw hd
    (fun m hm => (ht.pass m hm).bound mild) (fun m hm => ?_)
    (fun m hm => trace_decay mild exists_regularSplit he v w K (ht.pass m hm))
  simpa using (trace_decay mild exists_regularSplit he v w 0 (ht.pass m hm)).trans clear.half

/-- Successful playback at one corner. -/
structure ApproximateJetRealization (g : EncodingParameters) (s : ℝ) (f : JetPolynomial n) (q : ThetaLimit n → ℂ) (on : Bool)
    (z : MvPolynomial (ThetaLimit n) ℂ) : Prop where
  peak (m) : ‖z.coeff m‖ ≤ Real.exp (-(g.k ^ s / 4))
  error (m : Exponent n) (h : m.degree < g.r) :
    ‖z.coeff m - (if on then Jet.coeff m (target g.R g.r q f) else 0)‖ ≤ fine g.k g.a
  mute (off : on = false) (m) : ‖z.coeff m‖ ≤ fine g.k g.a

lemma heard_zero (g : EncodingParameters) (s : ℝ) (f : JetPolynomial n) (q : ThetaLimit n → ℂ) :
    g.ApproximateJetRealization s f q false 0 := by
  constructor
  · intro m
    simpa [AddMonoidAlgebra.coeff_zero] using (Real.exp_pos (-(g.k ^ s / 4))).le
  · simp [fine_nonneg]
  · simp [fine_nonneg]

lemma RealizesTruncatedResponse.heard (ht : g.RealizesTruncatedResponse X.D f t) (hg : g.Funded n) (clear : g.Clear n s)
    (exists_regularSplit : X.RegularSplit g.k g.a s) (hJ : X.J = g.H) (hD : 0 < X.D)
    (he : g.e ≤ arc) (v w) :
    g.ApproximateJetRealization s f (X.q arc v w) (setting g.e v w) (Polylogarithm.lift g.r t (X.ℓ arc v w)) := by
  rw [lift, show spin ∘ X.ℓ arc v w = X.q arc v w from funext (exists_regularSplit.exp arc v w)]
  have err (m : Exponent n) (hm : m.degree < g.r) :
      ‖(qLift g.r t (X.q arc v w)).coeff m -
        (if setting g.e v w then Jet.coeff m (target g.R g.r (X.q arc v w) f) else 0)‖ ≤
        fine g.k g.a := by
    rw [← ht.coeff_cut hg (nilpotentConditions_torusCenters (hg.r_pos.trans_le hg.r_le) hJ hD) m hm, ← coeff_sub]
    exact (norm_coeff_le _ _).trans ((ht.trace hg.mild clear exists_regularSplit he v w g.K).trans clear.fine)
  refine ⟨fun m => ?_, err, fun off m => ?_⟩
  · have h := (ht.trace hg.mild clear exists_regularSplit he v w 0).trans clear.coarse
    rw [qCut_nil, sub_zero] at h
    exact (norm_coeff_le _ _).trans h
  · by_cases hm : m.degree < g.r
    · simpa [off] using err m hm
    · have hlt : (qLift g.r t (X.q arc v w)).totalDegree < m.degree :=
        (totalDegree_qLift ..).trans_lt (by have := hg.r_pos; omega)
      exact (norm_eq_zero.mpr (coeff_eq_zero_of_totalDegree_lt hlt)).le.trans (fine_nonneg ..)

end EncodingParameters

/-! ## Bounds for the common multiplier -/

def gain (n R J : ℕ) : ℝ := (J:ℝ)^R * ‖Jet.repr (commonMultiplierJet (n := n) R 1)‖

lemma commonMultiplierJet_eq_smul (R : ℕ) (q : ThetaLimit n → ℂ) :
    commonMultiplierJet R q = (q .u * q .j ^ R) • commonMultiplierJet R 1 := by
  simp only [commonMultiplierJet, Jet.expCoordinate, Pi.one_apply, one_smul]
  rw [smul_pow, mul_smul_comm (q .u), smul_mul_smul_comm]

variable {X : TorusCenters n} {k a s : ℝ}

lemma amp_small (R : ℕ) (exists_regularSplit : X.RegularSplit k a s)
    (quiet : gain n R X.J ≤ Real.exp (3/4 * k^s))
    (arc v w) (m) :
    ‖Jet.coeff m (commonMultiplierJet R (X.q arc v w))‖ ≤ 1 := by
  rw [commonMultiplierJet_eq_smul, map_smul, norm_smul, norm_mul, norm_pow, TorusCenters.q, TorusCenters.q,
    Complex.norm_natCast, mul_assoc]
  rw [← Jet.coeff_repr]
  have inner :
      (X.J:ℝ)^R * ‖(Jet.repr (commonMultiplierJet (n := n) R 1)).coeff m‖ ≤ gain n R X.J :=
    mul_le_mul_of_nonneg_left (norm_coeff_le _ _) (by positivity)
  refine (mul_le_mul exists_regularSplit.u_upper (inner.trans quiet) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma amp_lower (R : ℕ) (exists_regularSplit : X.RegularSplit k a s) (hk : 0 ≤ k)
    (hJ : 0 < X.J) (arc v w) :
    Real.exp (-(3 * k^s)) ≤ ‖Jet.constant (commonMultiplierJet R (X.q arc v w))‖ := by
  rw [commonMultiplierJet, map_mul, map_mul, map_pow, Jet.constant_expCoordinate, Jet.constant_expCoordinate, map_natCast,
    TorusCenters.q, TorusCenters.q, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by exact_mod_cast hJ)))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos R))
  exact (Real.exp_le_exp.mpr (by linarith only [Real.rpow_nonneg hk s])).trans exists_regularSplit.u_lower

end OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding
