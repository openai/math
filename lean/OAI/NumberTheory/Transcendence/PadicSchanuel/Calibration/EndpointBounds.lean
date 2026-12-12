module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.LocalBounds

/-!
# Bounds for specialized torus coordinates

Logarithmic height bounds for the coefficients give decay for the
specialized monomials, both at archimedean and finite places.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open PolyAction Filter Real OAI.NumberTheory.Transcendence.Schanuel.Places

public structure Margin (n : ℕ) (k a s d : ℝ) : Prop where
  s_le : s ≤ 1
  depth : 2 * log 2 + cap k a < d * k ^ a
  debt : d * k ^ a ≤ k
  total : Fintype.card (ThetaLimit n) * (cap k a * k ^ (1 - a / 3)) ≤ k ^ s / 2
  tate : k + π ≤ k ^ 2 * ‖tatePeriod‖

section
variable {I : Type} {C : GrowthScale I}

public lemma margin (n : ℕ) {s d : ℝ} (hs : s ∈ C.interval) (hd : 0 < d) :
    ∀ᶠ i in C.U, Margin n (C.k i) C.a s d := by
  have sl : 1 - C.a / 4 ≤ s := hs.1
  have su : s ≤ 1 - C.a / 8 := hs.2
  have ap : 0 < C.a / 10000 := by linarith [C.a_pos]
  have po : C.PowerLowerBound (fun i => d * C.k i ^ C.a) C.a := by
    simpa using ((C.hasPowerOrder_const hd).hi.mul (C.rpow_powerLowerBound C.a))
  have cr : C.Rate (fun i => cap (C.k i) C.a) (C.a / 10000) := C.kpow_rate _
  have tate : C.PowerLowerBound (fun i => C.k i ^ 2 * ‖tatePeriod‖) 2 := by
    simpa using (C.height_hasPowerOrder.pow 2).hi.mul (C.hasPowerOrder_const (norm_pos_iff.mpr tatePeriod_ne_zero)).hi
  filter_upwards [((C.rate_const (2 * log 2) ap.le).add cr).vs po (by linarith),
    ((C.kpow_rate C.a).const_mul d).vs C.height_hasPowerOrder.hi (by linarith [C.a_lt]),
    ((cr.mul (C.kpow_rate (1-C.a/3))).const_mul (Fintype.card (ThetaLimit n))).vs
      ((C.rpow_powerLowerBound s).div_const zero_lt_two) (by linarith),
    (C.height_hasPowerOrder.rate.add_const π zero_le_one).vs tate (by norm_num)]
    with i hi hi' hi'' hi'''
  exact ⟨by linarith, hi, hi'.le, hi''.le, hi'''.le⟩

private lemma basic_price (C : GrowthScale I) (i) {n : ℕ} (q : ThetaLimit n) :
    cap (C.k i) C.a * C.k i ^ premium C.a q ≤ C.k i := by
  rw [cap, ← rpow_add (C.k_pos i)]
  apply (C.kpow_mono i (e := 1) _).trans (rpow_one _).le
  cases q <;> simp only [premium] <;> linarith [C.a_pos, C.a_lt]

private lemma band_price (C : GrowthScale I) (i) (arc : Bool) {n : ℕ} (q : ThetaLimit n) :
    band arc (C.k i) C.a q * C.k i ^ premium C.a q ≤ C.k i ^ (1 - C.a / 3) := by
  rw [band]
  split_ifs with hc he hj
  · subst q
    rw [premium, ← rpow_add (C.k_pos i)]
    exact C.kpow_mono i (by linarith [C.a_pos])
  · rw [zero_mul]
    exact (C.kpow_pos ..).le
  · rw [← rpow_add (C.k_pos i)]
    apply C.kpow_mono
    cases q with
    | c => contradiction
    | _ => simp only [premium]; linarith [C.a_lt]
  · have : premium C.a q = 0 := by
      have : q ≠ .j := fun h => hj (Or.inl h)
      cases q <;> first | rfl | contradiction
    simp [this]

end

private lemma av_cases (v : Place) :
    (v.a = 0 ∧ IsNonarchimedean v.abv) ∨ v.a = 1 := by
  cases v with
  | fin w => exact .inl ⟨rfl, w.nonarch⟩
  | arch _ => exact .inr rfl

private lemma mild_one {v : Place} {x : ℂ} (h : v.abv x < exp (-(v.a * log 2))) :
    |v.log (1+x)| ≤ v.a := by
  rcases av_cases v with ⟨a, na⟩|a
  · simp only [a, zero_mul, neg_zero, exp_zero] at h
    have : v.abv (1+x) = 1 := Radicals.near_value na (by simpa using h)
    simp [Place.log, this, a]
  rw [a, one_mul, exp_neg, exp_log zero_lt_two] at h
  have up := v.abv.add_le 1 x
  have lo := v.abv.add_le (1+x) (-x)
  rw [map_one] at up
  rw [add_neg_cancel_right, map_one, v.abv.map_neg] at lo
  have up' := Real.log_le_sub_one_of_pos (show 0 < v.abv (1+x) by linarith)
  have lo' := log_le_log (show 0 < (2 : ℝ)⁻¹ by norm_num) (show _ ≤ v.abv (1+x) by linarith)
  rw [log_inv] at lo'
  rw [Place.log, abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos zero_lt_two]

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

public structure Ready (A : Preset B) (i : I) (N : ℕ) (S : Shot) (s : ℝ) : Prop where
  margin : Margin n (C.k i) C.a s (-log ‖t‖)
  tame : Radicals.Tame N S.v.abv
  envelope : Envelope A i N S.place (S.v.a * cap (C.k i) C.a) (cap (C.k i) C.a)
  radius_u : S.v.abv S.u = exp (-(C.k i ^ s) / N / S.h (C.k i) C.a)
  radius_y : S.v.abv S.y = exp (log ‖t‖ * C.k i ^ C.a / N / S.h (C.k i) C.a)

@[expose] public def Preset.center (A : Preset B) (i : I) (N : ℕ) (S : Shot) (arc : Bool) :
    ThetaLimit n → ℂ
  | .u => S.u ^ N
  | .t => if arc then S.y ^ N else S.σ (A.raw i .t)
  | .x j => if arc then 1 + B.rise i N S j else S.σ (A.raw i (.x j))
  | .j => S.σ (A.raw i .j)
  | .c => S.σ (A.raw i .c)
  | .b => S.σ (A.raw i .b)
  | .v => S.σ (A.raw i .v)
  | .w => S.σ (A.raw i .w)

namespace Ready
variable {A : Preset B} {i : I} {N : ℕ} [NeZero N] {S : Shot} {s : ℝ}
variable (h : Ready A i N S s)
include h

local notation "k" => C.k i
local notation "a" => C.a
local notation "h₀" => S.h k a

public lemma u_pow : S.v.abv (S.u ^ N) = exp (-(k ^ s) / h₀) := by
  rw [map_pow, h.radius_u, ← exp_nat_mul, ← mul_div_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

public lemma y_pow : S.v.abv (S.y ^ N) = exp (log ‖t‖ * k ^ a / h₀) := by
  rw [map_pow, h.radius_y, ← exp_nat_mul, ← mul_div_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

private lemma arc_bound (j) : S.v.abv (B.rise i N S j) < exp (-(S.v.a * log 2)) := by
  have total :
      S.v.a * log 2 + (S.v.a * cap k a + log ‖t‖ * k ^ a / h₀) < -(S.v.a * log 2) := by
    rcases av_cases S.v with ⟨ha, -⟩ | ha
    · simp only [Shot.h, ha, ↓reduceIte, mul_div_cancel_right₀ _ (C.kpow_pos i a).ne']
      linarith [B.tlog_neg]
    · simp only [Shot.h, ha, one_ne_zero, ↓reduceIte, one_mul, div_one]
      linarith [h.margin.depth]
  have nn := mul_nonneg S.v.a_nonneg (log_pos one_lt_two).le
  refine lt_of_le_of_lt ?_ (exp_lt_exp.mpr total)
  exact S.v.rise_geom _ (B.coeff_zero ..) _ _
    (fun d => by
      rw [S.map_abv]
      exact (S.place.abv_le_exp_log _).trans (exp_le_exp.mpr (h.envelope.coeff _ d)))
    h.y_pow.le (by linarith)

public lemma branch (M : Marks A i N) (j) :
    Radicals.Branch N S.v.abv (B.rise i N S j) (M.root true S (.x j)) :=
  Radicals.branchRoot_spec h.tame
    ((h.arc_bound j).trans_le (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg S.v.a_nonneg (log_pos one_lt_two).le))))

public lemma root (M : Marks A i N) (arc q) :
    M.root arc S q ^ N = A.center i N S arc q := by
  have raw q : (S.σ (M.r q)) ^ N = S.σ (A.raw i q) := by
    rw [← map_pow, M.r_pow]
  cases q with
  | u => rfl
  | x j =>
    cases arc
    · exact raw _
    · exact (h.branch M j).pow
  | t =>
    cases arc
    · exact raw _
    · rfl
  | _ => exact raw _

private lemma price (arc q) : let x := A.center i N S arc q
    x ≠ 0 ∧ S.v.log x ≤ S.v.a * cap k a * k ^ premium a q ∧ |S.v.log x| ≤ k := by
  have avn := S.v.a_nonneg
  have av1 : S.v.a ≤ 1 := (av_cases S.v).elim
    (fun hv => hv.1.le.trans zero_le_one) Eq.le
  have ko := (C.one_lt_k i).le
  have kp := C.k_pos i
  have hp : 1 ≤ h₀ := by
    unfold Shot.h; split
    · exact one_le_rpow ko C.a_pos.le
    · exact le_rfl
  have cp : 1 ≤ cap k a := one_le_rpow ko (div_nonneg C.a_pos.le (by norm_num))
  have cp0 := zero_le_one.trans cp
  have raw r :
      S.σ (A.raw i r) ≠ 0 ∧
      S.v.log (S.σ (A.raw i r)) ≤ S.v.a * cap k a * k ^ premium a r ∧
        |S.v.log (S.σ (A.raw i r))| ≤ k := by
    rw [show S.v.log (S.σ _) = S.place.log (A.raw i r) by simp [Place.log, S.map_abv]]
    refine ⟨(map_ne_zero _).mpr (A.raw_ne i r), h.envelope.upper r, ?_⟩
    apply le_trans _ (basic_price C i r)
    exact abs_le'.mpr ⟨(h.envelope.upper r).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left cp0 av1) (C.kpow_pos ..).le), h.envelope.lower r⟩
  have deep {d x} (e : S.v.abv x = exp (-d / h₀)) (dn : 0 ≤ d) (db : d ≤ k) (r : ThetaLimit n) :
      x ≠ 0 ∧ S.v.log x ≤ S.v.a * cap k a * k ^ premium a r ∧ |S.v.log x| ≤ k := by
    have pp := zero_le_one.trans hp
    rw [Place.log, e, log_exp, neg_div]
    refine ⟨fun hx => (exp_pos _).ne (by simpa [hx] using e),
      le_trans (neg_nonpos.mpr (by positivity)) (by positivity), ?_⟩
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ d / h₀)]
    exact (div_le_self dn hp).trans db
  cases q with
  | u =>
    exact deep h.u_pow (C.kpow_pos ..).le
      ((C.kpow_mono i h.margin.s_le).trans (rpow_one _).le) _
  | x j =>
    cases arc
    · exact raw _
    have small := h.arc_bound j
    have mild := mild_one small
    refine ⟨Radicals.plus_ne (small.trans_le (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg avn (log_pos one_lt_two).le)))),
      (le_abs_self _).trans (mild.trans ?_), mild.trans (av1.trans ko)⟩
    simpa [premium] using le_mul_of_one_le_right avn cp
  | t =>
    cases arc
    · exact raw _
    exact deep (by rw [neg_mul, neg_neg]; exact h.y_pow)
      (mul_nonneg (neg_nonneg.mpr B.tlog_neg.le) (C.kpow_pos ..).le) h.margin.debt _
  | _ => exact raw _

public lemma ne (arc q) : A.center i N S arc q ≠ 0 := (h.price ..).1

private lemma decay (U : Finset (ThetaLimit n)) (hu : ThetaLimit.u ∈ U)
    (arc m) (fits : Fits arc k a m) :
    S.v.abv (monoEval m (TorusPaths.maskOne U (A.center i N S arc))) ≤
      exp (-(k^s/2/h₀ * m .u)) := by
  have hp := S.h_pos (C.k_pos i) a
  have kp := C.k_pos i
  have av := S.v.a_nonneg
  have cp : 0 < cap k a := C.kpow_pos ..
  let x := TorusPaths.maskOne U (A.center i N S arc)
  let t := cap k a * k ^ (1-a/3)
  have tp : 0 < t := by unfold t; positivity
  let r (q) := (S.v.a*t - if q = ThetaLimit.u (n:=n) then k^s/h₀ else 0) * m .u
  have e (q) : m q * S.v.log (x q) ≤ r q := by
    by_cases eq : q = .u
    · subst q
      have ex : S.v.log (x .u) = -(k^s/h₀) := by
        have xu : x .u = S.u ^ N := by rw [show x .u = _ from ite_eq_left hu]; rfl
        rw [xu, Place.log, h.u_pow, log_exp, neg_div]
      unfold r
      rw [ex, ite_eq_left rfl, mul_comm]
      rw [sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)
    have bd : S.v.log (x q) ≤ S.v.a * cap k a * k ^ premium a q := by
      unfold x TorusPaths.maskOne
      split
      · exact (h.price ..).2.1
      rw [Place.log_one]
      positivity
    calc
      _ ≤ band arc k a q * m .u * (S.v.a * cap k a * k ^ premium a q) :=
        (mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (fits q) (by positivity))
      _ = S.v.a * cap k a * (band arc k a q * k ^ premium a q) * m .u := by ring
      _ ≤ S.v.a * cap k a * k ^ (1-a/3) * m .u := by
        gcongr; exact band_price ..
      _ = _ := by unfold r t; rw [ite_eq_right eq]; ring
  have budget : Fintype.card (ThetaLimit n) * (S.v.a * t) ≤ k ^ s / 2 / h₀ := by
    rcases av_cases S.v with ⟨ha, -⟩|ha
    · rw [ha, zero_mul, mul_zero]; positivity
    · simpa [ha, Shot.h, t] using h.margin.total
  rw [monoEval_prod, map_prod]
  calc
    _ ≤ ∏ q, exp (r q) := by
      refine Finset.prod_le_prod₀ (fun _ _ => S.v.abv.nonneg _) fun q _ => ?_
      apply (S.v.abv_le_exp_log _).trans
      rw [exp_le_exp, Place.log_pow]
      exact e q
    _ ≤ _ := by
      rw [← exp_sum, exp_le_exp]
      simp only [r, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← neg_mul]
      gcongr
      linarith only [budget, show k ^ s / h₀ = 2 * (k ^ s / 2 / h₀) by ring]

public lemma good (M : Marks A i N) (arc : Bool) : M.Good arc S s where
  tame := h.tame
  envelope := h.envelope
  radius_u := h.radius_u
  radius_y := h.radius_y
  branch := h.branch M
  ne q e := h.ne arc q (by rw [← h.root M, e, zero_pow (NeZero.ne N)])
  decay U hu m fits := by
    apply le_trans _ (h.decay U hu arc m fits)
    change S.v.abv (powMonoidHom N (monoEval ..)) ≤ _
    rw [map_monoEval]
    apply le_of_eq
    congr 2
    funext q
    by_cases e : q ∈ U <;> simp [TorusPaths.maskOne, e, h.root]

/-- The archimedean endpoint bounds imply decay at the corresponding torus centers. -/
public lemma exists_regularSplit (arch : S.v.a = 1) {F : TorusCenters n}
    (ctr : ∀ arc, F.q arc false false = A.center i N S arc) : F.RegularSplit k a s := by
  have norm (x) : ‖x‖ = S.v.abv x := by rw [S.normal arch]; rfl
  have hp : h₀ = 1 := by simp [Shot.h, arch]
  have u : ‖F.u‖ = exp (-(k^s)) := by
    change ‖F.q false false false .u‖ = _
    rw [ctr, norm]
    simpa [Preset.center, hp] using h.u_pow
  let U (v w : Bool) := Finset.univ.filter fun q : ThetaLimit n =>
    (q ≠ .v ∨ v = false) ∧ (q ≠ .w ∨ w = false)
  have eq (arc v w) : F.q arc v w = TorusPaths.maskOne (U v w) (A.center i N S arc) := by
    rw [← ctr]
    funext q
    cases q with
    | v => cases v <;> simp [TorusPaths.maskOne, U, TorusCenters.q]
    | w => cases w <;> simp [TorusPaths.maskOne, U, TorusCenters.q]
    | _ => simp [TorusPaths.maskOne, U, TorusCenters.q]
  have kp := C.kpow_pos i s
  refine ⟨fun arc v w q => ?_, fun arc v w q => ?_, fun arc v w m fits => ?_,
    by rw [u, exp_le_exp]; linarith, by rw [u, exp_le_exp]; linarith⟩
  · rw [eq, TorusPaths.maskOne]
    split
    · exact h.ne arc q
    · exact one_ne_zero
  · rw [TorusCenters.ℓ, norm_div, div_le_iff₀ (norm_pos_iff.mpr tatePeriod_ne_zero)]
    apply le_trans _ h.margin.tate
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.log_im, Complex.log_re]
    apply add_le_add _ (Complex.abs_arg_le_pi _)
    rw [norm, eq, TorusPaths.maskOne]
    split
    · exact (h.price ..).2.2
    · simpa using (C.k_pos i).le
  · rw [eq, norm]
    simpa [hp] using h.decay (U v w) (by simp [U]) arc m fits

end Ready

/-- A shot at a given archimedean embedding. -/
@[expose] public def Shot.arch (σ : Arch) (u y : ℂ) : Shot where
  place := .arch σ
  v := .arch 1
  σ := σ.toAlgHom.toRingHom
  u := u
  y := y
  map_a := rfl
  map_abv _ := rfl
  normal _ := rfl

public lemma Preset.torusCenters_q_eq_center (A : Preset B) (i : I) (N) (σ : Arch) (u y : ℂ) (arc) :
    (A.torusCenters i σ (u ^ N) (y ^ N)).q arc false false =
      A.center i N (.arch σ u y) arc := by
  funext q
  cases q with
  | x j =>
    cases arc
    · rfl
    · rw [center, ite_eq_left rfl, Base.rise, add_sub_cancel]
      rfl
  | t => cases arc <;> rfl
  | b | v | w => exact (map_ofNat σ 2).symm
  | _ => simp [center, TorusCenters.q, torusCenters, Shot.arch, raw]

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
