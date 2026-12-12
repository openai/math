module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The finite part of a p-adic unit
-/

@[expose] public section
noncomputable section

namespace PadicInt

open OAI.NumberTheory.Transcendence PadicComplex NormedSpace

variable {p : ℕ} [hp : Fact p.Prime]

/-- Units viewed in Cp. -/
def inCp : ℤ_[p]ˣ →* ℂ_[p] :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).toMonoidHom.comp (Units.coeHom _)

lemma inCp_def (x : ℤ_[p]ˣ) :
    inCp x = algebraMap ℚ_[p] ℂ_[p] (x : ℤ_[p]) := rfl

@[simp] lemma norm_inCp (x : ℤ_[p]ˣ) : ‖inCp x‖ = 1 := by
  simp [inCp_def]

@[simp] lemma inCp_ne_zero (x : ℤ_[p]ˣ) : inCp x ≠ 0 :=
  norm_pos_iff.mp (by simp)

def torsionExponent (p : ℕ) : ℕ := if p = 2 then 2 else p - 1

lemma torsionExponent_pos (p : ℕ) [hp : Fact p.Prime] : 0 < torsionExponent p := by
  have := hp.out.two_le
  unfold torsionExponent
  split <;> omega

/-- Radius corresponding to `2p`. -/
def principalRadius (p : ℕ) [Fact p.Prime] : ℝ := ‖(2 * p : ℂ_[p])‖

lemma principalRadius_pos (p : ℕ) [hp : Fact p.Prime] : 0 < principalRadius p :=
  norm_pos_iff.mpr (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp.out.ne_zero))

private lemma norm_two_two : ‖(2 : ℂ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using LogTheory.norm_p 2 ℂ_[2]

private lemma norm_two_odd (h : p ≠ 2) : ‖(2 : ℂ_[p])‖ = 1 := by
  have : ‖((2:ℕ) : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.out.two_le (Ne.symm h))))
  simpa only [map_ofNat, Nat.cast_ofNat] using (norm_algebraMap' ℂ_[p] _).trans this

lemma principalRadius_lt (p : ℕ) [hp : Fact p.Prime] : principalRadius p < expRadius p := by
  rw [principalRadius, norm_mul, LogTheory.norm_p]
  by_cases h : p = 2
  · subst p
    rw [norm_two_two]
    apply lt_of_lt_of_le _ (inv_p_le_expRadius 2)
    norm_num
  · rw [norm_two_odd h, one_mul, ← expRadius_pow]
    have := hp.out.two_le
    simpa using pow_lt_pow_right_of_lt_one₀ (expRadius_pos p) (expRadius_lt_one p)
      (show 1 < p-1 by omega)


private lemma norm_pow_sub_one (x : ℤ_[p]ˣ) :
    ‖inCp x ^ torsionExponent p - 1‖ ≤
      ‖(torsionExponent p : ℂ_[p])‖ * principalRadius p := by
  rw [inCp_def, ← map_pow, ← map_one (algebraMap ℚ_[p] ℂ_[p]),
    ← map_sub, norm_algebraMap', ← coe_pow, ← coe_one, ← coe_sub, ← norm_def,
    principalRadius, norm_mul, LogTheory.norm_p p]
  by_cases h : p = 2
  · subst p
    rw [torsionExponent, ite_eq_left rfl, Nat.cast_ofNat, norm_two_two]
    refine le_trans ((norm_le_pow_iff_mem_span_pow _ 3).mpr ?_) (by norm_num)
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, map_one, map_pow, sub_eq_zero]
    have e : ∀ u : (ZMod (2^3))ˣ, (u : ZMod (2^3)) ^ 2 = 1 := by decide
    exact e (Units.map (toZModPow 3).toMonoidHom x)
  · have hc : ‖((p-1 : ℕ) : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
        Padic.norm_natCast_p_sub_one]
    rw [torsionExponent, ite_eq_right h, hc, norm_two_odd h]
    refine le_trans ((norm_le_pow_iff_mem_span_pow _ 1).mpr ?_) (by simp)
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, map_one, map_pow, sub_eq_zero]

    have e (u : (ZMod (p^1))ˣ) : u ^ (p-1) = 1 := by
      simpa [ZMod.card_units_eq_totient, Nat.totient_prime hp.out] using pow_card_eq_one (x := u)
    exact congrArg Units.val (e (Units.map (toZModPow 1).toMonoidHom x))

private lemma pow_near (x : ℤ_[p]ˣ) :
    ‖inCp x ^ torsionExponent p - 1‖ < expRadius p :=
  (norm_pow_sub_one x).trans_lt
    ((mul_le_of_le_one_left (principalRadius_pos p).le
      (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt (principalRadius_lt p))

lemma log_inCp_le (x : ℤ_[p]ˣ) : ‖log (inCp x)‖ ≤ principalRadius p := by
  have h := norm_pow_sub_one x
  rw [← norm_log (pow_near x), log_pow, norm_mul] at h
  exact le_of_mul_le_mul_left h
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (torsionExponent_pos p).ne'))

lemma log_inCp_lt (x : ℤ_[p]ˣ) : ‖log (inCp x)‖ < expRadius p :=
  (log_inCp_le x).trans_lt (principalRadius_lt p)

private lemma root_pow (x : ℤ_[p]ˣ) :
    (inCp x / exp (log (inCp x))) ^ torsionExponent p = 1 := by
  rw [div_pow, ← LogTheory.exp_nat_mul (log_inCp_lt x), ← log_pow, exp_log (pow_near x)]
  exact div_self (pow_ne_zero _ (inCp_ne_zero _))


variable (ι : qbar →+* ℂ_[p])

private lemma lift_root {z : ℂ_[p]} {m : ℕ} (hm : 0 < m) (hz : z^m = 1) :
    ∃ a, ι a = z := by
  let := ι.toAlgebra
  change z ∈ (⊥ : IntermediateField qbar ℂ_[p])
  rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure qbar ℂ_[p])]
  exact IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)

/-- The root-of-unity factor is the unique root of order dividing p-1 (or 2
for p = 2) congruent to x modulo 2p. -/
def IsFinitePart (x : ℤ_[p]ˣ) (a : qbar) : Prop :=
  a ^ torsionExponent p = 1 ∧ ‖inCp x - ι a‖ ≤ principalRadius p

lemma isFinitePart_iff (x : ℤ_[p]ˣ) (a : qbar) :
    IsFinitePart ι x a ↔ ι a = inCp x / exp (log (inCp x)) := by
  constructor
  · rintro ⟨ha,h⟩
    have ha' : ι a ^ torsionExponent p = 1 := by rw [← map_pow,ha,map_one]
    have hn : ‖ι a‖ = 1 := by
      calc
        _ = ‖inCp x‖ := LogTheory.norm_eq_of_sub_lt (by
          rw [norm_sub_rev,norm_inCp]
          exact h.trans_lt ((principalRadius_lt p).trans (expRadius_lt_one p)))
        _ = _ := norm_inCp x

    have hne : ι a ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact one_pos)
    have hl : log (ι a) = 0 := by
      have := congrArg log ha'
      rw [log_pow,log_one] at this
      exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr (torsionExponent_pos p).ne')
    have hdiv : ‖inCp x / ι a - 1‖ < expRadius p := by
      rw [div_sub_one hne, norm_div, hn, div_one]
      exact h.trans_lt (principalRadius_lt p)
    have he : log (inCp x / ι a) = log (inCp x) := by
      rw [div_eq_mul_inv, log_mul (inCp_ne_zero _) (inv_ne_zero hne), log_inv, hl]
      simp
    rw [← he, exp_log hdiv, div_div_eq_mul_div, mul_div_cancel_left₀ _ (inCp_ne_zero _)]
  · intro h
    constructor
    · apply ι.injective
      rw [map_pow,h,root_pow,map_one]
    · have hn := LogTheory.norm_exp_sub_one (log_inCp_lt x)
      have he := LogTheory.close_norm (hn.trans_lt ((log_inCp_lt x).trans (expRadius_lt_one p)))
      rw [h, ← mul_one_div (inCp x), ← mul_one_sub,
        one_sub_div (PadicComplex.exp_ne_zero (log_inCp_lt x)), norm_mul, norm_div,
        norm_inCp, he, hn, div_one, one_mul]
      exact log_inCp_le x

lemma existsUnique_finitePart (x : ℤ_[p]ˣ) : ∃! a, IsFinitePart ι x a := by
  simp only [isFinitePart_iff]
  obtain ⟨a, ha⟩ := lift_root ι (torsionExponent_pos p) (root_pow x)
  exact ⟨a,ha,fun b hb => ι.injective (hb.trans ha.symm)⟩

private lemma chosen (x : ℤ_[p]ˣ) :
    ι (existsUnique_finitePart ι x).exists.choose = inCp x / exp (log (inCp x)) :=
  (isFinitePart_iff ..).mp (existsUnique_finitePart ι x).exists.choose_spec

def finitePart : ℤ_[p]ˣ →* qbar where
  toFun x := (existsUnique_finitePart ι x).exists.choose
  map_one' := ι.injective (by rw [chosen, map_one, log_one, exp_zero, div_one,map_one])
  map_mul' x y := ι.injective (by
    rw [map_mul, chosen, chosen, chosen, map_mul,
      log_mul (inCp_ne_zero _) (inCp_ne_zero _),
      LogTheory.exp_add (log_inCp_lt x) (log_inCp_lt y), div_mul_div_comm])

lemma finitePart_spec (x : ℤ_[p]ˣ) : IsFinitePart ι x (finitePart ι x) :=
  (existsUnique_finitePart ι x).exists.choose_spec

lemma finitePart_map (x : ℤ_[p]ˣ) :
    ι (finitePart ι x) = inCp x / exp (log (inCp x)) :=
  chosen ι x

lemma finitePart_eq_iff (x : ℤ_[p]ˣ) (a : qbar) :
    finitePart ι x = a ↔ IsFinitePart ι x a :=
  ⟨fun h => h ▸ finitePart_spec ι x,
   (existsUnique_finitePart ι x).unique (finitePart_spec ι x)⟩

lemma finitePart_eq_one (x : ℤ_[p]ˣ) :
    finitePart ι x = 1 ↔ ‖inCp x - 1‖ ≤ principalRadius p := by
  simp [finitePart_eq_iff, IsFinitePart]

@[fun_prop] lemma continuous_inCp : Continuous (inCp (p := p)) := by
  simp only [show ⇑(inCp (p := p)) = _ from funext inCp_def]
  exact (continuous_algebraMap ..).comp ((show Continuous (fun x : ℤ_[p] => (x:ℚ_[p])) from continuous_subtype_val).comp Units.continuous_val)

lemma isOpen_ker_finitePart : IsOpen ((finitePart ι).ker : Set ℤ_[p]ˣ) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have h : ‖inCp (1 : ℤ_[p]ˣ) - 1‖ < principalRadius p := by
    simpa using principalRadius_pos p
  filter_upwards [(((continuous_inCp (p := p)).sub continuous_const).norm.tendsto 1).eventually
    (gt_mem_nhds h)] with x hx
  exact (finitePart_eq_one ι x).mpr (le_of_lt hx)

@[simp] lemma finitePart_neg_one : finitePart ι (-1) = -1 := by
  have he : Even (torsionExponent p) := by
    unfold torsionExponent
    rcases hp.out.eq_two_or_odd' with h | ⟨k,hk⟩
    · simp [h]
    · split
      · simp
      · exact ⟨k,by omega⟩
  rw [finitePart_eq_iff]
  exact ⟨he.neg_one_pow, by simpa [inCp_def] using (principalRadius_pos p).le⟩

end PadicInt
