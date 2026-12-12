module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Pairing
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# An exclusion lemma for new forms

If f at level Γ₁(N) is new at p dividing N and has nonzero first
coefficient, it cannot agree with a form of level Γ₁(N/p) even on
coefficients in the class 1 modulo B and prime to p (where B is a positive
integer prime to p).

We use Fourier projection and Petersson orthogonality;
the key technical lemma concerns forms at Γ₁(N) supported on exponents
that are multiples of p.

Applications: strong multiplicity one, and identification of newforms.
We also give a result on twists at level one.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane Matrix
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

variable {N K p d : ℕ} {k : ℤ} {f g : ℍ → ℂ}

/-! ### Stabilizers -/

def stabilizer (k : ℤ) (f : ℍ → ℂ) : Subgroup G where
  carrier := {a | f ∣[k] a = f}
  one_mem' := SlashAction.slash_one k f
  mul_mem' {a b} ha hb := by
    change f ∣[k] (a*b) = f
    rw [SlashAction.slash_mul, show f ∣[k] a = f from ha]
    exact hb
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred] at *
    exact calc
      _ = (f ∣[k] a) ∣[k] a⁻¹ := by rw [ha]
      _ = f := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

theorem InvAt.stab (hf : InvAt k (Gamma1 N) f) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    qsl γ ∈ stabilizer k f := hf.qsl_slash γ hγ

def lower (s : ℤ) : SL(2, ℤ) := ⟨!![1, 0; s, 1], by simp⟩

theorem lower_val (s : ℤ) : (lower s).val = !![1, 0; s, 1] := rfl

theorem lower_mem {s : ℤ} (h : (N : ℤ) ∣ s) : lower s ∈ Gamma1 N := by
  simpa [Gamma1_mem, lower_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h

theorem qsl_lower (s : ℤ) :
    (qsl (lower s)).val = !![(1 : ℚ), 0; s, 1] := by
  rw [val_qsl, lower_val]
  simp

theorem U_zpow (x : ℚ) (b : ℤ) : Umat (b*x) = Umat x ^ b := by
  induction b using Int.induction_on with
  | zero => simp [U_zero]
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, U_add, ih, _root_.zpow_add, zpow_one]
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg, U_add, U_neg, ih,
      _root_.zpow_sub, zpow_one]

/-! ### Support lemma: unramified case -/

/-- The stabilizer with translation by 1/t automatically has translation by 1/t²
if t is prime to the level. -/
theorem InvAt.finer (hf : InvAt k (Gamma1 N) f) (ht : 0 < d) (hc : d.Coprime N)
    (h : Umat (1/d) ∈ stabilizer k f) : Umat (1/(d*d)) ∈ stabilizer k f := by
  obtain ⟨a, b, hb, e⟩ : ∃ a b : ℤ, (N : ℤ) ∣ b ∧ 1 + b = d*a := by
    refine ⟨d.gcdA N, -(N : ℤ) * d.gcdB N, dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _, ?_⟩
    have e := Nat.gcd_eq_gcd_ab d N
    rw [hc, Int.natCast_one] at e
    linear_combination e
  let D := Umat (1/d) * qsl (lower (d*b))
  have hD : D ∈ stabilizer k f := mul_mem h (hf.stab (lower_mem (dvd_mul_of_dvd_right hb _)))
  have hn : (d : ℚ) ≠ 0 := by positivity
  have eq : 1 + (b : ℚ) = d*a := by exact_mod_cast e
  have v : D.val = !![(d : ℚ)*a, 1/d; d*b, 1] := by
    dsimp only [D]
    rw [Units.val_mul, val_U, qsl_lower, mul_fin_two]
    push_cast
    rw [← eq, ← mul_assoc (1/(d : ℚ)) d, div_mul_cancel₀ _ hn]
    simp
  obtain ⟨γ, eγ, vγ⟩ := factor_qsl (A := D * Umat (1/(d*d))) (B := D)
    (1-a*b) (a*a) (-b*b) (1+a*b)
    (by rw [map_mul, Units.val_mul, det_U, mul_one])
    (by
      rw [Units.val_mul, v, val_U, mul_fin_two, mul_fin_two]
      push_cast
      apply congr_two
      · ring
      · field_simp
        linear_combination (a : ℚ) * eq
      · ring
      · field_simp
        linear_combination (b : ℚ) * eq)
  have hγ : γ ∈ Gamma1 N := by
    simp [Gamma1_mem, vγ, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hb]
  rw [← inv_mul_cancel_left D (Umat _), eγ]
  exact mul_mem (inv_mem hD) (mul_mem (hf.stab hγ) hD)

theorem zero_of_finer {m : ℕ} (f : Weight.Forms m N) (hp : 1 < p) (hc : p.Coprime N)
    (h : Umat (1/p) ∈ stabilizer (Weight.wt m) f) : f = 0 := by
  have finer (n : ℕ) : ∃ d : ℕ, n + 1 < d ∧ d.Coprime N ∧
      Umat (1/d) ∈ stabilizer (Weight.wt m) f := by
    induction n with
    | zero => exact ⟨p, hp, hc, h⟩
    | succ n ih =>
      obtain ⟨d, hd, hdc, hin⟩ := ih
      have hd1 : 1 < d := by omega
      have hd0 : 0 < d := by omega
      refine ⟨d*d, Nat.lt_of_le_of_lt hd (lt_mul_of_one_lt_right hd0 hd1), hdc.mul_left hdc, ?_⟩
      rw [Nat.cast_mul]
      exact (invAt f).finer hd0 hdc hin
  refine Weight.coeff_ext (fun n hn => ?_)
  obtain ⟨d, hd, -, hin⟩ := finer n
  have he := ((hasQ f).invariant_iff (Weight.wt m) (show 0 < d by omega)).mp hin n
    (fun h => by have := Nat.le_of_dvd hn h; omega)
  exact he.trans (map_zero (Weight.coeffLinear m N n)).symm

/-! ### Support lemma: level lowering -/

open ModularGroup in
theorem generated_lower (H : Subgroup SL(2, ℤ)) (hp : p.Prime) (hT : ∀ b : ℤ, T ^ b ∈ H)
    (h : ∀ γ ∈ Gamma1 K, (γ 0 1 : ZMod p) = 0 → (γ 1 1 : ZMod (K*p)) = 1 → γ ∈ H) :
    Gamma1 K ≤ H := by
  have : Fact p.Prime := ⟨hp⟩
  have h₁ (γ) (hγ : γ ∈ Gamma1 K) (hd : (γ 1 1 : ZMod (K*p)) = 1) : γ ∈ H := by
    have hd' : (γ 1 1 : ZMod p) = 1 := by
      simpa using congrArg (ZMod.castHom (dvd_mul_left p K) (ZMod p)) hd
    apply (H.mul_mem_cancel_left (hT (-γ 0 1))).mp
    exact h _ (mul_mem (T_zpow_mem ..) hγ)
      (by simp [mul_apply, Fin.sum_univ_two, coe_T_zpow, hd'])
      (by simp [mul_apply, Fin.sum_univ_two, coe_T_zpow, hd])
  have h₂ (γ) (hγ : γ ∈ Gamma1 K) (c : ℤ) (hc : γ 1 0 = K*c)
      (hne : (c : ZMod p) ≠ 0) : γ ∈ H := by
    have hd := ((Gamma1_mem ..).mp hγ).2.1
    rw [← Int.cast_one (R := ZMod K), ZMod.intCast_eq_intCast_iff_dvd_sub] at hd
    obtain ⟨d, hd⟩ := hd
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective ((d : ZMod p) / (c : ZMod p))
    have ht' : ((c * t : ℤ) : ZMod p) = d := by
      rw [Int.cast_mul, ht]
      exact mul_div_cancel₀ _ hne
    apply (H.mul_mem_cancel_right (hT t)).mp
    apply h₁ _ (mul_mem hγ (T_zpow_mem ..))
    rw [← Int.cast_one (R := ZMod (K*p)), ZMod.intCast_eq_intCast_iff_dvd_sub]
    have ec : (γ * T^t) 1 1 = K*c*t + γ 1 1 := by
      simp [mul_apply, Fin.sum_univ_two, coe_T_zpow, hc]
    rw [ec, add_comm, ← sub_sub, hd, mul_assoc, ← mul_sub, Nat.cast_mul]
    exact mul_dvd_mul_left _ ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp ht')
  intro γ hγ
  obtain ⟨c, hc⟩ := gamma0_dvd (Gamma1_in_Gamma0 _ hγ)
  by_cases he : (c : ZMod p) = 0
  · have hl := lower_mem (dvd_refl (K : ℤ))
    apply (H.mul_mem_cancel_left (h₁ _ hl (by simp [lower_val]))).mp
    refine h₂ _ (mul_mem hl hγ) (γ 0 0 + c)
      (by simp [lower_val, mul_apply, Fin.sum_univ_two, hc, mul_add]) ?_
    have ad := gamma0_ad (N := p) (γ := γ) (Gamma0_mem.mpr (by rw [hc, Int.cast_mul, he, mul_zero]))
    rw [Int.cast_add, he, add_zero]
    exact left_ne_zero_of_mul (ad ▸ one_ne_zero)
  · exact h₂ _ hγ c hc he

theorem stab_slash_inv {A B C : G} (e : A * C = B * A) (hC : C ∈ stabilizer k f) :
    B ∈ stabilizer k (f ∣[k] A⁻¹) := by
  change (f ∣[k] A⁻¹) ∣[k] B = _
  have e' : A⁻¹ * B = C * A⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e, inv_mul_cancel_left]
  rw [← SlashAction.slash_mul, e', SlashAction.slash_mul, show f ∣[k] C = f from hC]

theorem InvAt.lower (hp : p.Prime) (h : p ∣ N)
    (hf : InvAt k (Gamma1 N) f) (hs : Umat (1/p) ∈ stabilizer k f) :
    InvAt k (Gamma1 (N/p)) (f ∣[k] (Vmat p)⁻¹) := by
  let H := (stabilizer k (f ∣[k] (Vmat p)⁻¹)).comap qsl
  suffices inc : Gamma1 (N/p) ≤ H by
    intro γ hγ
    rw [← slash_qsl]
    exact inc hγ
  apply generated_lower H hp
  · intro b
    change qsl _ ∈ stabilizer _ _
    rw [qsl_T_zpow]
    refine stab_slash_inv (C := Umat (b/p)) ?_ ?_
    · apply Units.ext
      rw [Units.val_mul, Units.val_mul, val_U, val_U, val_V hp.pos,
        mul_fin_two, mul_fin_two, mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
      simp
    · rw [← mul_one_div (b : ℚ), U_zpow]
      exact zpow_mem hs b
  · intro γ hγ hb hd
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hb
    rw [Nat.div_mul_cancel h] at hd
    have hc := mul_dvd_mul_left (p : ℤ) (gamma0_dvd (Gamma1_in_Gamma0 _ hγ))
    rw [← Nat.cast_mul, Nat.mul_div_cancel' h] at hc
    obtain ⟨δ, hδ, e⟩ := transport_V hp.pos γ hb hc hd
    exact stab_slash_inv e (hf.stab hδ)

/-! ### Level of residue projections -/

theorem InvAt.translate (hf : InvAt k (Gamma1 N) f) (hd : 0 < d) (b : ℤ) :
    InvAt k (Gamma1 (N*d^2)) (f ∣[k] Umat (b/d)) := by
  refine hf.slash (fun γ hγ => ?_)
  obtain ⟨ha, he, hc⟩ := (Gamma1_mem ..).mp hγ
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (ha.trans he.symm)
  push_cast at ht hs
  have he' : γ 1 1 = γ 0 0 + N * (d : ℤ)^2 * s := by linear_combination hs
  have hd' : (d : ℚ) ≠ 0 := by positivity
  obtain ⟨δ, e, v⟩ := factor_qsl
    (γ 0 0 + b*N*d*t)
    (γ 0 1 + b*N*d*s - b^2*N*t)
    (γ 1 0)
    (γ 1 1 - b*N*d*t)
    (det_mul_qsl (Umat (b/d)) γ)
    (by
      rw [Units.val_mul, val_qsl, val_U, mul_fin_two, mul_fin_two, he', ht]
      push_cast
      apply congr_two <;> field_simp <;> ring)
  refine ⟨δ, ?_, e⟩
  have hγ' := gamma1_le (dvd_mul_right N _) hγ
  simpa [Gamma1_mem, v] using hγ'

theorem InvAt.select (hf : InvAt k (Gamma1 N) f) [NeZero d] (r : ZMod d) :
    InvAt k (Gamma1 (N*d^2)) (selectQ k r f) := by
  refine (sum fun b _ => smul ?_ _).smul _
  simpa only [Int.cast_natCast] using hf.translate (NeZero.pos d) (b.val : ℤ)

namespace Weight

variable {m : ℕ}

/-- Residue class projection, bundled. -/
def pick [NeZero N] [NeZero d] (r : ZMod d) (f : Forms m N) :
    Forms m (N*d^2) :=
  ((of_gamma1 f).select r).bundle ((invAt f).select r)

theorem coeff_pick [NeZero N] [NeZero d] (r : ZMod d) (f : Forms m N) (n : ℕ) :
    coeff (pick r f) n = if (n : ZMod d) = r then coeff f n else 0 :=
  (hasQ (pick r f)).unique ((hasQ f).select _ _) one_pos n

/-! ### Lowering a supported form -/

theorem lower_of_supported [NeZero N] (hp : p.Prime) (hd : p ∣ N)
    (f : Forms m N) (hf : ∀ n, ¬ p ∣ n → coeff f n = 0) :
    ∃ g : Forms m (N/p), ⇑f = degenerate m p g := by
  have hs := ((hasQ f).invariant_iff (wt m) hp.pos).mpr hf
  refine ⟨((of_gamma1 f).slash _).bundle ((invAt f).lower hp hd hs), ?_⟩
  rw [degenerate, Global.coe_bundle, ← SlashAction.slash_mul, inv_mul_cancel,
    SlashAction.slash_one]

theorem coeff_sub (f g : Forms m N) (n : ℕ) :
    coeff (f - g : Forms m N) n = coeff f n - coeff g n :=
  map_sub (coeffLinear _ _ n) f g

theorem coeff_smul (z : ℂ) (f : Forms m N) (n : ℕ) :
    coeff (z • f : Forms m N) n = z * coeff f n :=
  map_smul (coeffLinear _ _ n) z f

theorem extract [NeZero N] (hp : p.Prime)
    (f : Forms m N) (hf : ∀ n, ¬ p ∣ n → coeff f n = 0) (hne : coeff f p ≠ 0) :
    p ∣ N ∧ ∃ g : Forms m (N/p), ∀ n, coeff g n = coeff f (p*n) := by
  have hd : p ∣ N := by
    by_contra h
    have e := zero_of_finer f hp.one_lt (hp.coprime_iff_not_dvd.mpr h)
      (((hasQ f).invariant_iff _ hp.pos).mpr hf)
    exact hne (by rw [e]; exact map_zero (coeffLinear m N p))
  obtain ⟨g, e⟩ := lower_of_supported hp hd f hf
  have hs := (hasQ g).slash_Vmat (wt m) hp.pos
  rw [degenerate] at e
  rw [← e] at hs
  refine ⟨hd, (p : ℂ)^(wt m - 1) • g, fun n => ?_⟩
  have ec := (hasQ f).unique hs one_pos (p*n)
  rw [ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hp.pos] at ec
  rw [ec, coeff_smul]

theorem pairing_of_match [NeZero N] (hp : p.Prime) (hd : p ∣ N)
    (f : Forms m N) (hf : NewAt m N p f)
    (u : Forms m N) (g : Forms m (N/p))
    (h : ∀ n, ¬ p ∣ n → coeff u n = coeff g n) :
    pairing (wt m) f u = 0 := by
  obtain ⟨h₁, h₂⟩ := (newAt_iff (of_gamma1 f) (NeZero.pos N) hd).mp hf
  obtain ⟨x, hx⟩ := lower_of_supported hp hd (u - raise (Nat.div_dvd_of_dvd hd) g)
    (fun n hn => by rw [coeff_sub, coe_raise, h n hn, sub_self])
  have e : (u : ℍ → ℂ) - g = degenerate m p x := hx
  rw [sub_eq_iff_eq_add.mp e, map_add, h₁ g, h₂ x, add_zero]

theorem coe_pick [NeZero N] [NeZero d] (r : ZMod d) (f : Forms m N) :
    ⇑(pick r f) = selectQ (wt m) r f := rfl

/-- A form new at p with nonzero first coefficient cannot agree in
coefficients with a lower form, even on n ≡ 1 (mod d), p ∤ n. -/
theorem exclusion [NeZero N] [NeZero d]
    (hp : p.Prime) (hn : p ∣ N) (hd : p.Coprime d)
    (f : Forms m N) (hf : NewAt m N p f) (hne : coeff f 1 ≠ 0)
    (g : Forms m (N/p))
    (h : ∀ n : ℕ, (n : ZMod d) = 1 → ¬ p ∣ n → coeff f n = coeff g n) :
    False := by
  have hN := NeZero.pos N
  have : NeZero (N/p) := ⟨(Nat.div_pos (Nat.le_of_dvd hN hn) hp.pos).ne'⟩
  have he : N/p*d^2 ∣ N*d^2/p := by
    rw [mul_comm N, Nat.mul_div_assoc _ hn, mul_comm (N/p)]
  let r : ZMod d := 1
  have e :=
    pairing_of_match hp (dvd_mul_of_dvd_left hn (d^2))
      (raise (dvd_mul_right ..) f)
      (by rw [coe_raise]; exact hf.raise (invAt f) hN hn (NeZero.pos _) (hd.pow_right 2))
      (pick r f) (raise he (pick r g)) (fun n hn => by
        rw [coeff_pick, coe_raise, coeff_pick]
        split
        · exact h n ‹_› hn
        · rfl)
  rw [coe_raise, coe_pick, pairing_select (of_gamma1 f) (hasQ f)] at e
  have e₀ := pairing_definite ((of_gamma1 f).select r) e
  exact (hasQ f).select_ne_zero (wt m) r Nat.cast_one hne e₀

/-- Version directly excluding a form at any level dividing N*d/p, if
p divides N but not d. -/
theorem exclusion_high {M e : ℕ} [NeZero N] [NeZero d]
    (hp : p.Prime) (hn : p ∣ N) (hd : p.Coprime d)
    (f : Forms m N) (hf : IsNew m N f) (hne : coeff f 1 ≠ 0)
    (he : 0 < e) (hc : p.Coprime e) (hm : M ∣ N*e/p)
    (g : Forms m M)
    (h : ∀ n : ℕ, (n : ZMod d) = 1 → ¬ p ∣ n → coeff f n = coeff g n) :
    False := by
  have : NeZero e := ⟨he.ne'⟩
  have ha : NewAt m N p f := hf p hp hn
  refine exclusion hp (dvd_mul_of_dvd_left hn e) hd (raise (dvd_mul_right ..) f)
    ?_ ?_ (raise hm g) ?_
  · rw [coe_raise]
    exact ha.raise (invAt f) (NeZero.pos N) hn he hc
  · rwa [coe_raise]
  · rwa [coe_raise, coe_raise]

theorem good_away {P : ℕ → Prop} (h : ∀ᶠ n in good, P n) (hp : p.Prime) :
    ∃ d : ℕ, NeZero d ∧ p.Coprime d ∧ ∀ n : ℕ, IsUnit (n : ZMod d) → ¬ p ∣ n → P n := by
  obtain ⟨b, hb, h⟩ := good_iff.mp h
  obtain ⟨e, d, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
  refine ⟨d, ⟨(Nat.pos_of_mul_pos_left hb).ne'⟩, hp.coprime_iff_not_dvd.mpr hd,
    fun n hn hp' => ?_⟩
  have hn' : n ≠ 0 := by rintro rfl; exact hp' (dvd_zero _)
  exact h n (Nat.pos_of_ne_zero hn')
    (((hp.coprime_iff_not_dvd.mpr hp').pow_left e).mul_left
     ((ZMod.isUnit_iff_coprime ..).mp hn).symm)

variable {M : ℕ}

private theorem find_prime [NeZero N] [NeZero M] (h : ¬ N ∣ M) :
    ∃ p e : ℕ, p.Prime ∧ p ∣ N ∧ 0 < e ∧ p.Coprime e ∧ M ∣ N*e/p := by
  let s := N.gcd M
  let t := N/s
  let e := M/s
  have hn : s * t = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hm : s * e = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have ht : t ≠ 1 := fun h1 => h <| by rw [← hn, h1, mul_one]; exact Nat.gcd_dvd_right ..
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ht
  have hc : t.Coprime e := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left M (NeZero.pos N))
  refine ⟨p, e, hp, hd.trans ⟨_, (mul_comm ..).trans hn |>.symm⟩,
    Nat.pos_of_mul_pos_left (hm.symm ▸ NeZero.pos M), hc.of_dvd_left hd, ?_⟩
  have he : N * e = M * t := by rw [← hn, mul_right_comm, hm]
  rw [he, Nat.mul_div_assoc M hd]
  exact dvd_mul_right ..

theorem level_dvd [NeZero N] [NeZero M] (f : Forms m N) (hf : IsNew m N f)
    (hne : coeff f 1 ≠ 0) (g : Forms m M) (h : ∀ᶠ n in good, coeff f n = coeff g n) :
    N ∣ M := by
  by_contra hn
  obtain ⟨p, e, hp, hd, he, hc, hm⟩ := find_prime hn
  obtain ⟨d, hdz, hdc, hi⟩ := good_away h hp
  exact exclusion_high hp hd hdc f hf hne he hc hm g (fun n hn => hi n (by rw [hn]; exact isUnit_one))

theorem same_level (f g : Newform m) (h : ∀ᶠ n in good, f.a n = g.a n) :
    f.level = g.level :=
  Nat.dvd_antisymm (level_dvd f.form f.isNew (by rw [f.normalized]; exact one_ne_zero) g.form h)
    (level_dvd g.form g.isNew (by rw [g.normalized]; exact one_ne_zero) f.form
      (h.mono fun _ => Eq.symm))

theorem coeff_injective (m : ℕ) : Function.Injective (@Newform.a m) := by
  intro f g h
  exact Newform.ext (same_level f g (Filter.Eventually.of_forall (congrFun h)))
    (fun n _ => congrFun h n)

/-! ### Detection -/

open Filter

private theorem detection_prime [NeZero N] (f : Forms m N) (hf : IsNew m N f)
    (hne : coeff f 1 ≠ 0) (g : Forms m N) (h : Like (coeff f) (coeff g))
    (hg : coeff g 1 = 0) (hp : p.Prime) : coeff g p = 0 := by
  by_contra hgp
  obtain ⟨d, hdz, hd, hi⟩ := good_away (h.event.and (h p hp.pos)) hp
  have hpu := (ZMod.isUnit_iff_coprime ..).mpr hd
  have hs (n) (hn : ¬ p ∣ n) : coeff (pick (p : ZMod d) g) n = 0 := by
    rw [coeff_pick]
    split
    · rename_i e
      rw [(hi n (by rwa [e]) hn).1, hg, zero_mul]
    · rfl
  obtain ⟨hpN, x, hx⟩ := extract hp _ hs (by rwa [coeff_pick, ite_eq_left rfl])
  have hd2 := hd.pow_right 2
  have hpN' : p ∣ N := (hp.dvd_mul.mp hpN).resolve_right (hp.coprime_iff_not_dvd.mp hd2)
  refine exclusion_high hp hpN' hd f hf hne (NeZero.pos _) hd2 (dvd_refl _)
    ((coeff g p)⁻¹ • x) (fun n hn hnp => ?_)
  rw [coeff_smul, hx, coeff_pick, ite_eq_left (by rw [Nat.cast_mul, hn, mul_one]),
    (hi n (by rw [hn]; exact isUnit_one) hnp).2, inv_mul_cancel_left₀ hgp]

theorem heckeCoeff_symm (b a : ℕ → ℂ) (t n : ℕ) :
    heckeCoeff b a t n = heckeCoeff b a n t := by
  rw [heckeCoeff, heckeCoeff, Nat.gcd_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [mul_comm (t/d)]

variable {ε : DirichletCharacter ℂ N}

/-- In a space with eigenvalues matched at good primes (encoded here
by the multiplicativity condition Like), if the reference form is
new with nonzero first coefficient then the first-coefficient functional
is injective. -/
theorem detection [NeZero N] (f : Forms m N) (hf : IsNew m N f)
    (hne : coeff f 1 ≠ 0) (g : Forms m N) (hg : HasCharacter m g ε)
    (h : Like (coeff f) (coeff g)) (h₁ : coeff g 1 = 0) : g = 0 := by
  refine coeff_ext (fun n hn => ?_)
  apply Eq.trans _ (map_zero (coeffLinear m N n)).symm
  clear hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl|hn := Nat.eq_zero_or_pos n
    · exact coeff_zero g
    by_cases e : n = 1
    · rwa [e]
    obtain ⟨p, hp, t, rfl⟩ := Nat.exists_prime_and_dvd e
    have ht := Nat.pos_of_mul_pos_left hn
    have hlt : t < p*t := lt_mul_of_one_lt_left ht hp.one_lt
    have he := detection_prime f hf hne (hg.transform t)
      (h.transform hg ht) ((hg.coeff_transform_one ht).trans (ih t hlt)) hp
    rw [hg.coeff_transform ht, heckeCoeff_symm,
      heckeCoeff_prime _ _ (neb_one ..) hp, ih (t/p) ((Nat.div_le_self ..).trans_lt hlt)] at he
    simpa using he

theorem like_line [NeZero N] (f : Forms m N) (hf : IsNew m N f)
    (hf' : HasCharacter m f ε) (h₁ : coeff f 1 = 1)
    (ha : Like (coeff f) (coeff f))
    (g : Forms m N) (hg : HasCharacter m g ε) (h : Like (coeff f) (coeff g)) :
    g = coeff g 1 • f := by
  refine sub_eq_zero.mp (detection f hf (by rw [h₁]; exact one_ne_zero) _
    (hg.sub (hf'.smul _)) ?_ ?_)
  · have e : coeff (g - coeff g 1 • f : Forms m N) = fun n => coeff g n - coeff g 1 * coeff f n := by
      funext n; rw [coeff_sub, coeff_smul]
    rw [e]
    exact h.sub (ha.mul _)
  · rw [coeff_sub, coeff_smul, h₁, mul_one, sub_self]

theorem Newform.eigen_line (f : Newform m) (g : Forms m f.level)
    (hg : HasCharacter m g f.eps) (h : GoodEigen f.a (neb m f.eps) (coeff g)) :
    g = coeff g 1 • f.form :=
  like_line f.form f.isNew f.diamond f.normalized
    (f.goodEigen.like f.goodEigen f.normalized) g hg (h.like f.goodEigen f.normalized)

theorem eigen_good [NeZero N] (f : Forms m N) (hf : HasCharacter m f ε)
    (h₁ : coeff f 1 = 1) (hn : IsNew m N f)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ z : ℂ, op m ε p f = z • (f : ℍ → ℂ)) :
    Hecke m ε (coeff f) := by
  have e : GoodEigen (coeff f) (neb m ε) (coeff f) :=
    h.mono fun p hp pr => recurs_of_op (hasQ f) pr _
      (op_eigen_norm (hasQ f) h₁ pr.pos (hp pr))
  have l := e.like e h₁
  rw [eigen_iff f h₁]
  intro t ht
  have ht' := like_line f hn hf h₁ l (hf.transform t) (hf.transform_char t)
    (l.transform hf ht)
  exact ⟨_, congrArg DFunLike.coe ht'⟩

theorem Identification.assemblyStep : Identification where
  degenerate_level := fun hd => Weight.degenerate_level (NeZero.pos _) hd
  domain := Weight.domain
  integrable F f g := petersson_integrable (of_gamma1 f) (of_gamma1 g) F
  new_iff := petersson_new
  op_level _ _ _ _ _ h {t} _ := ⟨h.transform t, rfl, h.transform_char t⟩
  eigen_iff f _ := Weight.eigen_iff f
  eigen_good := Weight.eigen_good

/-! ### Strong multiplicity one -/

theorem char_ext_prime [NeZero N] {ε' : DirichletCharacter ℂ N}
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ε p = ε' p) : ε = ε' := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  ext u
  obtain ⟨p, hp, pr, e⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit n
  rw [← e]
  exact hn p hp.le pr

theorem Newform.eigen_line_of_level (f : Newform m) (g : Forms m N)
    (hl : N = f.level) (hg : HasCharacter m g ε)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → ε p = f.eps p)
    (h : GoodEigen f.a (neb m f.eps) (coeff g)) :
    ⇑g = coeff g 1 • (f : ℍ → ℂ) := by
  subst N
  rw [char_ext_prime he] at hg
  exact congrArg DFunLike.coe (f.eigen_line g hg h)

theorem strong (f g : Newform m)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → f.a p = g.a p ∧ f.eps p = g.eps p) : f = g := by
  have ef : GoodEigen g.a (neb m g.eps) f.a := by
    apply f.goodEigen.congr
    filter_upwards [h] with p hp pr
    exact ⟨(hp pr).1, by rw [neb, neb, (hp pr).2]⟩
  have hl := same_level f g (ef.agrees g.goodEigen (f.a_one.trans g.a_one.symm))
  have e := g.eigen_line_of_level f.form hl f.diamond (h.mono fun _ hp pr => (hp pr).2) ef
  rw [f.normalized, one_smul] at e
  exact coeff_injective _ (congrArg coeff e)

/-! ### Level one twists -/

namespace LevelOne

def diagonal (d : ℕ) := Bmat d 0 (d : ℚ)⁻¹

private theorem doubleCoset {a : ℕ} (hd : 0 < d) (ha : d.Coprime a) :
    ∃ γ δ : SL(2, ℤ), Umat (a/d) * qsl γ = qsl δ * diagonal d := by
  obtain ⟨b, c, e⟩ : ∃ b c : ℤ, b*d - a*c = 1 := by
    have e := Nat.gcd_eq_gcd_ab d a
    rw [ha, Int.natCast_one] at e
    exact ⟨d.gcdA a, -d.gcdB a, by linear_combination -e⟩
  let δ : SL(2, ℤ) := ⟨!![b, a; c, d], by simpa using e⟩
  refine ⟨lower (d*c), δ, Units.ext ?_⟩
  have eq : 1 + (a : ℚ)*c = b*d := by exact_mod_cast (sub_eq_iff_eq_add.mp e).symm
  rw [Units.val_mul, Units.val_mul, qsl_lower, val_U, diagonal, val_B (by positivity),
    val_qsl, mul_fin_two, mul_fin_two]
  simp [δ, ← mul_assoc, hd.ne', eq, div_eq_mul_inv]
  exact mul_comm _ _

variable [NeZero d]

private theorem doubleCoset' (b : ZMod d) :
    ∃ γ δ : SL(2, ℤ), Umat (b.val/d) * qsl γ = qsl δ * diagonal (addOrderOf b) := by
  have hd := NeZero.pos d
  have e : addOrderOf b = d / d.gcd b.val := by
    simpa using ZMod.addOrderOf_coe b.val hd.ne'
  let t := d.gcd b.val
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hd
  have he : (b.val : ℚ)/d = ((b.val/t : ℕ) : ℚ) / ((d/t : ℕ) : ℚ) := by
    rw [Nat.cast_div (Nat.gcd_dvd_right ..) (by exact_mod_cast ht.ne'),
      Nat.cast_div (Nat.gcd_dvd_left ..) (by exact_mod_cast ht.ne'),
      div_div_div_cancel_right₀ (by exact_mod_cast ht.ne')]
  rw [he, e]
  exact doubleCoset (Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left ..)) ht)
    (Nat.coprime_div_gcd_div_gcd ht)

theorem pairing_diagonal (hf : Global k f) (hin : InvAt k (Gamma1 1) f) (b : ZMod d) :
    pairing k f (f ∣[k] Umat (b.val/d)) =
      pairing k f (f ∣[k] diagonal (addOrderOf b)) := by
  obtain ⟨γ, δ, e⟩ := doubleCoset' b
  have mem (γ : SL(2, ℤ)) : γ ∈ Gamma1 1 := (Gamma1_mem ..).mpr
    ⟨Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩
  rw [← pairing_slash_SL hf (hf.slash _) γ, hin γ (mem _), ← slash_qsl,
    ← SlashAction.slash_mul, e, SlashAction.slash_mul, hin.qsl_slash δ (mem _)]

theorem pairing_eq_one (hf : Global k f) (hin : InvAt k (Gamma1 1) f)
    {r : ZMod d} (hr : IsUnit r) :
    pairing k f (selectQ k r f) = pairing k f (selectQ k (1 : ZMod d) f) := by
  obtain ⟨u, rfl⟩ := hr
  let e := DistribMulAction.toAddEquiv (ZMod d) u
  rw [selectQ, selectQ, map_smul, map_smul, map_sum, map_sum]
  refine congrArg _ (Fintype.sum_equiv e.toEquiv _ _ (fun b => ?_))
  rw [map_smul, map_smul, pairing_diagonal hf hin, pairing_diagonal hf hin, one_mul,
    show addOrderOf (e.toEquiv b) = _ from e.addOrderOf_eq b]
  rfl

theorem first_zero (hf : Global k f) (hin : InvAt k (Gamma1 1) f)
    {c : ℕ → ℂ} (hc : HasQ 1 f c) {r : ZMod d} (hr : IsUnit r)
    (h : ∀ n : ℕ, (n : ZMod d) = r → c n = 0) :
    c 1 = 0 := by
  by_contra hn
  have e := (hc.select k r).ext (HasQ.zero 1) (fun n => by split <;> [exact h n ‹_›; rfl])
  apply hc.select_ne_zero k (1 : ZMod d) Nat.cast_one hn
  apply pairing_definite (hf.select _)
  rw [← pairing_select hf hc, ← pairing_eq_one hf hin hr, e, map_zero]

theorem twisttrivial [NeZero N] (f g : Newform m) (hf : f.level = 1) (hg : g.level = 1)
    (χ : DirichletCharacter ℂ N)
    (h : ∀ᶠ n in good, g.a n = χ n * f.a n) :
    χ = 1 := by
  obtain ⟨b, hb, h⟩ := good_iff.mp h
  let t := b*N
  have ht : 0 < t := Nat.mul_pos hb (NeZero.pos N)
  have : NeZero t := ⟨ht.ne'⟩
  have hi : InvAt (wt m) (Gamma1 1) f := hf ▸ invAt f.form
  have hj : InvAt (wt m) (Gamma1 1) g := hg ▸ invAt g.form
  apply char_ext_prime
  filter_upwards [eventually_coprime ht] with p hp pr
  have hu := (ZMod.isUnit_iff_coprime ..).mpr (hp pr)
  have he : g.a 1 - χ p * f.a 1 = 0 := by
    refine first_zero (g.global.sub (f.global.smul (χ p))) (hj.sub (hi.smul _))
      ((hasQ g.form).sub ((hasQ f.form).smul _)) hu (fun n hn => ?_)
    change g.a n - χ p * f.a n = 0
    obtain rfl|hn' := Nat.eq_zero_or_pos n
    · simp [Newform.a_zero]
    have hc := ((ZMod.isUnit_iff_coprime ..).mp ((hn.symm ▸ hu) : IsUnit (n : ZMod t))).symm
    have en : (n : ZMod N) = p := by
      simpa using congrArg (ZMod.castHom (dvd_mul_left N b) (ZMod N)) hn
    rw [h n hn' (hc.of_dvd_left (dvd_mul_right ..)), en, sub_self]
  rw [Newform.a_one, Newform.a_one, mul_one] at he
  rw [← sub_eq_zero.mp he]
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p N).mpr
    ((hp pr).of_dvd_right (dvd_mul_left ..)))]

end LevelOne

theorem Newform.eps_one (f : Newform m) (hf : f.level = 1) (u : ZMod f.level) :
    f.eps u = 1 :=
  have : Subsingleton (ZMod f.level) := by rw [hf]; infer_instance
  by rw [Subsingleton.elim u 1, map_one]

theorem LevelOneTwist.assemblyStep : LevelOneTwist := by
  intro m f g hf hg N _ χ h
  have htw : GoodEigen g.a (neb m g.eps) (fun n => χ n * f.a n) := by
    apply (f.goodEigen.twist χ).congr
    filter_upwards [h] with p hp pr
    exact ⟨(hp pr).1.symm,
      by rw [(hp pr).2, one_mul, neb, neb, f.eps_one hf, g.eps_one hg]⟩
  have he := g.goodEigen.agrees htw (by simp [Newform.a_one])
  have hc := LevelOne.twisttrivial f g hf hg χ he
  refine ⟨strong f g ?_, hc⟩
  filter_upwards [h, eventually_coprime (NeZero.pos N)] with p hp hcp pr
  rw [(hp pr).1, hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr (hcp pr)),
    one_mul, f.eps_one hf, g.eps_one hg]
  exact ⟨rfl, rfl⟩

end Weight
end OAI.NumberTheory.Transcendence.MixedTate.Modular
