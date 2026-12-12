module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Jets
public import OAI.NumberTheory.Transcendence.Exponential.ME.Fees

/-! # Frame jet denominators

Use the block divisibility in the recurrence to clear the framed
coefficients by the proposed universal denominator.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

private lemma global (z : ℂ)
    (h : ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ m ∧ IsIntegral ℤ (m*z)) :
    IsIntegral ℤ z := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ (m*z) := by
    obtain ⟨m,hm,hi⟩ := h 2 Nat.prime_two
    exact ⟨m, Nat.pos_of_ne_zero (fun e => hm (e ▸ dvd_zero _)), hi⟩
  let m := Nat.find hex
  obtain ⟨hm,hi⟩ : 0 < m ∧ IsIntegral ℤ (m*z) := Nat.find_spec hex
  by_cases he : m = 1
  · simpa [he] using hi
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨k,hk,hj⟩ := h p hp
  have hpos : 0 < k%m :=
    Nat.pos_of_ne_zero fun e => hk (hd.trans (Nat.dvd_of_mod_eq_zero e))
  refine False.elim ((Nat.mod_lt k hm).not_ge (Nat.find_min' hex ⟨hpos, ?_⟩))
  have e : (↑(k%m) : ℂ) = k - m * ↑(k/m) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div k m
  rw [e, sub_mul, mul_comm (m:ℂ), mul_assoc]
  exact hj.sub ((isIntegral_natCast _).mul hi)

private lemma clear (m n : ℕ) (z : ℂ)
    (h : ∀ p : ℕ, p.Prime → ∃ y : ℂ, IsIntegral ℤ y ∧
      m * 6^n * n.factorial * z = (p:ℂ)^gain p n * y) :
    IsIntegral ℤ (den m 1 n * z) := by
  refine global _ fun p hp => ?_
  let : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p n.factorial
  obtain ⟨k, hk⟩ : p^v ∣ n.factorial := pow_padicValNat_dvd
  refine ⟨k, fun hd => pow_succ_padicValNat_not_dvd (p := p)
    (Nat.factorial_ne_zero n) ?_, ?_⟩
  · change p^(v+1) ∣ _
    rw [hk, pow_succ]; exact mul_dvd_mul_left _ hd
  obtain ⟨y,hi,hy⟩ := h p hp
  have cover : p^v ∣ bill 1 n * p^gain p n := by
    refine dvd_trans (pow_dvd_pow p (covers hp n)) ?_
    rw [pow_add]
    exact mul_dvd_mul_right (fee_dvd hp 1 n) _
  obtain ⟨t,ht⟩ := cover
  have hc : (bill 1 n : ℂ) * (p:ℂ)^gain p n = (p:ℂ)^v * t := by exact_mod_cast ht
  have hz : (k:ℂ) * (den m 1 n * z) = t * y := by
    have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ (pow_ne_zero v hp')
    rw [← mul_assoc _ (t:ℂ), ← hc, mul_assoc _ ((p:ℂ)^gain p n), ← hy]
    rw [den, hk]
    push_cast
    ring
  rw [hz]
  exact (isIntegral_natCast _).mul hi

private lemma unnormalized (F : FrameState) (m n : ℕ) :
    (m * 6^n * (n.factorial:ℂ)) • F.pair n =
      evolve F.a F.b 0 (m * F.x, m * F.y) n := by
  induction n with
  | zero => simp [FrameState.pair, evolve]
  | succ n ih =>
    have hn : 6*((n:ℂ)+1) ≠ 0 := by
      exact_mod_cast (by positivity : 6*(n+1) ≠ 0)
    have recu : (6*((n:ℂ)+1)) • F.pair (n+1) =
        mat F.a F.b n (F.pair n) := by
      rw [FrameState.pair]
      ext <;> simp [FrameState.step, mat, mul_div_cancel₀ _ hn]
    rw [evolve, zero_add, ← ih, mat_smul, ← recu, ← mul_smul]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

lemma pair_clear {F : FrameState} {m : ℕ} (h : F.Clears m) (n : ℕ) :
    IsIntegral ℤ (den m 1 n * (F.pair n).1) ∧
    IsIntegral ℤ (den m 1 n * (F.pair n).2) := by
  let R := integralClosure ℤ ℂ
  let a : R := ⟨F.a,h.a⟩
  let b : R := ⟨F.b,h.b⟩
  let w : R × R := (⟨m * F.x,h.x⟩, ⟨m * F.y,h.y⟩)
  let f : R →+* ℂ := R.val.toRingHom
  have step (p : ℕ) (hp : p.Prime) : ∃ v : R × R,
      (m * 6^n * (n.factorial:ℂ)) • F.pair n =
        (p:ℂ)^gain p n • Prod.map f f v := by
    obtain ⟨v,hv⟩ := gain_evolve a b hp w n
    refine ⟨v, ?_⟩
    rw [unnormalized]
    change evolve (f a) (f b) 0 (Prod.map f f w) n = _
    rw [← map_zero f, ← evolve_map, hv]
    ext <;> simp
  constructor
  · refine clear _ _ _ fun p hp => ?_
    obtain ⟨v,e⟩ := step p hp
    exact ⟨v.1, v.1.property, congrArg Prod.fst e⟩
  · refine clear _ _ _ fun p hp => ?_
    obtain ⟨v,e⟩ := step p hp
    exact ⟨v.2, v.2.property, congrArg Prod.snd e⟩

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
