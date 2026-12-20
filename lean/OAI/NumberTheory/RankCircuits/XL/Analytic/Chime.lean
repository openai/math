module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Sparks

/-!
# Identify Divs with the p-power roots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

lemma pp_nz (p : Primes) (k : ℕ) : p.val ^ k ≠ 0 :=
  pow_ne_zero _ p.property.ne_zero

variable {p : Primes} {x y : Divs p} {c d : ℂ}

private def bell (p : Primes) (k : ℕ) := arch (zeta (p.val^k))

private lemma bell_primitive (p : Primes) (k : ℕ) :
    IsPrimitiveRoot (bell p k) (p.val^k) :=
  (primitive_zeta (pp_nz p k)).map_of_injective arch.injective

private def Tone (x : Divs p) (c : ℂ) : Prop :=
  ∃ k a : ℕ, a • Divs.coin p k = x ∧ bell p k ^ a = c


private lemma tone (x : Divs p) : Tone x (chime x) := by
  change Tone x (Classical.epsilon (Tone x))
  apply Classical.epsilon_spec
  obtain ⟨k,hk⟩ := Divs.torsion p x
  obtain ⟨a,ha⟩ := Divs.exists_coins p k x hk
  rw [Divs.coins_eq] at ha
  exact ⟨_,k,_,ha,rfl⟩

private lemma Tone.deep (h : Tone x c) :
    ∀ᶠ k in Filter.atTop, ∃ a : ℕ, a • Divs.coin p k = x ∧ bell p k ^ a = c := by
  obtain ⟨k,a,rfl,rfl⟩ := h
  filter_upwards [Filter.eventually_ge_atTop k] with l hl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨a*p.val^m, by rw [mul_smul, Divs.coin_add], ?_⟩
  rw [mul_comm,pow_mul,bell,← map_pow,pow_add,mul_comm _ (p.val^m),
    zeta_pow (pp_nz p m)]
  rfl

private lemma Tone.inj (h : Tone x c) (h' : Tone y d) : c = d ↔ x = y := by
  obtain ⟨k,⟨a,rfl,rfl⟩,b,rfl,rfl⟩ := (h.deep.and h'.deep).exists
  let u := Units.mk0 (bell p k) ((bell_primitive p k).ne_zero (pp_nz p k))
  have hu : IsPrimitiveRoot ((Units.coeHom ℂ) u) (p.val^k) := bell_primitive p k
  have ho : orderOf u = p.val^k :=
    ((IsPrimitiveRoot.map_iff_of_injective Units.val_injective).mp hu).eq_orderOf.symm
  change (u:ℂ)^a = (u:ℂ)^b ↔ _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_injective.eq_iff,
    pow_eq_pow_iff_modEq,ho,nsmul_eq_nsmul_iff_modEq,Divs.addOrderOf_coin]

lemma chime_injective : Function.Injective (chime (p := p)) :=
  fun {_ _} => ((tone _).inj (tone _)).mp

private lemma chime_eq (h : Tone x c) : chime x = c :=
  ((tone x).inj h).mpr rfl

lemma chime_zero : chime (0 : Divs p) = 1 :=
  chime_eq ⟨0,0,zero_smul _ _,pow_zero _⟩

lemma chime_add (x y : Divs p) : chime (x+y) = chime x * chime y := by
  obtain ⟨k,⟨a,ha,ha'⟩,b,hb,hb'⟩ := ((tone x).deep.and (tone y).deep).exists
  exact chime_eq ⟨k,a+b, by rw [add_smul,ha,hb],by rw [pow_add,ha',hb']⟩

lemma chime_nsmul (n : ℕ) (x : Divs p) : chime (n • x) = chime x ^ n := by
  induction n with
  | zero => rw [zero_smul,chime_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,chime_add,ih,pow_succ]

lemma chime_root {k} (hc : c ^ (p.val^k) = 1) :
    ∃ x : Divs p, chime x = c := by
  obtain ⟨a,_,ha⟩ := (bell_primitive p k).eq_pow_of_pow_eq_one hc
  exact ⟨_, chime_eq ⟨k,a,rfl,ha⟩⟩

lemma norm_chime (x : Divs p) : ‖chime x‖ = 1 := by
  obtain ⟨k,hk⟩ := Divs.torsion p x
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one (pp_nz p k),
    one_pow,← norm_pow,← chime_nsmul,hk,chime_zero,norm_one]

end OAI.NumberTheory.RankCircuits.XL.Analytic
