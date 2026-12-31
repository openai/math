module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Hits
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Bends

/-!
# Arbitrarily large scales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Finset

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

private lemma glint_lower (p : Nat.Primes) (k) : k ≤ glint p k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [glint,sum_range_succ]
    exact Nat.add_le_add ih (one_le_pow₀ p.prop.pos)

private lemma glint_upper (p : Nat.Primes) (k) :
    (glint p k : ℝ) ≤ 2 * (p.val : ℝ)^k := by
  induction k with
  | zero => simp [glint]
  | succ k ih =>
    rw [glint,sum_range_succ,Nat.cast_add,Nat.cast_pow, ← glint,pow_succ]
    have := mul_le_mul_of_nonneg_left (by exact_mod_cast p.prop.two_le : (2:ℝ) ≤ p.val)
      (by positivity : 0 ≤ (p.val : ℝ)^k)
    linarith

include c in
private lemma rounds_sq : 2 * (S.rounds : ℝ)^2 ≤ p.val :=
  le_trans (by
    gcongr
    · norm_num
    · exact_mod_cast S.rounds_ge
    · decide) (rounds_cube S c.big).le

private lemma large_multiple (p : Nat.Primes) (s : ℝ) (w : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ m : ℕ, w ≤ m ∧ d ∣ m ∧ ∀ t : ℝ, m * interval p ≤ t → s ≤ t ∧ loud p t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max s (p.val * interval p) / interval p)
  let m := d * (n+w)
  have hm : n+w ≤ m := Nat.le_mul_of_pos_left _ hd
  refine ⟨m,by omega,dvd_mul_right ..,fun t h => ?_⟩
  rw [div_lt_iff₀ (interval_pos p)] at hn
  have lt := hn.trans_le ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show n ≤ m by omega)) (interval_pos p).le).trans h)
  rw [max_lt_iff] at lt
  exact ⟨lt.1.le,lt.2⟩

include c in
private lemma glint_ready (i : a.Key) (j) {t : ℝ} {k : ℕ} (ht : 0 ≤ t)
    (eq : keyStart i j * t = (glint p k * a.width i : ℕ) * interval p) :
    ready p t k := by
  calc
    _ ≤ (S.rounds * keyStart i j) * t := le_mul_of_one_le_left ht (keyStart_min ..)
    _ ≤ S.rounds * (2 * p.val^k * S.rounds * interval p : ℝ) := by
        rw [mul_assoc,eq,Nat.cast_mul]
        have := interval_pos p
        gcongr
        · exact glint_upper ..
        · exact a.width_le _
    _ = p.val^k * (2*S.rounds^2) * interval p := by ring
    _ ≤ p.val^(k+1) * interval p := by
        rw [pow_succ _ k]
        have := interval_pos p
        gcongr
        exact rounds_sq c

include c in
private lemma high_time (s : ℝ) (i : a.Key) (j) :
    ∃ t ≥ s, loud p t ∧ ∃ k : ℕ, Even k ∧ ready p t k ∧
      keyStart i j * t = (glint p k * a.width i : ℕ) * interval p := by
  obtain ⟨k,_,even,h⟩ := large_multiple p s 0 (by decide : 0 < 2)
  let u := (glint p k * a.width i : ℕ) * interval p
  let t := u / keyStart i j
  have eq : keyStart i j * t = u := mul_div_cancel₀ _ (keyStart_pos ..).ne'
  have ub : k * interval p ≤ u :=
    mul_le_mul_of_nonneg_right
      (by exact_mod_cast (glint_lower p k).trans (Nat.le_mul_of_pos_right _ (a.width_pos i)))
      (interval_pos p).le
  have := interval_pos p
  have ut : u ≤ t := le_div_self (by unfold u; positivity) (keyStart_pos ..)
    ((keyStart_max ..).trans (by norm_num))
  obtain ⟨le,ht⟩ := h _ (ub.trans ut)
  exact ⟨_,le,ht,k,even_iff_two_dvd.mpr even,glint_ready c i j ht.pos.le eq,eq⟩

private lemma low_time (p : Nat.Primes) (s : ℝ) (w : ℕ) :
    ∃ t ≥ s, loud p t ∧ ∃ m : ℕ, w ≤ m ∧ w.factorial * p.val^w ∣ m ∧
      t = 2 * (m * interval p) := by
  obtain ⟨m,wm,div,h⟩ := large_multiple p s w
    (Nat.mul_pos w.factorial_pos (pow_pos p.prop.pos w))
  obtain ⟨le,ht⟩ := h _ (le_mul_of_one_le_left
    (mul_nonneg (by positivity) (interval_pos p).le) (by norm_num : (1 : ℝ) ≤ 2))
  exact ⟨_,le,ht,m,wm,div,rfl⟩

variable {c}

lemma Gift.plays (gift : c.Gift) : c.PlaysBars := by
  rintro (⟨(_|_),r⟩|r) b s
  · obtain ⟨_,le,ht,m,wm,div,eq⟩ := low_time p s (a.width (axis r))
    exact ⟨_,le,ht,gift.pure ht.pos _ _,fun j _ => gift.low ht r wm div eq j⟩
  · let w := a.width (axis r)
    let j := if h : b < w then (⟨b,h⟩ : Fin w) else ⟨0,a.width_pos _⟩
    obtain ⟨_,le,ht,k,even,hk,eq⟩ := high_time c s (axis r) j
    refine ⟨_,le,ht,gift.pure ht.pos _ _, fun i e => ?_⟩
    change i.val = b at e
    have ij : i = j := by
      have h : b < w := e ▸ i.isLt
      unfold j
      rw [dite_eq_left h]
      exact Fin.ext e
    rw [ij]
    exact gift.high ht hk even r j eq
  · obtain ⟨_,le,ht,m,wm,_,eq⟩ := low_time p s 1
    exact ⟨_,le,ht,c.pure_aux r ht.pos,fun j _ => c.hit_aux r ht.pos wm eq j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma
