module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Scale
import OAI.NumberTheory.RankCircuits.XL.Classic.Sturm

/-! Uniform Sturm intertwining criterion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

/-- At level N, q is spherical; and the naive positive pitch formula forces
both the Hecke action and triviality of the corresponding central action. -/
structure Crisp (N : ℕ) (q : Primes) : Prop where
  away : ¬ q.val ∣ N
  pitch {f g} : Sheet N f → Sheet N g →
    (∀ n, 0 < n → note n g = note (q.val*n) f +
      if q.val ∣ n then (q : ℂ) * note (n/q.val) f else 0) →
    Hec q f = g ∧ Zq q • f = f

variable {N : ℕ} [NeZero N]

theorem unique {f g} (hf : Sheet N f) (hg : Sheet N g)
    (a : ∀ n, 0 < n → note n f = note n g) : f = g := by
  have hd : Sheet N (f-g) := hf.sub hg
  apply sub_eq_zero.mp
  apply detectSheet hd
  apply Tone.mute hd.tone
  intro n hn
  change note n (f-g) = 0
  rw [map_sub, sub_eq_zero, a n hn]

theorem crisp (N : ℕ) [NeZero N] : ∀ᶠ q in cofinite, Crisp N q := by
  obtain ⟨B,hB⟩ := Tone.sturm N
  filter_upwards [large_not_dvd (NeZero.ne N), large_val B] with q hq hqB
  refine ⟨hq, ?_⟩
  intro f g hf hg h
  have e : Hec q f = g := by
    have hd : Sheet N (Hec q f - g) := (hf.hec hq).sub hg
    apply sub_eq_zero.mp
    apply detectSheet hd
    apply hB _ hd.tone
    intro n hn hB
    have nd : ¬ q.val ∣ n := fun d => hqB.not_ge ((Nat.le_of_dvd hn d).trans hB)
    change note n (Hec q f - g) = 0
    rw [map_sub, sub_eq_zero, hec_note hf, h n hn, ite_eq_right nd, ite_eq_right nd]
  refine ⟨e, unique (hf.Z q) hf ?_⟩
  intro n hn
  have h1 := h (q.val*n) (Nat.mul_pos q.prop.pos hn)
  rw [← e, hec_note hf, ite_eq_left (dvd_mul_right ..), ite_eq_left (dvd_mul_right ..),
    Nat.mul_div_cancel_left _ q.prop.pos] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.prop.ne_zero) (add_left_cancel h1)

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
