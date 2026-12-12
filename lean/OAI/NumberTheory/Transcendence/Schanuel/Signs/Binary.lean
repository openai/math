module

public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Basic

/-!
# Losing bits with a dyadic matrix

If the low `b` bits of `x` are known, that determines
the low `a` bits after applying a rounded matrix
with at most `b-a` dyadic digits in the denominator.
This is literal bit compatibility, not merely up to thin maps.
Used in diamond resolution at fence knots.
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register Growth MovingFlags Filter
open scoped Alphabet

@[expose] def Binary (d : ℕ) (z : ℂ) : Prop :=
  2 ^ d * z.re ∈ (⊥ : Subring ℝ) ∧ 2 ^ d * z.im ∈ (⊥ : Subring ℝ)

namespace Binary

variable {d : ℕ} {z : ℂ}

theorem mono {e} (h : Binary d z) (he : d ≤ e) : Binary e z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [add_comm, Binary, pow_add, mul_assoc, mul_assoc]
  exact ⟨mul_mem (pow_mem (ofNat_mem ..) _) h.1, mul_mem (pow_mem (ofNat_mem ..) _) h.2⟩

theorem neg (h : Binary d z) : Binary d (-z) := by simpa [Binary] using h

theorem zero (d) : Binary d 0 := by simp [Binary]
theorem one (d) : Binary d 1 := by
  simp [Binary]
  exact pow_mem (ofNat_mem ..) d

theorem rise_entries (h : Binary d z) (i j) : Binary d (rise z i j) := by
  rcases i with ⟨⟩|⟨⟩ <;> rcases j with ⟨⟩|⟨⟩
  · exact one _
  · exact h
  · exact zero _
  · exact one _

end Binary

variable {a b n : ℕ} {ι α β : Type}

private theorem bits_rd_eq {r s : ℝ} (h : (r - s) / 2^a ∈ (⊥ : Subring ℝ)) :
    Bits.rd a r = Bits.rd a s := by
  obtain ⟨k,hk⟩ := Subring.mem_bot.mp h
  rw [eq_div_iff (by positivity)] at hk
  rw [show r = s + ↑(k * 2 ^ a) by push_cast; linarith,
    Bits.rd, Bits.rd, Int.floor_add_intCast]
  push_cast
  rw [show (2 : Bits a) ^ a = 0 by exact_mod_cast ZMod.natCast_self (2^a), mul_zero, add_zero]

private theorem chip_low (ha : a ≤ b) (hb : b ≤ n)
    [Fintype α] (g : Matrix β α ℝ)
    (hg : ∀ i j, 2 ^ (b-a) * g i j ∈ (⊥ : Subring ℝ))
    (x : Chip n α) (i : β) :
    Bits.low (ha.trans hb) (Chip.round g x i) =
      Bits.low ha (Chip.round g (fun j => Bits.low hb (x j)) i) := by
  rw [Chip.round_apply, Chip.round_apply, Bits.rd, Bits.rd, map_intCast, map_intCast]
  apply bits_rd_eq
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine sum_mem fun j _ => ?_
  let k := (x j).val / 2^b
  have hv : ((x j).val : ℝ) = (Bits.low hb (x j)).val + 2^b * (k:ℝ) := by
    rw [Bits.low_val]
    exact_mod_cast (Nat.mod_add_div _ _).symm
  rw [hv, mul_add, add_sub_cancel_left, show _ / _ = 2^(b-a) * g i j * k by
    rw [pow_sub₀ _ (by norm_num) ha]; ring]
  exact mul_mem (hg i j) (natCast_mem ..)

private theorem bits_low (ha : a ≤ n) (x : ComplexDigits n α) :
    ComplexDigits.bits a α (ComplexDigits.low ha x) = fun i => Bits.low ha (ComplexDigits.bits n α x i) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

theorem low_round_of_binary (ha : a ≤ b) (hb : b ≤ n)
    [Fintype α] (g : Matrix β α ℂ)
    (hg : ∀ i j, Binary (b-a) (g i j))
    (x : ComplexDigits n α) :
    ComplexDigits.low (ha.trans hb) (ComplexDigits.round g x) =
      ComplexDigits.low ha (ComplexDigits.round g (ComplexDigits.low hb x)) := by
  apply (ComplexDigits.bits a β).injective
  rw [bits_low, bits_low, ComplexDigits.bits_round, ComplexDigits.bits_round, bits_low]
  refine funext (chip_low ha hb _ ?_ _)
  rintro (i|i) (j|j)
  · exact (hg i j).1
  · change 2^(b-a) * -(g i j).im ∈ _
    rw [mul_neg]
    exact neg_mem (hg i j).2
  · exact (hg i j).2
  · exact (hg i j).1

open LimitState
variable [StateSpace.Facts] {B : ScaledFamily ι} {a b n : ι → ℕ}

section
variable [Fintype β] [Finite α]

private theorem le_lowBits_pull (ha : a ≤ n)
    {g : Matrix β α (UltraGerm B.U ℂ)} (hq : B.QuasiAdditive (q n g))
    {x : Register B n β} {y : Register B a α} :
    y ≤ lowBits a (pull g x) ↔
      Map (fun i z => ComplexDigits.low (ha i) (q n g i z)) x y ∧ y ≤ anchor B _ 1 := by
  rw [le_lowBits ha, pull, map_from_forward hq, ← le_lowBits ha, lowBits_anchor ha]

theorem lowBits_pull_of_binary (ha : a ≤ b) (hb : b ≤ n)
    {g : ι → Matrix β α ℂ}
    (hg : ∀ᶠ i in B.U, ∀ j k, Binary (b i - a i) (g i j k))
    (hq : B.QuasiAdditive (q n (matrixGerm B.U g))) (hq' : B.QuasiAdditive (q b (matrixGerm B.U g)))
    (x : Register B n β) :
    lowBits a (pull (matrixGerm B.U g) x) =
      lowBits a (pull (matrixGerm B.U g) (lowBits b x)) := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_lowBits_pull (ha.trans hb) hq, le_lowBits_pull ha hq', map_lowBits hb]
  refine and_congr_left' (map_near (.of_eventually ?_))
  filter_upwards [q_flicker B.U n g, q_flicker B.U b g, hg] with i h h' hg
  intro z
  rw [h, h']
  exact low_round_of_binary (ha i) (hb i) _ (fun j k => hg k j) z

end

end OAI.NumberTheory.Transcendence.Schanuel.Signs
