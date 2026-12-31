module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Azimuth.Orientation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Fair
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps

/-!
# High bits of an angular index
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Azimuth
open scoped Fin.CommRing
variable {n b : ℕ} (p : Azimuth n)

/-- Bin by leading `b` bits. -/
def bin (b : ℕ) (x : Loop n) : Fin (2^b) :=
  (((p.index x).val / 2^(n-b) : ℕ) : Fin (2^b))

lemma bin_inc {m} (h : m ≤ n) (hb : b ≤ m) (x : Loop m) :
    p.bin b (Loop.inc h x) = (p.sub h).bin b x := by
  rw [bin, grow, show n - b = (m-b)+(n-m) by omega, pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
  rfl

lemma bits (hb : b ≤ n) : 2^b * (2:ℕ)^(n-b) = 2^n := by rw [←pow_add, Nat.add_sub_of_le hb]

def layout (hb : b ≤ n) : Loop n ≃ Fin (2^b) × Fin (2^(n-b)) :=
  p.index.trans ((finCongr (bits hb).symm).trans finProdFinEquiv.symm)

lemma bin_layout (hb : b ≤ n) (x) : p.bin b x = (p.layout hb x).1 := by
  apply Fin.ext
  rw [bin, Fin.val_natCast]
  exact Nat.mod_eq_of_lt (p.layout hb x).1.isLt

lemma fair_bin (hb : b ≤ n) : Fair (p.bin b) := by
  rw [show p.bin b = _ from funext (p.bin_layout hb)]
  exact Fair.fst.comp (Fair.equiv _)

private lemma move (hb : b ≤ n) (x) (j : ℕ) :
    p.bin b (x*p.step^j) = (((((p.index x).val + j) / 2^(n-b)) : ℕ) : Fin (2^b)) := by
  rw [bin, index_mul, index_step, Nat.add_mod_mod]
  apply Fin.ext
  rw [Fin.val_natCast, Fin.val_natCast]
  conv_lhs =>
    enter [1,1,2]
    rw [← bits hb]
  rw [Nat.mod_mul_left_div_self, Nat.mod_mod]

lemma carry (hb : b ≤ n) (x y) :
    ∃ c : Bool, p.bin b (x*y) = p.bin b x + p.bin b y + if c then 1 else 0 := by
  nth_rw 1 [← step_index p y]
  rw [move _ hb, Nat.add_div (by positivity), Nat.cast_add, Nat.cast_add]
  split
  · exact ⟨true,by rw [Nat.cast_one]; rfl⟩
  · exact ⟨false,by rw [Nat.cast_zero]; rfl⟩

/-- One angular tick crosses bins only in the last column. -/
lemma tick (hb : b ≤ n) :
    ∃ a, ∀ x, p.bin b (x*p.step) ≠ p.bin b x → (p.layout hb x).2 = a := by
  set r := 2^(n-b)
  have r0 : 0 < r := by unfold r; positivity
  refine ⟨⟨r-1, by omega⟩, fun x hx => Fin.ext ?_⟩
  change (p.index x).val % r = r - 1
  by_contra h
  have := Nat.mod_lt (p.index x).val r0
  have r1 : 1 < r := by omega
  apply hx
  rw [← pow_one p.step, move _ hb, Nat.add_div r0,
      Nat.div_eq_of_lt r1, Nat.mod_eq_of_lt r1, ite_eq_right (by omega), add_zero, add_zero]
  rfl

lemma fair_bit (p : Azimuth (n+1)) (hb : b ≤ n) (z) :
    Fair (fun x => p.bin b (Loop.bit z x)) := by
  by_cases hz : z ∈ Set.range Loop.up
  · obtain ⟨y,rfl⟩ := hz
    simp_rw [← Loop.flip_bit, Loop.up, bin_inc p n.le_succ hb]
    exact (fair_bin _ hb).comp (Fair.snd.comp (Fair.equiv _))
  · exact (fair_bin _ (hb.trans n.le_succ)).comp
      (Fair.equiv (.ofBijective _ (Loop.bit_bijective hz)))
end Azimuth
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
