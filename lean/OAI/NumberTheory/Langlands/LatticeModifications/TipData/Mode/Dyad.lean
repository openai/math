module

public import OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode

/-!
# Exponent pair of a mode
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode

open Exchange

variable {n : ℕ} {E : Type} {a : TipData n E}
  {A : Type} [CommRing A]

def pair (x y : Step n E) (e : E) (hi : Bool) : ℕ × ℕ := by
  classical
  let r := Fintype.card (x.BlockIdx e true)
  exact if e = y.factor then
    if hi = y.down then (if y.down then (0,1) else (1,0))
    else if r = 0 then (0,0)
    else if y.down then (r-1+1,r-1) else (r-1,r-1+1)
  else if hi = y.down then (0,0) else (r,r)

def dyad : a.Mode → ℕ × ℕ
  | .left e hi => pair a.y.rev a.x.rev e (!hi)
  | .right e hi => pair a.x a.y e hi
  | .dab => (1,0)

private lemma pair_le (x y : Step n E) (e : E) (hi : Bool) :
    (pair x y e hi).1 ≤ n ∧ (pair x y e hi).2 ≤ n := by
  have hr : Fintype.card (x.BlockIdx e true) ≤ n :=
    (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
  have hn := x.rank_pos.trans_le x.rank_le
  unfold pair
  dsimp only
  split_ifs <;> dsimp only <;> omega

lemma dyad_le (m : a.Mode) :
    m.dyad.1 ≤ n ∧ m.dyad.2 ≤ n := by
  cases m
  · exact pair_le ..
  · exact pair_le ..
  · exact ⟨a.x.rank_pos.trans_le a.x.rank_le, Nat.zero_le _⟩

variable {t u v : A} (h : t = u*v)
include h

private lemma pair_eq (x y : Step n E) (e : E) (hi : Bool) :
    Exchange.dye x y t u v e hi = u ^ (pair x y e hi).1 * v ^ (pair x y e hi).2 := by
  rw [h]
  unfold Exchange.dye pair
  dsimp only
  split_ifs <;> simp [mul_pow,pow_succ,mul_assoc,mul_left_comm,mul_comm]

lemma dye_eq (m : a.Mode) : m.dye t u v = u ^ m.dyad.1 * v ^ m.dyad.2 := by
  cases m
  · exact pair_eq h ..
  · exact pair_eq h ..
  · simp [dyad,dye]

lemma dye_dvd (m : a.Mode) : m.dye t u v ∣ t ^ n := by
  rw [m.dye_eq h,h,mul_pow]
  exact mul_dvd_mul (pow_dvd_pow u m.dyad_le.1) (pow_dvd_pow v m.dyad_le.2)

end OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode
