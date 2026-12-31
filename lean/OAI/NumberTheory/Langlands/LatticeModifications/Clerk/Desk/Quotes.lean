module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk.Listens.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Ribbon

/-!
# Quoting Wheel prices in a BT lattice

API for the long displayed lattice (`price` of a fee on the posed
pair). Operations include shifting, paying for combinations of
fees, and inheriting common pay through eras.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

namespace Desk

variable {U : UFrame I} {h : Holders p} {S : Type*} {d : Desk U h S}
  {x : Client M} {m : ℝ} {a b : S → ℝ}

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {price : (S → ℝ) → Λ}
open Epic.Crate

/-- Correct lattice action and gap prices at a listening desk. -/
structure Quotes (d : Desk U h S) (x : Client M) (m : ℝ) (price : (S → ℝ) → Λ)
    : Prop where
  hears : d.Listens x m
  penalty {a b : _} : SmallFee a → SmallFee b →
    gap (price a) (price b) = m * (d.bill x (a ⊔ b) - d.bill x a)
  const {k} : 0 ≤ k → price (fun _ => k) = shift (price 0) (-k)
  both {a b : _} : SmallFee a → SmallFee b → price (a ⊔ b) = price a ⊓ price b
  erase {a : _} : SmallFee a → ∀ {k}, 0 ≤ k →
    price (eraseFee a k) = price 0 ⊓ shift (price a) k

namespace Quotes
variable (q : d.Quotes x m price)
include q

lemma cost (ha : SmallFee a) :
    gap (price 0) (price a) = m * d.bill x a := by
  rw [q.penalty .zero ha, sup_eq_right.mpr ha.nonneg, q.hears.bill_zero, sub_zero]

lemma anti (ha : SmallFee a) (hb : SmallFee b) (e : a ≤ b) : price b ≤ price a := by
  rw [← inf_eq_right, ← q.both ha hb, sup_eq_right.mpr e]

lemma le (ha : SmallFee a) : price a ≤ price 0 :=
  q.anti .zero ha ha.nonneg

lemma move (ha : SmallFee a) {k : ℝ} (hk : 0 ≤ k) :
    price (fun s => a s + k) = shift (price a) (-k) := by
  have hb : SmallFee (fun s => a s + k) := ha.add (.const hk)
  have h1 : eraseFee (fun s => a s + k) k = a :=
    funext fun s => (congrArg (max 0) (add_sub_cancel_right (a s) k)).trans
      (max_eq_right (ha.nonneg s))
  have h2 := q.anti (.const hk) hb (fun s => le_add_of_nonneg_left (ha.nonneg s))
  calc
    _ = shift (price 0 ⊓ shift (price (fun s => a s + k)) k) (-k) := by
      rw [shift_inf, shift_shift, add_neg_cancel, shift_zero, ← q.const hk,
        inf_eq_right.mpr h2]
    _ = _ := by rw [← q.erase hb hk,h1]

/-- Chop into a more expensive base. -/
lemma chop (ha : SmallFee a) (hb : SmallFee b) {k : ℝ} (hk : 0 ≤ k) :
    price a ⊓ shift (price b) k = price (a ⊔ eraseFee b k) := by
  rw [q.both ha (hb.erase hk), q.erase hb hk, ← inf_assoc, inf_eq_left.mpr (q.le ha)]

lemma quoted (ha : SmallFee a) (hb : SmallFee b) :
    Tendsto (fun i => m * (d.reg x i).crate.penalty a b) U.f
      (𝓝 (gap (price a) (price b))) := by
  rw [q.penalty ha hb]
  exact ((q.hears.cost_tendsto (ha.sup hb)).sub (q.hears.cost_tendsto ha)).const_mul _

lemma eligible (ha : SmallFee a) :
    Tendsto (fun i => m * d.cost x a i) U.f (𝓝 (gap (price 0) (price a))) := by
  rw [q.cost ha]; exact (q.hears.cost_tendsto ha).const_mul _

lemma shared_le (ha : SmallFee a) (hb : SmallFee b)
    (h : ∀ᶠ i in U.f, (d.reg x i).crate.penalty a b ≤ 0) :
    price a ≤ price b :=
  gap_nonpos.mp (le_of_tendsto (q.quoted ha hb)
    (h.mono fun _ hi => mul_nonpos_of_nonneg_of_nonpos q.hears.nonneg hi))

lemma clip_gap (ha : SmallFee a) {k : ℝ} (hk : 0 ≤ k) :
    clip (price 0) (price a) k =
      gap (price 0) (price a) - gap (price 0) (price (eraseFee a k)) := by
  rw [q.erase ha hk, clip, lower_eq_shift _ hk, ← gap_shift_right]
  simp only [gap, ← inf_assoc, inf_idem]

lemma clip_eligible (ha : SmallFee a) {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun i => m * (d.cost x a i - d.cost x (eraseFee a k) i)) U.f
      (𝓝 (clip (price 0) (price a) k)) := by
  rw [q.clip_gap ha hk]
  simpa only [mul_sub] using (q.eligible ha).sub (q.eligible (ha.erase hk))

end Quotes
end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
