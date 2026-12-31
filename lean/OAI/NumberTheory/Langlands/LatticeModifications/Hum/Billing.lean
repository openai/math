module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Delivery

/-!
# Reading bills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal

lemma vol_pos {d : ℕ} {b : ℝ} (hb : 0 < b) : 0 < vol d b := by
  unfold vol
  positivity

namespace Order

variable {d : ℕ} (o : Order d)

lemma e_pos : 0 < o.e := by linarith [o.small, o.T.ε_pos]

lemma C_pos : 0 < o.C := o.b_pos.trans_le o.b_le

lemma C_le : o.C ≤ o.L := (le_add_of_nonneg_right o.b_pos.le).trans o.room

lemma thresh_nonneg : 0 ≤ o.thresh :=
  mul_nonneg (mul_pos (allowance_pos o.pos o.T o.e_pos) o.width).le
    (mul_nonneg o.unit (vol_pos o.b_pos).le)

lemma loss_nonneg : 0 ≤ o.loss :=
  mul_nonneg (mul_pos o.e_pos o.width).le (mul_nonneg o.unit (vol_pos o.C_pos).le)

lemma crown {Ω θ x : ℝ} (hΩ : o.u ≤ Ω)
    (h : o.h * (Ω * vol d o.b) - x + θ ≤
      min 1 (allowance d o.T o.e) * o.h * (Ω * vol d o.b)) :
    o.h * (o.u * vol d o.b) - x + θ ≤ o.thresh := by
  let m := min 1 (allowance d o.T o.e)
  have : m ≤ 1 := min_le_left ..
  have a := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hΩ (vol_pos (d := d) o.b_pos).le)
    (mul_nonneg (sub_nonneg.mpr this) o.width.le)
  have m₀ : m ≤ allowance d o.T o.e := min_le_right ..
  trans m * o.h * (o.u * vol d o.b)
  · dsimp [m] at *
    linarith
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m₀ o.width.le)
      (mul_nonneg o.unit (vol_pos o.b_pos).le)

end Order


namespace Bill
variable {d : ℕ} {o : Order d} {I : Type} {g : I → Gear} {U : UFrame I} {X : Wire g}
  {x : Sleeve X}
  (b : Bill U o x)

abbrev Tray := b.jet.Tray o.L o.h

abbrev J (s : ℝ) : b.Tray := b.jet.cup o.L o.h s

abbrev maxPaid := b.invoice.post (⊤ : b.Tray)

lemma paid_le (s : ℝ) : b.paid s ≤ b.maxPaid :=
  b.invoice.post_mono o.width.le le_top

/-- Cut into the billable snapshot range. -/
def ask (p : Cut X) : Snapshot b.b :=
  ⟨(b.v.stamp p ⊔ b.invoice.floor.val) ⊓ b.maxPaid.val,
   ((elen _).sb_mono inf_le_right).trans_lt b.maxPaid.lt⟩

lemma ask_floor (p) : b.invoice.floor ≤ b.ask p :=
  Snapshot.val_le.mp (le_inf le_sup_right (Snapshot.val_le.mpr (b.invoice.floor_le _)))

lemma ask_le (p) : b.ask p ≤ b.maxPaid :=
  Snapshot.val_le.mp inf_le_right

def read (p : Cut X) : b.Tray :=
  b.invoice.read o.width.le (b.ask p)

lemma read_cost (s : ℝ) (p : Cut X) :
    ENNReal.ofReal (gap (b.J s) (b.read p)) =
      (elen _).eGap (b.paid s).val (b.v.stamp p ⊔ b.invoice.floor.val) := by
  rw [read, b.invoice.gap_read o.width.le (b.ask_floor p), Snapshot.ofReal_gap]
  exact (elen _).eGap_inf_right _ (Snapshot.val_le.mpr (b.paid_le s))

lemma paid_read :
    b.invoice.read o.width.le b.maxPaid = (⊤ : b.Tray) :=
  top_unique ((b.invoice.le_read o.width.le (b.invoice.floor_le _)).mpr le_rfl)


variable {b}

lemma floor_stamp (hcap : b.invoice.floor.val ≤ b.v.stamp x.cap) {p : Cut X}
    (hp : x.within U p) : b.invoice.floor.val ≤ b.v.stamp p :=
  hcap.trans <| (elen_faithful _).eGap_eq_zero.mp (by rwa [b.v.cost])

lemma Detects.bound {haze : ℝ≥0∞} (h : b.Detects haze) (p : Cut X) (hp : x.within U p) :
    x.take U p ≤ haze + ENNReal.ofReal (gap (b.J o.C) (b.read p)) := by
  rw [read_cost, sup_eq_left.mpr (floor_stamp h.cap hp), Sleeve.take, ← b.v.cost]
  exact ((elen _).eGap_triangle ..).trans (add_le_add h.cover le_rfl)

lemma Charges.bound (h : b.Charges) (p : Cut X) :
    ENNReal.ofReal (gap (b.J o.C) (b.read p)) ≤ x.take U p := by
  rw [read_cost, Sleeve.take, ← b.v.cost]
  exact ((elen _).eGap_anti_right _ le_sup_left).trans ((elen _).eGap_mono_left h _)

variable (b) in
lemma gap_J_bot {s : ℝ} (hs : 0 < s) (hs' : s ≤ o.L) :
    gap (b.J s) ⊥ = o.h * (o.u * vol d s) := by
  rw [rankIcc_gap]
  change gap ((b.jet.shaft (min s o.L)).win o.h) ⊥ = _
  rw [Snapshot.gap_bot, min_eq_left hs', Shaft.length _ o.width.le, b.jet.rate hs, b.density]
  rfl

lemma Detects.take_le {haze : ℝ≥0∞} (h : b.Detects haze) (p : Cut X)
    (hp : x.within U p) :
    x.take U p ≤ haze + ENNReal.ofReal (o.h * (o.u * vol d o.C)) := by
  rw [← b.gap_J_bot o.C_pos o.C_le]
  exact (h.bound p hp).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (gap_anti_right bot_le _)))

private lemma pay_inf {α : Type*} [Lattice α] [Ranked α]
    (a c : α) {u : α} (hc : u ≤ c) :
    gap (a ⊓ c) u = gap a u - gap a c := by
  rw [gap, gap, gap, inf_assoc, inf_eq_right.mpr hc]
  abel

lemma Crown.bound {θ : ℝ} (h : b.Crown θ) (hθ : 0 ≤ θ) (p : Cut X)
    (hp : x.within U p) (hd : x.deficit U p ≤ ENNReal.ofReal θ) :
    gap (b.read p ⊓ b.J o.b) ⊥ ≤ o.thresh := by
  suffices gap (b.paid o.b ⊓ b.ask p) b.invoice.floor ≤ θ by
    rw [pay_inf _ _ (b.ask_floor p)] at this
    rw [inf_comm, pay_inf _ _ bot_le, read, b.invoice.gap_read o.width.le
      (b.ask_floor p), b.gap_J_bot o.b_pos (o.b_le.trans o.C_le)]
    change _ - gap (b.paid o.b) _ ≤ _
    linarith [h.full]
  · rw [← ENNReal.ofReal_le_ofReal_iff hθ]
    apply le_trans _ hd
    rw [Snapshot.ofReal_gap, Sleeve.deficit, ← b.v.cost, h.cap]
    apply Length.eGap_mono_left
    have hp' : (b.ask p).val ≤ b.v.stamp p :=
      inf_le_left.trans (sup_le le_rfl (floor_stamp h.cap.ge hp))
    rw [Snapshot.val_inf]
    rcases h.low with hz|hlo
    · rw [hz, sup_bot_eq]
      exact inf_le_right.trans hp'
    · rw [b.v.stamp_sup]
      exact le_inf (inf_le_right.trans hp') (inf_le_left.trans hlo)


variable {Y Z : Wire g} {y : Sleeve Y} {z : Sleeve Z}
  {a : Bill U o x} {b : Bill U o y} {c : Bill U o z}
  {f : Pair X Y Z}

lemma Pairing.left (P : Pairing f a b c) :
    P.fieldSplit.Sees a.maxPaid b.invoice.floor c.maxPaid := by
  apply (P.together.match_post P.jets o.L_pos o.width.le (a.invoice.floor_le _) le_rfl
    (P.fieldSplit.ram.left P.floors (Snapshot.val_le.mpr (a.invoice.floor_le _))) _).mp
  rw [a.paid_read]
  exact P.ram.bot_left _ _

lemma Pairing.right (P : Pairing f a b c) :
    P.fieldSplit.Sees a.invoice.floor b.maxPaid c.maxPaid := by
  apply (P.together.match_post P.jets o.L_pos o.width.le le_rfl (b.invoice.floor_le _)
    (P.fieldSplit.ram.right P.floors (Snapshot.val_le.mpr (b.invoice.floor_le _))) _).mp
  rw [b.paid_read]
  exact P.ram.bot_right _ _

lemma Pairing.read (P : Pairing f a b c) {p q r} (h : Lead U f p q r) :
    P.ram.rel (a.read p) (b.read q) (c.read r) := by
  apply P.together.pull P.jets o.L_pos o.width.le (a.ask_floor _) (b.ask_floor _) (c.ask_floor _)
  let R := P.fieldSplit.ram
  let A := a.v.stamp p ⊔ a.invoice.floor.val
  let B := b.v.stamp q ⊔ b.invoice.floor.val
  let C := c.v.stamp r ⊔ c.invoice.floor.val
  have leA : a.invoice.floor.val ≤ A := le_sup_right
  have leB : b.invoice.floor.val ≤ B := le_sup_right
  have rel : R.rel A B C := by
    apply R.inf _ (R.mono P.floors leA leB le_rfl)
    exact R.mono (P.sends _ _ _ h) (show _ ≤ A from le_sup_left)
      (show _ ≤ B from le_sup_left) le_rfl
  have rq : R.rel (a.ask p).val B (c.ask r).val := by
    refine R.sup_left (R.out rel (show _ ≤ C from inf_le_left)) ?_
    exact R.mono P.left le_rfl leB (Snapshot.val_le.mpr (c.ask_le _))
  exact R.sup_right rq (R.mono P.right (Snapshot.val_le.mpr (a.ask_floor _)) le_rfl
    (Snapshot.val_le.mpr (c.ask_le _)))

end Bill
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
