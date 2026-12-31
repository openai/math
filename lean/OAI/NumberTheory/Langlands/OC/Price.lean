module

public import OAI.NumberTheory.Langlands.OC.Window
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.OC.Payment
import OAI.NumberTheory.Langlands.OC.WindowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalPrint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.OC.TameBasic
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Evaluated image lengths, structural rules and calibration.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {B : Base} {F : LField} {v : Place F}

/-- Window-sized local matrices (grade preserved, cost ≤0). -/
structure Cheap {R : Type} [Norm R] {X Y : Space s} (m : Mat X Y R) : Prop where
  grade : X.grade = Y.grade
  bound : m.AtMost 0

theorem Cheap.seq {R : Type} [SeminormedRing R] {X Y Z : Space s}
    {m : Mat X Y R} {n : Mat Y Z R} (h : Cheap m) (k : Cheap n) :
    Cheap (m.seq n) :=
  ⟨h.grade.trans k.grade, (h.bound.seq k.bound).mono (by simp)⟩

/-- An evaluated window. -/
structure Survey (s : Scale) (B : Base) {F : LField} (v : Place F) where
  r : Realization s B
  a : ℝ
  b : ℝ
  e : (B.place F v).Eval

namespace Survey

variable (p : Survey s B v) (X Y Z : Wire s)

abbrev width := Arith.width p.a p.b

theorem width_nonneg : 0 ≤ p.width := le_max_right ..

abbrev win := p.r.win v p.a p.b

def price (m : Mat X.space Y.space v.Comp) : ℝ :=
  p.e.len (p.win X Y m).range.obj

theorem price_nonneg (m) : 0 ≤ p.price X Y m := p.e.len_nonneg _

private theorem finite (m) : p.e.eLength.rk (p.win X Y m) ≠ ⊤ :=
  p.e.sb_ne_top ((B.place F v).isLocal_reduce ..) _

private theorem price_eq (m) :
    p.price X Y m = (p.e.eLength.rk (p.win X Y m)).toReal :=
  (p.e.eLength_toReal _).symm

private theorem sandwich {C : Ac} [Abel C]
    {G : Type*} [AddCommMonoid G] [PartialOrder G]
    (l : Length C G) {H I J : C}
    (a : Mor H I) (b : Mor H J) (c : Mor I H) (d : Mor J H)
    (ca : c ≫ₐ a = aid _) (db : d ≫ₐ b = aid _) (cb : c ≫ₐ b = 0) (da : d ≫ₐ a = 0)
    (x : Mor I I) (y : Mor J J) :
    l.rk (a ≫ₐ x ≫ₐ c + b ≫ₐ y ≫ₐ d) = l.rk x + l.rk y := by
  have eq : bip.desc c d ≫ₐ bip.lift a b = aid _ := by
    rw [bip.desc_seq, bip.seq_lift, bip.seq_lift, ca, db, cb, da]
    simp [bip.lift]
  have ep : (bip.lift a b).Epic :=
    Mor.Epic.of_seq (f := bip.desc c d) (eq.symm ▸ (IsoA.refl _).hom_epic)
  have mo : (bip.desc c d).Monic :=
    Mor.Monic.of_seq (g := bip.lift a b) (eq.symm ▸ (IsoA.refl _).hom_monic)
  rw [← l.rk_map, ← l.rk_seq_monic (bip.map ..) mo,
    ← l.rk_epic_seq ep (bip.map x y ≫ₐ _), bip.map_eq_desc, bip.desc_seq,
    Mor.seq_assoc, Mor.seq_assoc y, bip.inl_desc, bip.inr_desc, bip.lift_desc]

variable [WinAPI]

theorem win_seq {m n} (h : Cheap m) (k : Cheap n) :
    p.win X Z (m.seq n) = p.win X Y m ≫ₐ p.win Y Z n :=
  (p.r.win_law ..).seq X Y Z h.grade k.grade h.bound k.bound

theorem win_add {m n} (h : Cheap m) (k : Cheap n) :
    p.win X Y (m + n) = p.win X Y m + p.win X Y n :=
  (p.r.win_law ..).add X Y h.grade h.bound k.bound

theorem win_id : p.win X X (.id _) = aid _ :=
  (p.r.win_law ..).id X

theorem win_zero (g : X.space.grade = Y.space.grade) : p.win X Y 0 = 0 :=
  (p.r.win_law ..).zero X Y g (Mat.atMost_zero _)

theorem price_seq_le_left {m n} (h : Cheap m) (k : Cheap n) :
    p.price X Z (m.seq n) ≤ p.price X Y m := by
  rw [price_eq, price_eq, win_seq p X Y Z h k]
  exact ENNReal.toReal_mono (p.finite _ _ _) (p.e.eLength.rk_seq_le_left ..)

theorem price_seq_le_right {m n} (h : Cheap m) (k : Cheap n) :
    p.price X Z (m.seq n) ≤ p.price Y Z n := by
  rw [price_eq, price_eq, win_seq p X Y Z h k]
  exact ENNReal.toReal_mono (p.finite _ _ _) (p.e.eLength.rk_seq_le_right ..)

theorem price_sum {a : Mat X.space Y.space v.Comp} {b : Mat X.space Z.space v.Comp}
    {c : Mat Y.space X.space v.Comp} {d : Mat Z.space X.space v.Comp}
    (ha : Cheap a) (hb : Cheap b) (hc : Cheap c) (hd : Cheap d)
    (ca : c.seq a = .id _) (db : d.seq b = .id _) (cb : c.seq b = 0) (da : d.seq a = 0)
    {y z} (hy : Cheap y) (hz : Cheap z) :
    p.price X X (a.seq (y.seq c) + b.seq (z.seq d)) = p.price Y Y y + p.price Z Z z := by
  rw [price_eq, price_eq, price_eq, ← ENNReal.toReal_add (p.finite Y Y y) (p.finite Z Z z),
    win_add p _ _ (ha.seq (hy.seq hc)) (hb.seq (hz.seq hd)),
    win_seq p X Y X ha (hy.seq hc), win_seq p X Z X hb (hz.seq hd),
    win_seq p Y Y X hy hc, win_seq p Z Z X hz hd]
  apply congrArg
  apply sandwich
  · rw [← win_seq p _ _ _ hc ha, ca, win_id]
  · rw [← win_seq p _ _ _ hd hb, db, win_id]
  · rw [← win_seq p _ _ _ hc hb, cb, win_zero p _ _ (hc.seq hb).grade]
  · rw [← win_seq p _ _ _ hd ha, da, win_zero p _ _ (hd.seq ha).grade]

variable [PathAPI] [WireAPI]

theorem price_pay {m} (u : Payment X.space m) {t} (ht : 0 ≤ t) (hw : t ≤ p.width)
    (h : m.coeff v = -t) :
    p.price X X (u.forward.atPlace v) = (p.width - t) * X.space.rank := by
  have k := u.budget.atMost v
  rw [h] at k
  rw [price, win, p.r.win_atPlace X X u.budget.admissible (k.mono (neg_nonpos_of_nonneg ht)),
    ← (p.r.good F).rank_wire X]
  apply Arith.Place.eval_print (u.iso p.r X) ((p.r.good F).budget u.budget) _ _ _ _ _ ht hw
  · rw [← (p.r.good F).twistLaw.neg]
    exact (p.r.good F).budget u.returnBudget
  · rw [← h]
    exact p.r.split m v

variable [AdeleBoxBound]

theorem price_upper {t} (ht : 0 ≤ t) (hw : t ≤ p.width)
    {M : Mat X.space X.space v.Comp} (e : M.AtMost (-t)) :
    p.price X X M ≤ (p.width - t) * X.space.rank := by
  obtain ⟨m,g,h⟩ := Divisor.exists_transfer s v (-t)
  obtain ⟨u⟩ := Payment.exists_payment X.space g
  have x := u.budget.atMost v
  have y := u.returnBudget.atMost v
  rw [h] at x
  rw [Divisor.coeff_neg,h,neg_neg] at y
  have z := p.price_seq_le_left X X X ⟨rfl,x.mono (neg_nonpos_of_nonneg ht)⟩
    ⟨rfl,(y.seq e).mono (add_neg_cancel _).le⟩
  rw [p.price_pay X u ht hw h, ← Mat.seq_assoc, Mat.atPlace, Mat.atPlace,
    ← Mat.map_seq, u.right, Mat.map_id, Mat.id_seq] at z
  exact z

theorem price_lower {t} (ht : 0 ≤ t) (hw : t ≤ p.width)
    {M N : Mat X.space X.space v.Comp}
    (e : Cheap M) (d : N.AtMost t) (eq : M.seq N = .id _) :
    (p.width - t) * X.space.rank ≤ p.price X X M := by
  obtain ⟨m,g,h⟩ := Divisor.exists_transfer s v (-t)
  obtain ⟨u⟩ := Payment.exists_payment X.space g
  have x := u.budget.atMost v
  rw [h] at x
  have z := p.price_seq_le_left X X X e ⟨rfl,(d.seq x).mono (add_neg_cancel _).le⟩
  rwa [← Mat.seq_assoc, eq, Mat.id_seq, p.price_pay X u ht hw h] at z

end Survey
end OAI.NumberTheory.Langlands.OC
