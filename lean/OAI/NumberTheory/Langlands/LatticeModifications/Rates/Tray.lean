module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stock

/-!
# Allocating individual banks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

variable {Leg : Type} {m : Micro}

structure Tray (c : ClockData Leg) (w : Stock m) where
  Slot : Type
  [fin : Fintype Slot]
  leaf : Slot → w.Leaf
  row : Slot → c.WorkerRow m
  wt : Slot → ℝ
  wt_pos (j) : 0 < wt j

attribute [instance] Tray.fin

variable {c : ClockData Leg} {w : Stock m}

namespace Tray

instance : Zero (Tray c w) := ⟨{
    Slot := Empty
    leaf := Empty.elim
    row := Empty.elim
    wt := Empty.elim
    wt_pos j := j.elim
  }⟩

variable (t : Tray c w)

def mass : ℝ := ∑ j, t.wt j

open Classical in
def usage (l : w.Leaf) (r : c.WorkerRow m) : ℝ :=
  ∑ j, if t.leaf j = l ∧ t.row j = r then t.wt j else 0

def maxUsage [Fintype Leg] (w : Stock m) (l : w.Leaf) (r : c.WorkerRow m) : ℝ :=
  m.M ^ 2 * c.workerRate (w.chip l) m (w.worker l) r.2.2.val * m.workerAmp

def Fits [Fintype Leg] {I : Type} [Fintype I] (T : I → Tray c w) : Prop :=
  ∀ l r, (∑ i, (T i).usage l r) ≤ maxUsage w l r

structure Layout {R : Reel c} (k : Hire w R) (g : R.Groups) (i : Option g.Color) where
  slot : g.Part i ≃ t.Slot
  leaf (j) : k.leaf j.val = t.leaf (slot j)
  row (j) : k.row j.val = t.row (slot j)
  wt (j) : R.wt m j.val.1 = t.wt (slot j)

lemma Layout.mass {t : Tray c w} {R : Reel c} {k : Hire w R} {g : R.Groups} {i}
    (l : t.Layout k g i) : g.mass m i = t.mass :=
  Fintype.sum_equiv l.slot _ _ l.wt

instance : IsEmpty (0 : Tray c w).Slot :=
  inferInstanceAs (IsEmpty Empty)

@[simp] lemma mass_zero : (0 : Tray c w).mass = 0 :=
  Fintype.sum_empty _

@[simp] lemma usage_zero (l r) : (0 : Tray c w).usage l r = 0 :=
  Fintype.sum_empty _

variable {I : Type} [Fintype I]

def reel (T : I → Tray c w) : Reel c where
  Packet := Σ i, (T i).Slot
  decPacket := Classical.typeDecidableEq _
  Row _ := Unit
  summand b := ((T b.1).row b.2).2.1
  rate b := ⟨(T b.1).wt b.2 / (m.M ^ 2 * m.workerAmp),
    div_pos ((T b.1).wt_pos b.2) (mul_pos (pow_pos m.M_pos _) m.workerAmp_pos)⟩

def hire (T : I → Tray c w) : Hire w (reel T) where
  leaf j := (T j.1.1).leaf j.1.2
  variant j := ((T j.1.1).row j.1.2).1
  recut j := ((T j.1.1).row j.1.2).2.2

lemma reel_wt (T : I → Tray c w) (b : (reel T).Packet) :
    (reel T).wt m b = (T b.1).wt b.2 := by
  have := m.M_pos
  have := m.workerAmp_pos
  change _ * ((T b.1).wt b.2 / _) * _ = _
  field_simp

lemma sum_reel_slot (T : I → Tray c w) (f : (reel T).Slot → ℝ) :
    ∑ j, f j = ∑ i, ∑ j : (T i).Slot, f ⟨⟨i, j⟩, ()⟩ := by
  let e : (Σ i, (T i).Slot) ≃ (reel T).Slot :=
    ⟨fun j => ⟨j, ()⟩, Sigma.fst, fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp e f, Fintype.sum_sigma]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma reel_total (T : I → Tray c w) :
    (reel T).total m = ∑ i, (T i).mass := by
  rw [Reel.total, sum_reel_slot]
  simp only [reel_wt, mass]

lemma Fits.hire [Fintype Leg] {T : I → Tray c w} (h : Fits T) :
    (Tray.hire T).Fits := by
  intro l r
  have := m.M_pos
  have := m.workerAmp_pos
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos m.M_pos 2) m.workerAmp_pos)
  refine le_of_eq_of_le ?_ ((h l r).trans (by unfold maxUsage; exact le_of_eq (by ring)))
  rw [Hire.usage, sum_reel_slot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, usage]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_ite, mul_zero]
  have e := reel_wt T ⟨i, j⟩
  erw [Reel.wt, mul_right_comm] at e
  simp only [e]
  rfl

variable [DecidableEq I] (T : Option I → Tray c w)

@[reducible] def groups : (reel T).Groups where
  Color := I
  group j := j.1.1

def layout (i : Option I) : (T i).Layout (hire T) (groups T) i where
  slot := {
    toFun := fun ⟨j,h⟩ => (show j.1.1 = i from h) ▸ j.1.2
    invFun := fun j => ⟨⟨⟨i,j⟩, ()⟩, rfl⟩
    left_inv := by rintro ⟨j,rfl⟩; rfl
    right_inv := fun _ => rfl
  }
  leaf := by rintro ⟨j,rfl⟩; rfl
  row := by rintro ⟨j,rfl⟩; rfl
  wt := by rintro ⟨j,rfl⟩; exact reel_wt _ _

end Tray

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
