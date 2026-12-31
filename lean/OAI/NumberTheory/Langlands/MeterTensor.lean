module

public import OAI.NumberTheory.Langlands.Meter.Law
public import OAI.NumberTheory.Langlands.Meter.Split
public import OAI.NumberTheory.Langlands.IndepPair
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cylinder labels and independence
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  (m : Meter α S) (n : Meter β T) (P : IndepPair α β γ)

/-- Cylinder on the left factor (defeq push by leftHom when applicable). -/
def onLeft : Meter γ S where
  cell s := P.left (m.cell s)
  measure := ENNReal.ofReal (rk (⊤ : β)) • m.measure
  cell_empty := by simp
  cell_univ := by simp
  cell_inter hs ht := by rw [m.cell_inter hs ht, map_inf]
  cell_union hs ht := by rw [m.cell_union hs ht, map_sup]
  cell_not_meas hs := by rw [m.cell_not_meas hs, map_bot]
  measure_apply hs := by
    rw [Measure.smul_apply, smul_eq_mul, m.measure_apply hs, mul_comm,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (rk_mono bot_le)), sub_mul,
      ← P.rk_left, ← P.rk_left, map_bot]

/-- Cylinder on the right factor. -/
def onRight : Meter γ T :=
  n.onLeft P.swap

@[simp] theorem cell_onLeft (s : Set S) : (m.onLeft P).cell s = P.left (m.cell s) := rfl

@[simp] theorem cell_onRight (t : Set T) : (n.onRight P).cell t = P.right (n.cell t) := rfl

theorem push_leftHom' (h) : m.push (P.leftHom' h) = m.onLeft P := rfl

theorem push_rightHom' (h) : n.push (P.rightHom' h) = n.onRight P := rfl

theorem splits_right (y : β) : (m.onLeft P).Splits (P.right y) := by
  intro s hs
  rw [inf_comm, inf_comm (P.right y)]
  change P.rect _ _ ⊔ P.rect _ _ = _
  rw [← P.sup_rect, (m.cell_isCompl hs).sup_eq_top, P.top_rect]

theorem splits_left (x : α) : (n.onRight P).Splits (P.left x) :=
  n.splits_right P.swap x

theorem commute_onLeft_onRight : (m.onLeft P).Commute (n.onRight P) :=
  fun t _ ↦ m.splits_right P (n.cell t)

/-- The joint tensor label, junk when no joint label exists. -/
def tensor : Meter γ (S × T) :=
  (m.onLeft P).prod (n.onRight P)

theorem _root_.OAI.NumberTheory.Langlands.IndepPair.rk_rect_sub (x : α) (y : β) :
    rk (P.rect x y) - rk (⊥ : γ) = (rk x - rk (⊥ : α)) * (rk y - rk (⊥ : β)) := by
  rw [sub_mul, mul_sub, mul_sub, ← P.rk_rect, ← P.rk_rect, ← P.rk_rect, ← P.rk_rect,
    P.rect_bot, P.bot_rect, P.bot_rect, sub_self, sub_zero]

variable {m n P}

theorem cell_tensor (h : (m.onLeft P).Joint (n.onRight P))
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (m.tensor n P).cell (s ×ˢ t) = P.rect (m.cell s) (n.cell t) :=
  h.cell_prod hs ht

theorem measure_tensor (h : (m.onLeft P).Joint (n.onRight P)) :
    (m.tensor n P).measure = m.measure.prod n.measure := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [measure_apply _ (hs.prod ht), cell_tensor h hs ht, P.rk_rect_sub,
    m.measure_apply hs, n.measure_apply ht, ENNReal.ofReal_mul (sub_nonneg.mpr (rk_mono bot_le))]

theorem law_tensor (h : (m.onLeft P).Joint (n.onRight P)) :
    (m.tensor n P).law = m.law.prod n.law := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  simp only [law, measure_tensor h, Measure.smul_apply, smul_eq_mul]
  rw [← univ_prod_univ, Measure.prod_prod, Measure.prod_prod,
    ENNReal.mul_inv (.inr (measure_ne_top _ _)) (.inl (measure_ne_top _ _)), mul_mul_mul_comm]

end OAI.NumberTheory.Langlands.Meter
