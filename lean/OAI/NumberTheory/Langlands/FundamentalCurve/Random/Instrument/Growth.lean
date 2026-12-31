module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Basic

/-!
# Rank growth from reads
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter Topology
open scoped RankMetric

namespace Instrument
variable {T L H : Type} [CompleteLattice L] (I : Instrument T L H)

/-- Gain in mass over sections through a fixed cut. -/
def defect (h : H) (Y : T → L) (a : L) : ℝ :=
  I.mass h Y - I.mass h (fun x => Y x ⊓ a)

def balance [Ranked L] (h : H) (Y : T → L) (a : L) : ℝ :=
  I.mass h Y - I.wt h * rk a

end Instrument

namespace Instrument.Good

variable {T L H : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L]
  {I : Instrument T L H} (good : I.Good)
variable {h k : H} {x : T} {a : L} {Y Z : T → L}
include good

private theorem climbs {h : H} {f : H → ℝ}
    (step : ∀ {h k x}, I.Step h k x → f h ≤ f k)
    (hwt : I.wt h < I.wt k) :
    f h ≤ f k := by
  by_cases e : I.wt k = I.wt h + 1
  · obtain ⟨x, hx⟩ := good.step_one e
    exact step hx
  obtain ⟨g, hg⟩ := good.exists_succ h 0
  have hw := hg.wt
  exact (step hg).trans (climbs step (show I.wt g < I.wt k by omega))
termination_by (I.wt k - I.wt h).toNat

theorem defect_mono (h) (hle : Y ≤ Z) (a) :
    I.defect h Y a ≤ I.defect h Z a := by
  let Q (x) := Z x ⊓ a
  have e : Y ⊓ Q = (fun x => Y x ⊓ a) := by
    funext x
    exact (inf_assoc ..).symm.trans (by rw [inf_eq_left.mpr (hle x)])
  have s := good.mass_super h Y Q
  rw [e] at s
  have le : Y ⊔ Q ≤ Z := sup_le hle (fun _ => inf_le_left)
  change I.mass h Y - _ ≤ I.mass h Z - I.mass h Q
  linarith [good.mass_mono h le]

variable [CutOK L]

theorem mass_grows (hwt : I.wt h < I.wt k) (Y) :
    I.mass h Y ≤ I.mass k Y :=
  good.climbs (f := fun h => I.mass h Y) (fun e => good.mass_up e Y) hwt

variable [Infinite T]

theorem balance_anti (hwt : I.wt h < I.wt k)
    (hle : ∀ y, Y y ≤ a) :
    I.balance k Y a ≤ I.balance h Y a := by
  rw [← neg_le_neg_iff]
  refine good.climbs (f := fun k => - I.balance k Y a) ?_ hwt
  intro h k x e
  rw [neg_le_neg_iff, balance, balance, e.wt]
  push_cast
  linarith [good.mass_up_le e hle]

theorem mass_growth (hwt : I.wt h < I.wt k)
    (hle : ∀ y, Y y ≤ a) :
    I.mass k Y ≤ I.mass h Y + (I.wt k - I.wt h : ℝ) * rk a := by
  have := good.balance_anti hwt hle
  unfold balance at this
  linarith

theorem defect_step (e : I.Step h k x) (Y) (a) :
    I.defect h Y a + gap (I.read k Y x) a ≤ I.defect k Y a := by
  apply (add_le_add (good.defect_mono h (le_set (x:=x) le_rfl le_top) a) le_rfl).trans
  let Q (y) := Y y ⊓ a
  unfold defect
  have f : (fun y => set Y x ⊤ y ⊓ a) = set Q x a := by
    funext y
    by_cases y = x <;> simp [*, Q]
  rw [f, good.increment e Y, good.increment e Q,
    good.release h (show ∀ y, Q y ≤ a from fun _ => inf_le_right)]
  have v : I.read k Q x ≤ I.read k Y x ⊓ a :=
    le_inf (good.read_mono k (show Q ≤ Y from fun _ => inf_le_left) x)
      ((good.read_le k Q x).trans inf_le_right)
  unfold gap
  linarith [rk_mono v]

theorem defect_growth {k : H} (hwt : I.wt h < I.wt k) (Y x a) :
    I.defect h Y a + (I.wt k - I.wt h - 1 : ℝ) * gap (I.read h Y x) a ≤
      I.defect k Y a := by
  by_cases e : I.wt k = I.wt h + 1
  · obtain ⟨z, hz⟩ := good.step_one e
    rw [e, Int.cast_add, Int.cast_one, add_sub_cancel_left, sub_self, zero_mul, add_zero]
    exact (le_add_of_nonneg_right (gap_nonneg ..)).trans (good.defect_step hz Y a)
  obtain ⟨g, hg⟩ := good.exists_pred k x
  have hw := hg.wt
  apply le_trans _ (good.defect_step hg Y a)
  have cmp := good.read_compare (show I.wt h + 2 ≤ I.wt k by omega) Y x
  have ih := defect_growth (show I.wt h < I.wt g by omega) Y x a
  rw [hw]
  push_cast
  linarith [gap_mono_left cmp a]
termination_by (I.wt k - I.wt h).toNat

theorem balance_growth {h : H} (hwt : I.wt h < I.wt k) (hle : ∀ y, Y y ≤ a)
    (hx : Y x = a) :
    I.balance k Y a + (I.wt k - I.wt h - 2 : ℝ) * gap a (I.read k Y x) ≤
      I.balance h Y a := by
  by_cases e : I.wt k ≤ I.wt h + 2
  · have e' : (I.wt k - I.wt h - 2 : ℝ) ≤ 0 := by
      exact_mod_cast (show I.wt k - I.wt h - 2 ≤ 0 by omega)
    exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg e' (gap_nonneg ..))).trans (good.balance_anti hwt hle)
  obtain ⟨g, hg⟩ := good.exists_succ h x
  have w := hg.wt
  have q := rk_mono (good.read_compare (show I.wt g + 2 ≤ I.wt k by omega) Y x)
  have ih := balance_growth (show I.wt g < I.wt k by omega) hle hx
  have r : set Y x a = Y := by rw [← hx, set_self]
  have p : gap a (I.read k Y x) = rk a - rk (I.read k Y x) := by
    rw [gap, inf_eq_right.mpr ((good.read_le _ _ _).trans (hle x))]
  unfold balance at ih ⊢
  rw [good.increment hg Y, good.release h hle x, r, w, p] at ih
  push_cast at ih
  rw [p]
  linarith
termination_by (I.wt k - I.wt h).toNat

end Instrument.Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Random
