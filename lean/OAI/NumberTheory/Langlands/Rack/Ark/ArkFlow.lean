module

public import OAI.NumberTheory.Langlands.Rack.Ark
public import OAI.NumberTheory.Langlands.BTWin.Window
public import OAI.NumberTheory.Langlands.Flow
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.GradingCutMap
import Mathlib.Tactic.Ring

/-!
# An Ark gives a flow between vertical windows

Equip the Ark with an origin as outer entry. The shift and gap
properties immediately give an average-rank map on windows and
`GradeSys.Flow`. Also, clips transfer as soon as the negative
calls at both thresholds match.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Rack.Ark

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
  {B : Shares} {η : ℝ} (T : Ark X B η)

theorem mono {x z : B → X} {y t : X}
    (hx : ∀ i, x i ≤ z i) (hy : y ≤ t) :
    T.map x y ≤ T.map z t := by
  rw [← gap_nonpos]
  apply (T.gap_le ..).trans
  simp only [gap_eq_zero.mpr (hx _), gap_eq_zero.mpr hy, Shares.avg_const, mul_zero,
    add_zero, le_refl]

theorem gap_outer (o : X) (x z : B → X) :
    gap (T.map x o) (T.map z o) ≤ η * B.avg (fun i => gap (x i) (z i)) := by
  simpa only [gap_self, mul_zero, add_zero] using T.gap_le x z o o

theorem shift_outer (o : X) (x : B → X) (a : ℝ) :
    T.map (fun i => shift (x i) a) o = shift (T.map x o) (η * a) := by
  simpa only [shift_zero, mul_zero, add_zero] using T.shifts x o a 0

theorem shift_const (o : X) (a : ℝ) :
    T.map (fun _ => shift o a) o = shift o (η * a) := by
  simpa only [T.const] using T.shift_outer o (fun _ => o) a

theorem map_inf {x y : B → X} {o : X}
    (h : gap (T.map y o) (T.map x o) = η * B.avg (fun i => gap (y i) (x i))) :
    T.map (fun i => x i ⊓ y i) o = T.map x o ⊓ T.map y o := by
  have h₁ : T.map (fun i => x i ⊓ y i) o ≤ T.map y o :=
    T.mono (fun _ => inf_le_right) le_rfl
  apply eq_of_le_of_rk_ge (le_inf (T.mono (fun _ => inf_le_left) le_rfl) h₁)
  have e := T.gap_outer o y (fun i => x i ⊓ y i)
  have g (a b : X) : gap b (a ⊓ b) = gap b a := by
    rw [gap, gap, inf_comm a, ← inf_assoc, inf_idem]
  simp only [g] at e
  rw [← h, gap, inf_eq_right.mpr h₁, gap, inf_comm, sub_le_sub_iff_left] at e
  exact e

theorem map_sup {x y : B → X} {o : X}
    (h : gap (T.map y o) (T.map x o) = η * B.avg (fun i => gap (y i) (x i))) :
    T.map (fun i => x i ⊔ y i) o = T.map x o ⊔ T.map y o := by
  have h₁ : T.map x o ≤ T.map (fun i => x i ⊔ y i) o :=
    T.mono (fun _ => le_sup_left) le_rfl
  symm
  apply eq_of_le_of_rk_ge (sup_le h₁ (T.mono (fun _ => le_sup_right) le_rfl))
  have e := T.gap_outer o (fun i => x i ⊔ y i) x
  have g (a b : X) : gap (a ⊔ b) a = gap b a := by
    rw [gap_eq, gap_eq, sup_eq_left.mpr le_sup_left, sup_comm]
  simp only [g] at e
  rw [← h, gap_eq, sup_eq_left.mpr h₁, gap_eq, sup_comm, sub_le_sub_iff_right] at e
  exact e

variable (o : X) {w v : PosReal}

theorem map_clip (h : (v : ℝ) = η * w) (x : B → X) (y : X) (hy : T.map x o = y)
    (hlo : gap o y = η * B.avg (fun i => gap o (x i)))
    (hhi : gap (shift o v) y = η * B.avg (fun i => gap (shift o w) (x i))) :
    T.map (fun i => (BTWin.clip o w (x i)).val.val) o = (BTWin.clip o v y).val.val := by
  have e : T.map (fun i => x i ⊓ shift o w) o = y ⊓ shift o v := by
    rw [T.map_inf, T.shift_const, ← h, hy]
    rwa [T.shift_const, ← h, hy]
  simp only [BTWin.val_val_clip]
  rw [T.map_sup, e, T.const]
  rw [e, T.const]
  have g (w : PosReal) (a : X) : gap o (a ⊓ shift o w) = gap o a := by
    rw [gap, gap, inf_comm a, ← inf_assoc, inf_eq_left.mpr (le_shift _ w.property.le)]
  simpa only [g] using hlo

private theorem pref_formula (w : PosReal) (t : ℝ) :
    (BTWin.pref o w (w * t)).val.val = shift o (w * max (min t 1) 0) := by
  have hm : Monotone (fun a : ℝ => shift o (w * a)) := fun _ _ h =>
    shift_mono_right _ (mul_le_mul_of_nonneg_left h w.property.le)
  simpa only [hm.map_inf, mul_one, mul_zero, shift_zero, BTWin.pref, BTWin.val_val_clip]
    using (hm.map_sup (t ⊓ 1) 0).symm

lemma avg_mul_left (c : ℝ) (f : B → ℝ) :
    B.avg (fun i => c * f i) = c * B.avg f := by
  rw [Shares.avg, Shares.avg, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

def win (h : (v : ℝ) = η * w) (u : B.Power (BTWin o w)) : BTWin o v :=
  ⟨⟨T.map (fun i => (u i).val.val.val) o, by
      exact (T.const o).ge.trans (T.mono (fun i => (u i).val.val.lower) le_rfl),
    by
      rw [h, ← T.shift_const]
      exact T.mono (fun i => (u i).val.val.upper) le_rfl⟩⟩

def winMono (h : (v : ℝ) = η * w) : RankMono (B.Power (BTWin o w)) (BTWin o v) where
  toFun := T.win o h
  monotone := fun _ _ le => BTWin.le_def.mpr (T.mono (fun i => le i) le_rfl)
  map_top := BTWin.ext (by
    change T.map (fun _ => shift o w) o = shift o v
    rw [T.shift_const, h])
  map_bot := BTWin.ext (T.const o)
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply x := by
    rw [one_mul, Shares.rk_power]
    apply mul_left_cancel₀ v.property.ne'
    rw [BTWin.len_eq]
    change rk (T.map (fun i => (x i).val.val.val) o) - rk o = _
    rw [T.rank, h, mul_assoc, ← avg_mul_left w.val]
    simp only [BTWin.len_eq, Shares.avg_sub, Shares.avg_const, T.total]
    ring

variable [RankCC X]

def flow (h : (v : ℝ) = η * w) : (BTWin.system o).Flow w v B where
  map := T.winMono o h
  scale := rfl
  total := T.total
  le := h.trans_le (mul_le_of_le_one_left w.property.le T.le)
  pref t := BTWin.ext (by
    change T.map (fun _ => (BTWin.pref o w (w * t)).val.val) o =
      (BTWin.pref o v (v * t)).val.val
    simp only [pref_formula, T.shift_const]
    rw [h, mul_assoc])
  const_le := by
    intro (x : BTWin o w)
    let y := T.win o h (B.vec fun _ => x)
    have e : y.val.val ≤ x.val.val :=
      (T.mono (fun _ => le_rfl) x.val.lower).trans_eq (T.const x.val.val)
    change y ≤ BTWin.layer _ _ x
    rw [BTWin.layer, neg_zero, shift_zero, ← BTWin.clip_val_val y]
    exact BTWin.monotone_clip _ _ e

theorem carries_clip (h : (v : ℝ) = η * w)
    (x : B → X) (y : X) (hy : T.map x o = y)
    (hlo : gap o y = η * B.avg (fun i => gap o (x i)))
    (hhi : gap (shift o v) y = η * B.avg (fun i => gap (shift o w) (x i))) :
    (T.flow o h).map (B.vec fun i => BTWin.clip o w (x i)) = BTWin.clip o v y :=
  BTWin.ext (T.map_clip o h x y hy hlo hhi)
