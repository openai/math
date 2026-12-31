module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Sail
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Tick

/-!
# A positive-envelope account
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open MeasureTheory.Langlands

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open _root_.MeasureTheory
variable (x : L.Cut X i) (w : NNReal)

/-- Integral reference. -/
abbrev quota : ℝ := w*(X.mass*rk x) - X.mass*L.wear x

/-- Pointwise reference. -/
abbrev basis (t : ℝ) := w * (1 - rk (L.answer x t)) - L.wear x

theorem tick_basis :
    AddsTo (ticks X.mass) (L.basis x w) (L.quota x w) :=
  ((L.tick_answer x).const_mul _).sub (tick_const X.mass_nonneg _)

variable {f : ℝ → ℝ} {v ε : ℝ}

/-- If offset rent fits pointwise, then its integral fits over quota. -/
theorem rent {z} (hz : z ≤ L.drape x w) (hf : AddsTo (ticks X.mass) f v)
    (h : ∀ t, L.basis x w t + f t ≤ gap z (L.sail x w t)) :
    ↑(L.quota x w + v : ℝ) ≤ L.tax X z := by
  have ha : Antitone (fun t => gap z (L.sail x w t)) :=
    fun _ _ le => gap_anti_right (vane_mono _ _ _ _ le) z
  have hi : Integrable (fun t => gap z (L.sail x w t)) (ticks X.mass) :=
    ha.intervalIntegrable.1
  exact le_trans
    (EReal.coe_le_coe_iff.mpr (((L.tick_basis x w).add hf).mono (.of_integrable hi) h))
    (vane_integral _ _ _ _ X.mass_nonneg hz)

/-- Excess corank. -/
def surplus (t : ℝ) := w * rk (L.answer x t) - rk (L.sail x w t)

theorem integrable_surplus : Integrable (L.surplus x w) (ticks X.mass) := by
  have h : Monotone (fun t => rk (L.answer x t)) :=
    fun _ _ le => rk_mono (L.mono_answer x le)
  have g : Monotone (fun t => rk (L.sail x w t)) :=
    fun _ _ le => rk_mono (vane_mono _ _ _ _ le)
  exact ((show Integrable _ (ticks X.mass) from h.intervalIntegrable.1).const_mul _).sub
    g.intervalIntegrable.1

theorem surplus_ge (hw : 0 < (w:ℝ)) (t : ℝ) :
    w * rk (L.answer x t) - rk ((L.r X.side.flip).sec w (L.answer x t)) ≤
      L.surplus x w t :=
  sub_le_sub_left (rk_mono (L.sail_cover x w hw t)) _

theorem surplus_nonneg (t : ℝ) : 0 ≤ L.surplus x w t := by
  rcases (show 0 ≤ (w:ℝ) from w.prop).eq_or_lt with h|h
  · have k : rk (L.sail x w t) ≤ 0 := by
      calc rk (L.sail x w t) ≤ rk (⊤ : (duo T).pred _) := rk_mono le_top
           _ = 0 := by rw [WireSys.rk_top,mass_ink,← h]
    rw [surplus,← h,zero_mul]
    exact sub_nonneg.mpr k
  exact le_trans (sub_nonneg.mpr (sec_upper _ _)) (L.surplus_ge x w h t)

theorem surplus_cap (hx : X.Regular) (he : L.base.fuel x ≤ ε) (hw : X.otherMass < w) :
    ∫ t, L.surplus x w t ∂(ticks X.mass) ≤ ε := by
  have k : ∀ t, L.basis x w t + L.surplus x w t ≤ gap (L.drape x w) (L.sail x w t) := by
    intro t
    rw [basis,surplus,gap,inf_eq_right.mpr (L.sail_le x w t),L.rk_drape x w hw.le]
    exact le_of_eq (by ring)
  have l := L.rent x w le_rfl (.of_integrable (L.integrable_surplus x w)) k
  have a : L.tax X (L.drape x w) ≤ ↑(ε + L.quota x w : ℝ) := L.tax_le x w hx hw he
  have lt := EReal.coe_le_coe_iff.mp (l.trans a)
  linarith only [lt]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
