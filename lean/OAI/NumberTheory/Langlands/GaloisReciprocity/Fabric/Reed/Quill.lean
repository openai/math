module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Nib
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampGamma
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampAction
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Axis
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.LensRead

/-!
# Ink on a panel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

variable (c : Backdrop T)

def load (w : NNReal) (x : r.Pan X) : Vial A w X :=
  off T r.x (r.stamp w x)

def quill (x : r.Pan X) : (c.seat A).Ink (B.R.ofN X) := fun w =>
  if h : 0 ≤ w then nib c A (r.load ⟨w,h⟩ x) else ⊥

theorem quill_nonneg (x : r.Pan X) (w : NNReal) :
    r.quill c x w = nib c A (r.load w x) :=
  dite_eq_left w.coe_nonneg

@[elab_as_elim]
theorem real_cases {motive : ℝ → Prop} (x : ℝ)
    (nonneg : ∀ w : NNReal, motive w)
    (neg : ∀ x : ℝ, x < 0 → motive x) : motive x :=
  (le_or_gt 0 x).elim (fun h => nonneg ⟨x,h⟩) (neg x)

theorem quill_neg (x : r.Pan X) {w} (h : w < 0) :
    r.quill c x w = ⊥ := dite_eq_right (not_le_of_gt h)

open Topology Filter
variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [T.ProductLaws] [r.M.R.IsDense] [r.M.R.FormComplete] [r.Stamped]
  {x y : r.Pan X} {p : Profile T.K}

theorem axis_load (w : NNReal) (hx : r.Woven x) :
    T.axis r.x (r.load w x) = r.stamp w x :=
  axis_off T r.ne (r.stamp_const w hx)

theorem quill_anti (hx : r.Woven x) (hy : r.Woven y) (h : x ≤ y) :
    r.quill c y ≤ r.quill c x := by
  intro w
  induction w using real_cases with
  | neg _ hn => simp [quill_neg _ _ _ hn]
  | nonneg w =>
    simp only [quill_nonneg]
    rw [nib_le, ← gap_eq_zero, ← (T.axis r.x).gap_app, gap_eq_zero, r.axis_load _ hx, r.axis_load _ hy]
    exact r.stamp_mono _ hx hy h

theorem gap_quill (w : NNReal) (hx : r.Woven x) (hy : r.Woven y) :
    gap (r.quill c x w) (r.quill c y w) = gap (r.stamp w y) (r.stamp w x) := by
  rw [quill_nonneg, quill_nonneg, gap_nib, ← (T.axis r.x).gap_app,
    r.axis_load _ hy, r.axis_load _ hx]

theorem quill_inf (hx : r.Woven x) (hy : r.Woven y) :
    r.quill c (x ⊓ y) = r.quill c x ⊔ r.quill c y := by
  funext w
  rw [Pi.sup_apply]
  induction w using real_cases with
  | neg _ hn => simp [quill_neg _ _ _ hn]
  | nonneg w =>
    simp only [quill_nonneg]
    rw [← nib_inf]
    congr 1
    apply (T.axis r.x).injective
    rw [RawPP.Hom.app_inf, r.axis_load _ (hx.inf hy), r.axis_load _ hx,
      r.axis_load _ hy, r.stamped.inf _ hx hy]

variable {w : NNReal}

theorem quill_sup (h : p.mass ≤ w) (hx : r.Fits p x) (hy : r.Fits p y) :
    r.quill c (x ⊔ y) w = r.quill c x w ⊓ r.quill c y w := by
  simp only [quill_nonneg]
  rw [← nib_sup]
  congr 1
  apply (T.axis r.x).injective
  rw [RawPP.Hom.app_sup, r.axis_load _ (hx.woven.sup hy.woven), r.axis_load _ hx.woven,
    r.axis_load _ hy.woven, r.stamp_sup h hx hy]

theorem quill_top (X) : r.quill c (⊤ : r.Pan X) = ⊥ := by
  funext w
  rw [Pi.bot_apply]
  induction w using real_cases with
  | neg _ hn => exact r.quill_neg c _ hn
  | nonneg w =>
    have e : r.load w (⊤ : r.Pan X) = ⊤ := by
      apply (T.axis r.x).injective
      rw [r.axis_load _ (r.woven_top _), stamp_top, RawPP.Hom.app_top]
    rw [quill_nonneg, e, nib_top]

theorem rk_quill (h : p.mass ≤ w) (hx : r.Fits p x) :
    rk (r.quill c x w) = x.colen := by
  have e := r.gap_quill c w hx.woven (r.woven_top _)
  rw [quill_top, Pi.bot_apply, r.gap_stamp h (r.fits_top ..) hx,
    ← Arith.Bundle.Panel.colen_eq, gap, inf_bot_eq] at e
  have z : rk (⊥ : (c.seat A).Ecut (B.R.ofN X) w) = 0 := by
    change rk (OrderDual.toDual (⊤ : ((c.seat A).ET (B.R.ofN X) w).Cut)) = _
    rw [rk_toDual, Ranked.dualOffset_eq, add_sub_cancel_right]
    exact Sb.rk_bot _
  rwa [z, sub_zero] at e

theorem rad_quill (hx : r.Woven x) (l : Nat.Primes) {u : NNReal} (h : w ≤ u) :
    (c.seat A).rad (B.R.ofN X) l w u (r.quill c x u) = r.quill c x w := by
  rw [quill_nonneg, quill_nonneg, rad_nib]
  congr 1
  apply (T.axis r.x).injective
  rw [RawPP.Hom.app_pre, r.axis_load _ hx, r.axis_load _ hx, r.stamped.rad h l hx]

theorem dist_quill (hx : r.Woven x) (hy : r.Woven y) (w : ℝ) :
    dist (r.quill c x w) (r.quill c y w) ≤ dist x y := by
  induction w using real_cases with
  | neg _ hn => rw [quill_neg _ _ _ hn, quill_neg _ _ _ hn, dist_self]; exact dist_nonneg
  | nonneg w =>
    rw [quill_nonneg, quill_nonneg, dist_nib,
      ← (T.axis r.x).dist_app, r.axis_load _ hx, r.axis_load _ hy]
    exact r.dist_stamp_le _ hx hy

theorem tendsto_quill {a : ℕ → r.Pan X} (l : Tendsto a atTop (𝓝 x)) (hx : r.Woven x)
    (ha : ∀ n, r.Woven (a n)) (w : ℝ) :
    Tendsto (fun n => r.quill c (a n) w) atTop (𝓝 (r.quill c x w)) := by
  rw [tendsto_iff_dist_tendsto_zero] at l ⊢
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => r.dist_quill c (ha n) hx w) l

variable [LevelSourceAPI] [LengthComplete B.R.G]

theorem quill_slot (p : Profile c.sky.G) (w : NNReal) (X) :
    r.quill c (r.slot (inflate c.q p) X) w = (c.seat A).slot (B.R.ofN X) w p := by
  rw [quill_nonneg, ← nib_tint]
  congr 1
  apply (T.axis r.x).injective
  rw [r.axis_load _ (r.woven_slot _ X), stamp_slot, axis_tint]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
