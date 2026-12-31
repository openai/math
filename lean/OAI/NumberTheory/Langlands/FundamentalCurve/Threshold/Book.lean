module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Round.Area
import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Round.Error
import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Bellman

/-!
# Threshold cell cost inequality for continuous fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
open MeasureTheory Set Filter _root_.Topology Meter WireSys
open scoped Ac

variable {C : Ac} [Tensor C]

structure Book (S : WireSys C) (X : C) where
  Rep : C → Type*
  L : S.pred X → ℝ
  fee {Y} : Rep Y → S.pred (X ⊗ₒ Y) → ℝ
  lip : ∀ x y, L x - L y ≤ dist x y
  fee_lip {Y} (e : Rep Y) : ∀ x y, fee e x - fee e y ≤ dist x y
  cyl {Y} (e : Rep Y) (x) : fee e (S.ten.cyl Y x) = L x * S.mass Y
  dbl {Y} : Rep Y → Rep (Y ⊗ₒ Y)
  polar {Y} (e : Rep Y) (x) :
    let a := S.ten.cyl12 Y x
    let b := S.ten.cyl13 Y x
    fee (dbl e) (a ⊓ b) + fee (dbl e) (a ⊔ b) ≤ 2 * fee e x * S.mass Y

namespace Book
variable {S T : WireSys C} [T.Independent]
  {X Y : C} {G : Type*} [MeasurableSpace G]

structure State (B : Book S X) (f : S.Emb T) (u : T.Label X G) where
  Y : C
  r : Round f u Y
  e : B.Rep Y

variable {f : S.Emb T} {u : T.Label X G} {B : Book S X}
  (hc : f.range.AttainClosed) (s : State B f u)

private def lo : State B f u := ⟨_, s.r.lo, B.dbl s.e⟩
private def hi : State B f u := ⟨_, s.r.hi, B.dbl s.e⟩
private def price := B.fee s.e s.r.cut / S.mass s.Y
private def D := s.r.area hc B.L - price s

private lemma D_pair : 2 * D hc s ≤ D hc (lo s) + D hc (hi s) := by
  have hp : price (lo s) + price (hi s) ≤ 2 * price s := by
    dsimp only [price, lo, hi]
    rw [mass_tensor, ← add_div, div_mul_eq_div_div_swap, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ s.r.pos.le
    rw [div_le_iff₀ s.r.pos]
    exact B.polar s.e s.r.cut
  unfold D
  rw [sub_add_sub_comm]
  dsimp only [lo, hi]
  rw [s.r.area_update hc B.L B.lip, mul_sub]
  exact sub_le_sub_left hp _

private lemma D_bound : D hc s ≤ 2 * (s.r.mean - (lo s).r.mean) := by
  dsimp only [lo]
  have : D hc s =
      ∫ b in Icc (0 : ℝ) 1, B.L (s.r.cell hc b) - price s := by
    rw [integral_sub (s.r.int_fee hc B.L B.lip) (integrable_const _), setIntegral_const]
    simp [D, Round.area]
  rw [this, ← s.r.integral_err hc]
  refine integral_mono ((s.r.int_fee hc B.L B.lip).sub (integrable_const _)) (s.r.int_err hc)
    (fun b ↦ ?_)
  dsimp only [Round.err, price]
  rw [le_div_iff₀ s.r.pos, sub_mul, div_mul_cancel₀ _ s.r.pos.ne', ← B.cyl s.e]
  exact B.fee_lip _ _ _

theorem threshold (r : Round f u Y) (e : B.Rep Y) :
    r.area hc B.L ≤ B.fee e r.cut / S.mass Y :=
  sub_nonpos.mp (bellman (α := State B f u) lo hi (fun s ↦ s.r.mean) (D hc)
    _ (fun s ↦ s.r.mean_bounds) (fun s ↦ s.r.mean_add) (D_pair hc) (D_bound hc) ⟨Y, r, e⟩)

end Book

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
