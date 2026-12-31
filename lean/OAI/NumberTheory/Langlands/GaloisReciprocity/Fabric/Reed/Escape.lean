module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Win
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PairCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Escape
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Witness

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampGamma

/-!
# Positive containment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.Ambient] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

def bid (i : Bool) (t : ℝ) (p : (duo T).pred X) : EReal :=
  T.d i p + ↑(t * rk p : ℝ)

/-- Winning internally against all smaller cuts. -/
def Strong (i : Bool) (t : ℝ) (p : (duo T).pred X) : Prop :=
  ∀ q ≤ p, bid i t q ≤ bid i t p

variable [r.e.Valid] [ActiveAPI] [B.Valid] [T.Valid]

theorem bid_e [r.M.R.Coherent] (t : ℝ) (p : (duo T).pred X) :
    bid r.y t p = (r.M.bundle X).degree.reward t (r.M.cut p) := by
  rw [Degree.reward, r.rk_pred, Arith.Bundle.degree_apply, bid, ← r.e.d_cut]
  rfl

theorem bid_pair [r.M.R.Coherent] {U} (t : ℝ) (p : (duo T).pred (U ⊗ₒ X)) :
    ((r.M.bundle U).tensor (r.M.bundle X)).degree.reward t (r.e.cut₂ p) =
      bid r.y t p := by
  rw [Degree.reward, r.e.rk_cut₂, Arith.Bundle.degree_apply, bid, ← r.e.d_cut₂]
  rfl

variable [r.M.R.IsDense] [r.M.R.FormComplete] [r.M.R.Compatible]

theorem escape {x : r.Pan X} (hx : x.Bound)
    {U} {k : (duo T).pred U} (hk : (T.const r.y).mem k)
    {t u : ℝ} {d : (duo T).pred X} (hd : r.Win x t d)
    {z : (duo T).pred (U ⊗ₒ X)} (hz : Strong r.y u z) :
    (t-u)*gap z ((duo T).ten.lcyl U d ⊔ (duo T).ten.cyl X k) ≤
      (r.M.cagePan k x).cost (r.M.cut z) := by
  let y := (duo T).ten.lcyl U d ⊔ (duo T).ten.cyl X k
  have box : (r.M.cut k).boxPlus (r.M.cut d) = r.e.cut₂ y := by
    unfold y
    rw [sup_comm, r.e.cut₂_sup, r.e.cut₂_cyl, r.e.cut₂_lcyl]
    rfl
  rw [r.cost_pair hx, ← r.e.gap_cut₂, ← box]
  refine Arith.Bundle.Panel.escape (A := r.M.bundle U) (r.e.neutral_bundle _) hx
    ((r.e.clear_iff _).mpr hk) hd ?_ ?_
  · rw [r.bid_pair]
    have h := hz ⊥ bot_le
    rw [← r.bid_pair u ⊥, r.e.cut₂_bot, Degree.reward_bot] at h
    exact ((show (⊥ : EReal) < 0 by simp).trans_le h).ne'
  · rw [box, ← r.e.cut₂_inf, r.bid_pair, r.bid_pair]
    exact hz _ inf_le_left

open Filter Topology

variable [A.Valid] {s : Reed A} [s.Leak r] [(drain A).NeBot]
  [SecondCountableTopology T.K] [GammaAPI] [LevelSourceAPI]

theorem positive_inside (ne : s.y ≠ r.y) {p q G} {x : r.Pan X} {y : s.Pan X}
    (h : r.Paired s q G p x y)
    {w : NNReal} (hw : 0 < (w : ℝ))
    {t u : ℝ} (hu : u < t) {d} (hd : r.Win x t d)
    {z} (hz : Strong r.y u z) (le : z ≤ s.stamp w y)
    (c : (T.const s.y).mem z) :
    z ≤ s.sec w d := by
  refine (A.gammaLaws s.y w.prop).le_of_leak c ?_
  intro ε hε
  refine Frequently.filter_mono (Eventually.frequently ?_) (drain_le_thin A)
  have i := Leak.dry h.symm w hw
  have m := sub_pos.mpr hu
  filter_upwards [pos A, i.eventually_lt_const (mul_pos m hε)] with f hf l
  have upper :
      (t-u)*gap z (A.hatch s.y w.prop d f) ≤ s.loss r w f y x :=
    (r.escape h.fits.bound (k := s.gauze w f) (A.kernel_const ne w.prop f) hd hz).trans
      ((r.M.cagePan_bound h.fits.bound _).monotone_cost (r.e.cut_le_cut.mpr le))
  rw [div_lt_iff₀ hf, mul_assoc, mul_comm ε] at l
  exact (mul_lt_mul_iff_right₀ m).mp (lt_of_le_of_lt upper l)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
