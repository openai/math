module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Cloak
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Dom
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Rent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampMap
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.LiningCost

/-!
# Cloak bounds and symmetry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open _root_.MeasureTheory

variable (x : L.Cut X i) (w : NNReal)

theorem cloak_mean (hx : X.Regular) (hw : X.otherMass < w)
    {ε : ℝ} (he : L.base.fuel x ≤ ε) :
    (L.cloak x w).mean ≤ w * (L.flash x).mean + ε := by
  rw [add_comm,← sub_le_iff_le_add]
  have h := (tick_mean (L.cloak_range x w)).sub
    ((tick_mean (L.flash_range x)).const_mul (w:ℝ))
  apply le_trans _ (L.surplus_cap x w hx he hw)
  apply h.mono_ae (.of_integrable (L.integrable_surplus x w))
  have ae : ∀ᵐ t ∂(ticks X.mass), t ≤ X.mass :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.2)
  filter_upwards [ae] with t ht
  rw [(L.cloak_marked x w ht).rank,surplus,answer,rk_raw]
  exact le_of_eq (by ring)

theorem cloak_coat (hw : 0 < (w:ℝ)) :
    Dom (L.coat X.side.flip w) (L.flash x) (L.cloak x w) := by
  intro t
  rcases le_or_gt t X.mass with ht | ht
  · exact ((L.coat_marked _ w _).le (L.cloak_marked x w ht)).mpr (L.sail_cover x w hw t)
  rw [(L.flash_range x).ge_eq_bot ht, coat_bot]
  exact bot_le

omit [Kit] [B.Valid] [House T] [Loft A] [c.Valid] [Braced b] in
theorem skinRad_bot (p) (v : NNReal) :
    (c.seat A).rad (b.r.tile i) p v w ⊥ = ⊥ :=
  (c.seat A).radixG _ p v w |>.pull_top

theorem cloak_rad (p) {v : NNReal} (h : v ≤ w) :
    Dom ((c.seat A).rad _ p v w) (L.cloak x w) (L.cloak x v) := by
  intro t
  rcases le_or_gt t X.mass with ht | ht
  · exact (((L.cloak_marked x w ht).rad p v).le (L.cloak_marked x v ht)).mpr
      (vane_rad _ _ (L.fits _ _).woven h p t)
  rw [(L.cloak_range x w).ge_eq_bot ht,skinRad_bot]
  exact bot_le

theorem drape_gate (g : i.Gate i) (hg : (L.base.slot X).push g.port x = x) :
    (duo T).map (A.tapeWire w ◁ₐ (b.name g).hom) (L.drape x w) = L.drape x w := by
  have eq := L.facet_gate X.side.flip g x
  rw [hg] at eq
  unfold drape dye
  rw [← stamp_iso _ w (b.name g) (L.fits _ x).woven, ← eq]

theorem cloak_gate (g : i.Gate i) (hg : (L.base.slot X).push g.port x = x) :
    Fixes (twist c A b w g) (L.cloak x w) := by
  intro t
  rcases le_or_gt t X.mass with ht | ht
  · have a := L.cloak_marked x w ht
    apply ((a.twist_marked g).eq a).mpr
    exact eq_of_le_of_rk_ge (map_veil _ _ (L.drape_gate x w g hg).le _)
      ((duo T).rk_map_hom ((tLeft _).iso (b.name g)) _).ge
  rw [(L.cloak_range x w).ge_eq_bot ht, map_bot]

omit [House T] [c.Valid] [Braced b] in
theorem skin_neutral (i : Alphabet) : ((c.seat A).ET (b.r.tile i) w).Neutral :=
  B.R.neutral_ofN (A.tapeWire w ⊗ₒ b.spark i)

open OrderDual in
theorem cloak_cost (hx : X.Regular) (hw : X.otherMass < w)
    {ε : ℝ} (he : L.base.fuel x ≤ ε) (t : ℝ) :
    (c.seat A).ht _ w ((L.cloak x w).ge t) ≤ ↑(ε + w * X.mass : ℝ) := by
  apply le_trans _ (L.tax_simple x w hx hw he)
  have h : 0 ≤ L.tax X (L.drape x w) := EReal.neg_nonneg.mpr (T.d_nonpos ..)
  rcases le_or_gt t 0 with ht | ht
  · rwa [(L.cloak_range x w).ge_eq_top ht,Seat.ht,ofDual_top,Arith.Bundle.d_bot,neg_zero]
  rcases le_or_gt t X.mass with hm | hm
  · apply le_trans (L.cloak_marked x w hm).height.le
    rw [swap_x]
    exact L.tax_sail x w ht.le
  rwa [(L.cloak_range x w).ge_eq_bot hm,Seat.ht,ofDual_bot,
    neutral_d_top (skin_neutral (c := c) (A := A) (b := b) w i),neg_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
