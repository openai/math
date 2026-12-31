module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.RegWeave
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Side.Compare
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Passive anchoring through priced readouts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {F : Surface K S} {X : Shape K} {i : Alphabet} {w : ℝ}

open Filter _root_.Topology

theorem opposite_price {D : SideDeck k b F X.side.flip}
    (h : D.Good) (hF : F.SlotLaw) (hX : X.Regular)
    (hw : (X.side.flip.form X.thick).mass < w) (x : (F.slot X).Cut i) :
    k.ht _ _ (D.read x w) =
      (F.fee X).bill x + ↑((w - X.otherMass) * F.len x : ℝ) := by
  rw [h.ht_read hX hw, Side.flip_flip, ← hF.len_eq,
    Surface.xi, sub_mul, sub_eq_neg_add, EReal.coe_add, EReal.coe_neg, ← add_assoc]
  rfl

private theorem read_dist {s} {D : SideDeck k b F s}
    (h : D.Good) (hF : F.SlotLaw) (hw : (s.form X.thick).mass < w) :
    ∃ C, ∀ ⦃i⦄ (x y : (F.slot X).Cut i),
      rdist (D.read x w) (D.read y w) ≤ C * rdist x y := by
  obtain ⟨C, _, hc⟩ := s.mass_comp_sub X.side X.thick
  refine ⟨C * X.mass, fun i x y ↦ ?_⟩
  rw [rdist_eq, rdist_eq, ← h.read_sup_apply, ← h.read_inf_apply,
    h.rk_read hw, h.rk_read hw, mul_assoc, mul_sub, ← Surface.len,
    ← Surface.len, hF.len_eq, hF.len_eq]
  exact hc _ _ (hF.occ_mono inf_le_sup) (hF.occ_le _)

variable [R.Ambient]

private theorem ht_lsc (i : Alphabet) (X : k.Ecut (b.r.tile i) w)
    {j : ℕ → Alphabet} (p : ∀ n, Port i (j n)) (Y : ∀ n, k.Ecut (b.r.tile (j n)) w)
    {c : EReal}
    (h : Tendsto (fun n =>
      rdist (Y n).ofDual (b.r.weave _ (p n) X.ofDual)) atTop (𝓝 0))
    (hc : Tendsto (fun n => k.ht _ _ (Y n)) atTop (𝓝 c)) :
    k.ht _ _ X ≤ c := by
  apply EReal.neg_le_neg_iff.mp
  unfold Seat.ht at *
  rw [neg_neg]
  let M a := (k.ET (b.r.tile a) w).degree
  refine ge_of_tendsto ((M i).tendsto_reg X.ofDual) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have ha := (h.const_mul t).const_add ((M i).reg t X.ofDual)
  rw [mul_zero, add_zero] at ha
  refine le_of_tendsto_of_tendsto' hc.neg (EReal.tendsto_coe.mpr ha) fun n => ?_
  rw [neg_neg]
  refine le_trans ((M _).le_reg_add ht (b.r.weave _ (p n) X.ofDual) (Y n).ofDual) ?_
  exact EReal.coe_le_coe (add_le_add_left (reg_weave _ _ _ _ ht) _)

theorem anchored {D : SideDeck k b F X.side.flip}
    (h : D.Good) (hF : F.SlotLaw) (hX : X.Regular) :
    (F.slot X).toRack.Anchored (fun _ x => (F.fee X).bill x) := by
  intro x i y c hd hc
  dsimp only at hc ⊢
  have hk : Tendsto (fun n => rk (y n)) atTop (𝓝 (rk x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hd
    rw [Real.norm_eq_abs]
    simpa only [Rack.rk_push] using
      abs_rk_sub_le_rdist (y n) ((F.slot X).push (.bare _) x)
  obtain ⟨w, hw⟩ := exists_gt (X.side.flip.form X.thick).mass
  rw [← EReal.add_sub_cancel_right (a := (F.fee X).bill x)
    (b := (w - X.otherMass) * F.len x),
    EReal.sub_le_iff_le_add (by simp [-EReal.coe_mul]) (by simp [-EReal.coe_mul]),
    ← opposite_price h hF hX hw]
  refine ht_lsc _ _ (fun n => .bare _) (fun n => D.read (y n) w) ?_ ?_
  · obtain ⟨C, hC⟩ := read_dist h hF hw
    have hdc := hd.const_mul C
    rw [mul_zero] at hdc
    refine squeeze_zero (fun _ => rdist_nonneg ..) (fun n => ?_) hdc
    rw [← rdist_toDual]
    have g := hC (y n) ((F.slot X).push (.bare _) x)
    rw [h.read_push] at g
    exact g
  · simp_rw [opposite_price h hF hX hw]
    exact (EReal.continuousAt_add (by simp [-EReal.coe_mul]) (by simp [-EReal.coe_mul])).tendsto.comp
      (hc.prodMk_nhds (EReal.tendsto_coe.mpr ((hk.const_mul X.mass).const_mul _)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
