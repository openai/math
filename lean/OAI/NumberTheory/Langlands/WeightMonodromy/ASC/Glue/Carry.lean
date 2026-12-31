module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Response
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Grid.Staircase
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps
import OAI.Topology.Langlands.LatticeFiniteLimit

/-!
# Peeling staircases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open Topology.Langlands

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped _root_.Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}

section
variable {C : R.Bundle} {d e : ℝ} {H : Profile K.G} (r : P.Rules d e)
  {y : k.Ecut C e}
include r

theorem carries_bot : P.Carries d e H ⊥ y := by
  have h := r.static H C ⊤
  simp [Seat.st] at h
  exact r.mono h le_rfl bot_le

open scoped RankMetric in
theorem carries_iSup [Ambient R] {ι : Type*} {x : ι → k.Ecut C d}
    (h : ∀ i, P.Carries d e H (x i) y) : P.Carries d e H (⨆ i, x i) y := by
  apply r.approx
  intro ε hε
  have ht := (continuous_gap.tendsto (_, _)).comp
    ((tendsto_const_nhds (x := ⨆ i, x i)).prodMk_nhds (tendsto_finset_sup x))
  rw [gap_self] at ht
  obtain ⟨s, hs⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨s.sup x, ?_, le_of_lt hs⟩
  clear hs
  classical
  induction s using Finset.induction with
  | empty => exact carries_bot r
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    simpa only [sup_idem] using r.sup (h i) ih
end

/-- Staircase with change of depth scale. -/
def rows (F : Surface K S) (X : Shape K) (d : S.Flag A) (f : ℝ → ℝ) : (F.slot X).Cut A :=
  ⨆ t, F.early X (f t) ⊓ (F.slot X).st (d.ge t)

namespace Stage

variable (g : Stage P D) {ι : Type} [Fintype ι]
include g

theorem read_rows (T : Twist b A) [Ambient R]
    {Y : ι → Shape K} (p : X.Partition Y) (d : ι → S.Flag A) (f : ℝ → ℝ)
    (x : (F.slot X).Cut A) (hx : ∀ i, (F.proj p i).cut x = rows F (Y i) (d i) f)
    {w : ℝ} (hw : X.thick.mass < w) :
    D.read x w = ⨆ i, ⨆ t, k.draw T.bundle ((Y i).head (f t)).thick
      (toDual (b.trait ((d i).ge t))) w := by
  have e := g.slot.sup_into_proj p x
  simp only [hx, Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos] at e
  rw [← e, g.deck.read_iSup g.slot, iSup_apply]
  refine iSup_congr (fun i ↦ ?_)
  rw [g.deck.read_into _ hw, rows, g.deck.read_iSup g.slot, iSup_apply]
  refine iSup_congr (fun t ↦ ?_)
  have hi := (Side.low.mass_mono (p.mask i).starts).trans_lt hw
  rw [Surface.Stair.early_rect g.slot, g.deck.read_into _ hi,
    g.deck.read_st ((Side.low.mass_mono ((Y i).head_starts (f t))).trans_lt hi)]
  rfl

theorem read_table (T : Twist b A) [Ambient R] (U : Grid X ι) (d : ι → S.Flag A)
    {w : ℝ} (hw : X.thick.mass < w) :
    D.read (U.table F d) w =
      ⨆ i, ⨆ t, k.draw T.bundle ((U.piece i).head t).thick
        (toDual (b.trait ((d i).ge t))) w := by
  exact g.read_rows T U.part d id (U.table F d) (U.proj_table g.slot d) hw

variable [Ambient R] [PeelAPI]

/-- Sufficient geometry for carrying from a deeper table: each rectangle,
unless statically empty, fits within a rectangle of the target after
subtracting the peel depth. -/
theorem table_carries (T : Twist b A)
    {H : Profile K.G} {e w : ℝ}
    (he : X.thick.mass < e) (hw : Y.thick.mass < w) (hle : H.mass ≤ w - e)
    (U : Grid X ι) (d : ι → S.Flag A) (V : Grid Y ι) (d' : ι → S.Flag A)
    (h : ∀ i t, (d' i).ge t = ⊥ ∨ ∃ s, (d' i).ge t = (d i).ge s ∧
      ∀ᵐ z ∂K.κ, ((V.piece i).head t).thick z ≤ H z + ((U.piece i).head s).thick z) :
    P.Carries (C := T.bundle) w e H (D.read (V.table F d') w) (D.read (U.table F d) e) := by
  have r := PeelAPI.rules g.laws.toValid g.peeler (X.thick.mass_nonneg.trans_lt he)
    (sub_nonneg.mp (H.mass_nonneg.trans hle))
  rw [g.read_table T V d' hw, g.read_table T U d he]
  refine carries_iSup r (fun i ↦ carries_iSup r (fun t ↦ ?_))
  rcases h i t with h|⟨s, eq, hs⟩
  · rw [h, g.mount.bot, Seat.draw, Seat.st, ofDual_toDual, AF.sub_top, toDual_top, inf_bot_eq]
    exact carries_bot r
  rw [eq]
  have hreg := Surface.Stair.regular_head g.energy (U.piece_regular i) s
  have hsmall := (Side.low.mass_mono (((U.piece i).head_starts s).trans
    (U.part.mask i).starts)).trans_lt he
  have hp := r.inf (r.slot H _ T.bundle hle hsmall hreg.1)
    (r.static H T.bundle (b.trait ((d i).ge s)))
  exact r.mono hp
    (inf_le_inf_right _ (g.laws.slot_mono _ (Y.thick.mass_nonneg.trans hw.le) hs))
    (le_iSup_of_le i (le_iSup_of_le s le_rfl))

theorem table_carries_self (T : Twist b A)
    {e w : ℝ} (he : X.thick.mass < e) (hle : e ≤ w)
    (U : Grid X ι) (d : ι → S.Flag A) :
    P.Carries (C := T.bundle) w e 0 (D.read (U.table F d) w) (D.read (U.table F d) e) :=
  g.table_carries T he (he.trans_le hle)
    (by rw [Profile.mass_zero]; exact sub_nonneg.mpr hle) U d U d
    (fun i t ↦ .inr ⟨t, rfl, Eventually.of_forall (fun z ↦ by simp)⟩)

end Stage
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
