module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Integrate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.PressBatch
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.GaloisReciprocity.ReduceOps
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Integrated pressure estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open MeasureTheory.Langlands
open _root_.MeasureTheory Set

open ArithmeticIntersections
variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
  {F : Surface K S} {D : Deck k b F} {A : Alphabet} {L X : Shape K}
  {x : (F.slot L).Cut A} {ε : ℝ}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {d : ι → Shot} {Y : κ → Shape K} {m : L.Partition Y}

omit [Fintype ι] in
theorem Burn.trial (h : Burn D x ε)
    (hu : k.t.uses = Set.univ) (hg : ∀ s, (D s).Gathers)
    (hs : X.side = L.side.flip) (hr : X.Regular) (ha : L.Apart X) (hx : X.Short)
    (hd : Shot.Spray d K)
    (m : L.Partition Y) (hyr : ∀ i, (Y i).Regular) (hy : ∀ i, (Y i).Short) :
    Trial D d m x X where
  spray := hd
  short := hx
  reg := hr
  source_short _ j := hy j
  source_reg _ j := hyr j
  apart _ := m.apart
  uses := hu
  gathers := hg
  flip := hs
  sep := ha
  bill _ j := by
    have l := h.slot.bill_proj_le m h.active.reg hyr x
    apply ne_top_of_le_ne_top (EReal.coe_ne_top (ε + L.overhead Y))
    refine (Finset.single_le_sum (fun i _ => (F.fee _).bill_nonneg ((F.proj m i).cut x))
      (Finset.mem_univ j)).trans (l.trans ?_)
    rw [EReal.coe_add]
    apply add_le_add_left
    exact le_trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr
      (mul_nonneg h.active.pos.le (Side.mass_nonneg ..)))) h.fuel

theorem pulse_adds (d : ι → Shot) (m : L.Partition Y) (x : (F.slot L).Cut A)
    {Z : (F.slot X).Flag A} (hz : Z.InRange 0 1) :
    AddsTo unitVol (fun t => pulseCut d m x (Z.ge t)) (F.pulse d m x Z) := by
  rw [Surface.pulse, Finset.sum_comm]
  unfold pulseCut hits
  refine AddsTo.finsetSum _ (fun i _ => AddsTo.finsetSum _ (fun j _ => ?_))
  unfold Surface.hit
  refine AddsTo.const_mul ?_ _
  refine (adds_pair_ind _ ((F.right _ _ _).flag_inRange hz)).congr fun t => ?_
  rw [Beam.ge_flag]

theorem pulse_top (d : ι → Shot) (m : L.Partition Y) (x : (F.slot L).Cut A) (X : Shape K) :
    pulseCut d m x (⊤ : (F.slot X).Cut A) =
      F.pulse d m x (Score2.constant 1 : (F.slot X).Flag A) := by
  let Z : (F.slot X).Flag A := Score2.constant 1
  have hz : Z.InRange 0 1 := ⟨Score.constant_mono zero_le_one,le_rfl⟩
  refine (adds_const _).unique ((pulse_adds d m x hz).congr_ae ?_)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
    congrArg _ (show Z.ge t = ⊤ by
      change (Score.constant 1).ge t = ⊤
      rw [Score.ge_constant, ite_eq_left ht.2])

theorem reply_pair (hs : F.SlotLaw) (x : (F.slot L).Cut A) (X : Shape K) (c : ℝ) :
    c * X.mass * (F.reply X x).pair (F.reply X x) =
      c * X.mass * (F.resp x).pair (F.resp x) := by
  rcases X.mass_nonneg.eq_or_lt with h|h
  · rw [← h]; simp
  rw [Surface.reply, Score.pair_self_eq_integral, Score.pair_self_eq_integral,
    (hs.reduction X).law_eq ((hs.slot_rank X).mpr h)]

variable [R.Coherent]

theorem Burn.pressure (h : Burn D x ε) (tr : Trial D d m x X)
    {Z : (F.slot X).Flag A} (hz : Z.InRange 0 1) :
    (↑(F.pulse d m x Z) : EReal) ≤ (F.fee X).pay Z +
      ↑(L.mass * X.mass * (F.reply X x).pair Z + ε +
        (X.mass+L.otherMass) * X.otherMass : ℝ) := by
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_sub]
  refine ((pulse_adds d m x hz).sub
    ((((adds_pair _ hz).const_mul _).add (adds_const _)).add
      (adds_const _))).accrues.mono (accrues_bill _ hz) ?_
  exact fun _ => h.pulse_lower tr _

theorem Burn.self (h : Burn D x ε) (tr : Trial D d m x X) :
    (F.fee X).pay (F.reply X x) + ↑(L.mass * X.mass *
      (F.reply X x).pair (F.reply X x) : ℝ) ≤
      ↑(F.pulse d m x (F.reply X x) + X.energy +
        (L.mass * X.mass * rk x - F.pulse d m x
          (Score2.constant 1 : (F.slot X).Flag A)) +
        (1+X.otherMass/L.mass) * ε : ℝ) := by
  rw [reply_pair h.slot, ← pulse_top,
    ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_sub]
  obtain ⟨_,_,_,hae,a,l⟩ := h.slices tr.reg tr.sep le_rfl le_rfl zero_le_one
    X.energy X.otherMass (Side.mass_nonneg ..)
  have hr := h.range_reply X
  have p := (adds_const (pulseCut d m x (⊤ : (F.slot X).Cut A))).sub (pulse_adds d m x hr)
  have g := ((adds_const (rk x)).sub
    (adds_pair (F.resp x) (h.ignite.range_resp h.active x))).const_mul (L.mass*X.mass)
  refine ((accrues_bill _ hr).mono_ae ((a.add g).sub p).accrues ?_).trans (EReal.coe_le_coe ?_)
  · exact hae.mono fun t ht => by simpa only [← add_assoc] using ht.pulse_upper tr
  · linarith only [l]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
