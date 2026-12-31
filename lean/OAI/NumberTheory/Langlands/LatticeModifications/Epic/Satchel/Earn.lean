module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Rebate
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.CategoryTheory.Langlands.FBWin

/-!
# Satchel earning power from Epoch data
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
open Filter
open scoped Ac Topology

variable {U : UFrame I}


namespace Satchel

open CategoryTheory.Langlands
open Crate

variable {X : Satchel C} {a : X.S → ℝ}

private def spill (X : Satchel C) (W : I → ℝ) (a : X.S → ℝ)
    (l : X.CashList) (K : X.Reserve) (i) :=
  gap (X.order W a l i) (genRed (W i) (K i)) / X.rate i

private lemma move_spill (W W' : I → ℝ) (l : X.CashList) (K : X.Reserve)
    (i) (h : W i ≤ W' i) (b : ∀ x, X.s.width i * a (X.s.tag i x) ≤ W i) :
    X.spill W a l K i = X.spill W' a l K i := by
  classical
  have eq : (up (X.c.bundle i) h).push (X.order W a l i) = X.order W' a l i := by
    unfold order
    induction l i using Finset.induction_on with
    | empty => rw [Finset.sup_empty, Finset.sup_empty, Mor.push_bot]
    | insert x _ _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Mor.push_sup, ih, posn, genTail_up (b x)]
      rfl
  unfold spill
  rw [← eq, Mor.gap_gc, genRed_up]

private lemma spill_bot (W : I → ℝ) (l : X.CashList) (i) :
    X.spill W a l ⊥ i = X.cost W a l i := by
  rw [spill,cost,Pi.bot_apply,genRed_bot,gap, inf_bot_eq, Sb.rk_bot,sub_zero]

variable {g : I → Gear} {B : ∀ i, (g i).N}
variable (m : Shipment g B X.c)

lemma valid_iff (l : X.CashList) :
    X.Valid U l ↔ Sparse.Valid (m.crate X.s U) l := by
  have eq (i) (M : ℝ) :
      (l i).card * (m.stall X.s i).mass ≤ M * (m.stall X.s i).unit ↔
      (l i).card * X.c.mass i ≤ M * X.c.unit i := by
    dsimp [Shipment.stall]
    rw [mul_left_comm (_ : ℝ) (m.label i).factor,
      mul_left_comm M (m.label i).factor, mul_le_mul_iff_right₀ (m.label i).pos]
  constructor
  · rintro ⟨n,M,-,h⟩
    exact ⟨n,M,h.mono fun i hi => ⟨hi.1,(eq i M).mpr hi.2⟩⟩
  · rintro ⟨n,M,h⟩
    refine ⟨n,max M 0, le_max_right .., ?_⟩
    filter_upwards [h] with i hi
    exact ⟨hi.1, ((eq i M).mp hi.2).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (X.c.unit_pos i).le)⟩

variable {m} {W : I → ℝ}

private lemma spill_stamp (wide : X.Room U W a)
    (room : (m.crate X.s U).Room a) (l : X.CashList) (K : X.Reserve) :
    ∀ᶠ i in U.f,
      X.spill W a l K i =
      gap (m.ker K i) (Sparse.meet (m.crate X.s U) l a i) / (m.crate X.s U).cash i := by
  classical
  obtain ⟨_,t,d,le⟩ := room
  filter_upwards [wide,d.2] with i hi hd
  let W' := fun i => (g i).c.W
  have move : X.spill W a l K i = X.spill W' a l K i := by
    rcases le_total (W i) (W' i) with h|h
    · exact move_spill W W' l K i h hi
    · exact (move_spill W' W l K i h (fun _ =>
        (mul_le_mul_of_nonneg_left (le _) (X.s.width_pos i).le).trans hd)).symm
  have sp : (m.label i).sp (X.order W' a l i) =
      Sparse.meet (m.crate X.s U) l a i := by
    change (m.label i).sp ((l i).sup _) =
      (l i).inf (fun x => (m.stall X.s i).bill a x)
    induction l i using Finset.induction_on with
    | empty => rw [Finset.sup_empty, Finset.inf_empty, Stamp.sp_bot]
    | insert x _ _ ih =>
      rw [Finset.sup_insert, Finset.inf_insert, Stamp.sp_sup, ih]
      congr 1
      exact (m.label i).sp_tail _ _
  have cash : (m.crate X.s U).cash i = (m.label i).factor * X.rate i :=
    mul_left_comm _ _ _
  rw [move, ← sp, Shipment.ker, Stamp.red, Stamp.gap_sp, cash,
    mul_div_mul_left _ _ (m.label i).pos.ne']; rfl

lemma cost_stamp (wide : X.Room U W a) (room : (m.crate X.s U).Room a) (l : X.CashList) :
    ∀ᶠ i in U.f, X.cost W a l i = (m.crate X.s U).cost
      (Sparse.meet (m.crate X.s U) l a) i := by
  filter_upwards [spill_stamp wide room l ⊥] with i hi
  rw [← spill_bot, hi, Shipment.ker, Stamp.red, Pi.bot_apply, genRed_bot, Stamp.sp_bot]
  rfl

theorem upper (wide : X.Room U W a) (room : (m.crate X.s U).Room a)
    (hp : (m.crate X.s U).Healthy) :
    X.Upper U W a ((m.crate X.s U).value a) := by
  intro l v ε he
  filter_upwards [hp.bound_value room l ((valid_iff m l).mp v) ε he,
    cost_stamp wide room l] with i hi eq
  rwa [eq]

theorem earns (wide : X.Room U W a) (room : (m.crate X.s U).Room a)
    (hp : (m.crate X.s U).Healthy)
    {K : X.Reserve} {r : ℝ} (peak : Shipment.Peak U X.c X.s K r) :
    X.Earns U W a ((m.crate X.s U).value a) r := by
  refine ⟨K,peak.vol,?_⟩
  intro ε he
  obtain ⟨l,v,h⟩ := hp.reaches_value room _ (half_pos he)
  refine ⟨l,(valid_iff m l).mpr v,?_⟩
  have small := below_iff.mp (Sparse.small v (m.pays_ker X.s peak room)) _ (half_pos he)
  filter_upwards [h,small,cost_stamp wide room l,spill_stamp wide room l K] with i hi li eq sp
  have eq' : X.net W a l K i = X.cost W a l i - X.spill W a l K i := by
    erw [net,cost,spill,gap,sub_div,sub_sub_cancel]
  rw [eq',eq,sp]
  exact le_trans (by rw [sub_sub, add_halves]) (sub_le_sub hi li)

end Satchel
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
