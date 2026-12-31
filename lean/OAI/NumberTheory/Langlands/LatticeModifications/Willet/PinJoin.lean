module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.XPBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Meet
import OAI.NumberTheory.Langlands.LatticeModifications.Willet.RankVoucher

/-!
# Pinning at a joint rank cut

If each piece satisfies the `Pins` condition at a score, their meet
satisfies `Pins` at the join. For use at a joint renewal.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Willet

open ArithmeticIntersections Arith Supply Solo KH _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union Pad PIT Filter
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [Reamp.{0}]
  {W : Palace S} {P : Pulp W}
  {I ι : Type} {U : UFrame I} {m : (P.seat.script.theme I).Records}
  {f : Face} {A : I → Tokens} {n : I → Marker}
  {K L : SeatScores P (I := I)} {b c : Candidates P m A}

theorem pins_top : Pins P m U f A n ⊥ ⊤ := by
  refine tendsto_const_nhds.congr fun i => ?_
  change 0 = rdist ((bill P m A i).pull ⊤) (voucher _ _ _ _ ⊥) / _
  erw [Mor.pull_top, Capital.voucher_bot, rdist_self, zero_div]

theorem pins_inf (h : Pins P m U f A n K b) (k : Pins P m U f A n L c) :
    Pins P m U f A n (K ⊔ L) (b ⊓ c) := by
  have t := Tendsto.add h k
  rw [add_zero] at t
  have pos (i) : 0 ≤ (m.station U f).unit n i := (Scale.unit_pos ..).le
  refine squeeze_zero (fun i => div_nonneg (rdist_nonneg ..) (pos i)) (fun i => ?_) t
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (pos i)
  change rdist ((bill P m A i).pull (_ ⊓ _)) (rankVoucher P _ (_ ⊔ _)) ≤ _
  erw [Mor.pull_inf, rankVoucher_sup]
  exact le_trans (le_add_of_nonneg_left (rdist_nonneg ..)) (rdist_sup_add_rdist_inf ..)

theorem pins_meet {s : Finset ι} {K : ι → SeatScores P (I := I)}
    {q : ι → Plate (lamps P m)}
    (h : ∀ j ∈ s, Pins P m U f A n (K j) fun i => (q j).cut i (A i)) :
    Pins P m U f A n (s.sup K) (fun i => (meet s q).cut i (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pins_top
  | @insert j s _ ih =>
    rw [Finset.sup_insert, meet_insert]
    exact pins_inf (h j (Finset.mem_insert_self ..))
      (ih fun j' hj' => h _ (Finset.mem_insert_of_mem hj'))

end OAI.NumberTheory.Langlands.LatticeModifications.Willet
