module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Billing
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Swan
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Depot
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Relabel
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.StoryProof
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Reveal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display

/-!
# Reading salt at a depot

A plate constructed in a larger unary warehouse reads the same
as the corresponding raw fee on all red filaments, up to negligible expense.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

variable {allows : Province l → Prop} {P : Province l}

namespace Current

variable [PrintingKit] (k : Current Q allows)
  {d : Bool} {F : Filament I} (f : F.Red (wing r s d))
  {u : Booklet h Q.b P.O.S} (du : Q.Depots d P u)
  {a : P.O.Fee}

include k f du

lemma dock_charge (ha : P.O.Valid a) :
    ((table Q).bob F).Charges (Q.raw d) Q.D.epoch (here s P a)
      (((Q.atProvince d P u).panel a).on F.a) := by
  have rel : ∀ᶠ i in r.U.f, Floor.Relabel (P.site _)
      ((Q.raw d).reg Q.D.epoch F.a i) (u.reg Q.D.epoch F.a i) := by
    filter_upwards [(k.plain f).slots] with _ hi
    exact du.labels (hi.trans (wing_slots k.paid.slots _)) _
  have j := ((k.valid d).bob du.good.imprint f).pay id (small_valid du.honest ha)
  erw [straight_pay] at j
  change Booklet.Charges _ _ _ _ _ at j ⊢
  exact {
    small := j.small.comp _
    full := (rel.and j.full).mono fun _ ⟨e,E,f,s⟩ =>
      ⟨E,(e.full _ _).mp f,s⟩
  }

lemma dock_close (ha : P.O.Valid a) :
    ((table Q).wire F).Close ((ask Q d F).pay (here s P a))
      (((Q.atProvince d P u).panel a).on F.a) :=
  let c := k.dock_charge f du ha
  let j := k.quoted f
  j.close (j.pay id c.small) c

omit [PrintingKit] f du in
lemma show_below {A B : ((table Q).wire F).Cut}
    (p : ((table Q).wire F).Below A B) :
    Ble (wing r s d) L F.m (fun i => (h i).showCut (A i))
      (fun i => (h i).showCut (B i)) := by
  have z := (k.instruments.loss A B).symm.trans p
  have z' := (Bud.lot_eq_bill 0).mp ((smul_eq_zero.mp z |>.resolve_left
    k.instruments.pos.ne').trans (map_zero (Bud.bill r.U)).symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z' (.of_forall fun i =>
    div_nonneg ((L i).ν_nonneg _) (((wing r s d).s i).unit_pos _).le) ?_
  filter_upwards [k.instruments.live] with i hi
  exact div_le_div_of_nonneg_right
    ((Holders.show_bound hi.toValid (hi.sal _) (hi.sal _)).trans_eq (hi.cost ..).symm)
    (((wing r s d).s i).unit_pos _).le

omit f
theorem dock_visible {m : I → Marker} {W : I → Tokens} {y : Qty}
    (f : (⟨mark m W,m,y⟩ : Filament I).Red (wing r s d)) (ha : P.O.Valid a) :
    Swan.Visible (s := wing r s d) (m := m) (A := W)
      ((ask Q d ⟨mark m W,m,y⟩).pay (here s P a))
      ((Q.atProvince d P u).annual.plate 0 a) := by
  have p := k.dock_close f du ha
  exact ⟨k.show_below p.2, k.show_below p.1⟩

end Current
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
