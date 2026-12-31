module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Tickets
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Swan
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Vetted
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Playbill
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Current.Dockside
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinSpecs
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Node
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Protection and the fee witness

Antenna for endpoint protection and switches. No switching the Aura;
the EW move is only on raw tariffs. On the side, read safe fees
through the dry warehouse, a unary plate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

/-- The depots also price at the yearly boundary. -/
def Dry (Q : Floor r h e) (allows : Province l → Prop) : Prop :=
  ∀ d P, allows P → ∃ u, Q.Depots d P u ∧ (Q.atProvince d P u).annual.Squeezed

namespace Current

open House
open scoped _root_.Topology

variable {allows : Province l → Prop} (k : Current Q allows)
  [OpenWater]

include k

private lemma protected_glow (op : Q.Operating) (st : Q.Stable) (a : ℚ) (ha : 0 < a)
    (T : LongBridge.Scope (mass Ω) Ω) (x : Qty) :
    ∀ᶠ t in T.R.U.f, ∀ j c,
      Protected r (fleet.provider r M) x (glow T e Q.Z Q.year Q.W a t j c) := by
  have ax : (0 : ℝ) < a := Rat.cast_pos.mpr ha
  have valid (c : Bool) : e.O.Valid (fun _ => if c then Q.W else 0) := by
    refine ⟨k.paid.eagle.usable.sound.const_mem _, fun _ _ => ?_⟩
    split
    · exact k.instruments.pos.le
    · exact le_rfl
  filter_upwards [eventually_all.mpr fun c =>
    (T.season.prodMk tendsto_const_nhds).eventually (st.coupon ax _ (valid c))]
    with t e j c
  exact op.aboard.sail.protectedCut (e c _ _ _)

variable [PrintingKit]

theorem tickets [Swan.Kit] (op : Q.Operating) (st : Q.Stable) (dry : Dry Q allows) :
    Tickets Q allows := by
  refine ⟨Playbill.theatre op.aboard.sail.anchor.full, ⟨_,(op.wingAboard false).sail.anchor⟩,
    ⟨_,op.aboard.sail.anchor,fun a p T x _ => k.protected_glow op st a p T x⟩, ?_⟩
  intro x y q t
  let D : Filament I := ⟨q.delta (lx s), Slots.markers q.v (lx s), x⟩
  let Y : Filament I := ⟨q.full (ly s), Slots.markers q.m (ly s), y⟩
  let V : Filament I := ⟨q.earlySat (ly s), Slots.markers q.v (ly s), y⟩
  let a := (op.wingAboard true).sail
  have d : D.Red (wing r s false) := t.delta_amber
  have f : Y.Red (wing r s true) := t.full_amber
  have v : V.Red (wing r s true) := t.early_amber
  have flight : Swan.Flight (s := wing r s true) (m := Y.m) (n := V.m)
      (A := q.sat) (fleet.provider (wing r s true) M) y (ask Q false D)
      (ask Q true Y) (ask Q true V) (Salty s e.P allows) := by
    refine ⟨k.instruments,a.anchor,t.satellite,t.sat_plain,?_,?_,⟨_,k.weighs d⟩,
      (k.quoted d).thick id, (k.quoted f).thick id, (k.quoted v).thick id,?_⟩
    · let m := t.finalMark.onSlots (ly s)
      exact ⟨m.valid,m.gate,m.roleSpare,
        m.later _ t.satellite.usage.spare t.satellite.usage.valid⟩
    · let m := t.early.onSlots (ly s)
      exact ⟨m.valid,m.gate,m.spare.roleSpare,
        t.sat_before.mono fun _ e => e.mono le_rfl (marker_subset ..)⟩
    · intro g _ hs
      have : Salty s e.P allows g := hs.elim
        (fun h => ⟨_,k.allowed,grows_refl _ _,0,.zero,h⟩) id
      obtain ⟨P,p,-,b,hb,rfl⟩ := this
      obtain ⟨_,dep,sq⟩ := dry true P p
      exact ⟨_, a.protectedCut (sq b hb _ _), k.dock_visible dep f hb, k.dock_visible dep v hb⟩
  have sw := Swan.Kit.switches flight
  exact sw

end Current
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
