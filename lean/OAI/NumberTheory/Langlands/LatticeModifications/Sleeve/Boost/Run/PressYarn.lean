module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Boost.Run.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.MorselPay
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Barrel.Shiny
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.RawPlate
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.Weight

/-!
# Wrapping the booth with the year's yarn
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

namespace Boost.Run
variable (k : Run r) {i : ℕ} {z : Worth.Mask S} {a : Bool} {x : Qty} {u : ℚ}

abbrev little (P : Site l y) (a : Bool) (x : Qty) := x.onSlots {P.s.slot a}

variable (o : k.m.RoundAt i z)

abbrev line (a : Bool) (x : Qty) (B : Batch M.N) (v : ℚ) :=
  ((o.yaw r k.e).seat a x v).bracket B

private lemma pours (g : k.Good o) (s : Stands k.h k.w o a x u)
    {A m E c} (slot : Slot (M := M) (r.station P.F) A m x E c)
    {v} (v' : Room (k.m.d i a) u v) :
    (k.w o.j).Runs a (k.line o a x (.word A E) v) (k.m.plates r a i v) := by
  have edition := k.depot.edition g.2
  have clear : (k.w o.j).ClearRun k.h (k.line o a x (.word A E) v) := by
    refine ⟨(s.rod (slot_wheel slot)).opened v',?_⟩
    change ∀ᶠ i in r.U.f, ((Batch.word A E).use i).Regular
    rw [Batch.use_word]
    exact slot.stationOpen.2
  unfold line YawPair.seat at clear ⊢
  rw [steppe_eq] at clear ⊢
  cases a
  · exact edition.runs_left clear rfl
  · exact edition.runs_right clear rfl

variable [ShadeTools]


lemma admits (t : Thick z) (l : k.b.lease a x u) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in k.J.f, k.choir.Every i z (fun D ok => D.Admits ok a x u ε) := by
  obtain ⟨vol,cal⟩ := k.depot.basics.calories
  obtain ⟨vol',cal',salad⟩ := k.depot.basics.unary a
  obtain ⟨A,wide,e,h⟩ := k.warm.lit a (k.warm.light l)
  let y : Yarn (r.station (P.side a)) k.wash k.J :=
    ⟨wide,k.m.plates r a,(k.b.side a).torches,e,(k.b.side a).aperture,A,vol',
      h.wind.agrees,h.wind.laminate,salad⟩
  filter_upwards [h.le,h.open_view l,k.stops t l,k.warm.close t l ε pos,
    y.cheap h.reserve (little P a x) u (vol x) ε pos] with i depth entry stops close price
  refine k.every ?_
  intro o g
  have s := stops o g
  obtain ⟨q,xi⟩ := close o g.1
  refine ((k.depot.edition g.2).shiny k.b i).admits (L := o.yaw r k.e)
    (d := k.m.d i) (earn := k.m.earn o) s q xi ?_
  intro _ _ _ _ slot
  obtain ⟨sw,iso⟩ := k.depot.basics.peel slot.swarm a
  refine ⟨slot.nonneg,cal.hasRoom slot.swarm,?_⟩
  exact y.wraps sw (cal'.hasRoom sw) (k.depot.basics.reckon a sw (sw.forms k.depot.basics.wealth))
    _ _ iso slot.nonneg (cal.worthy.price slot.swell)
    s.nn s.reserve entry depth (fun _ => k.pours o g s slot)
    (fun _ _ => rfl) price
