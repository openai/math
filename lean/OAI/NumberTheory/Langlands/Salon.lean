module

public import OAI.NumberTheory.Langlands.Stay
import OAI.NumberTheory.Langlands.DoorPay

/-!
# Era salon

Conveniences for setting up booths uniformly, even at ineligible
data. Lamps are always lit; and we use a syntactic,
yearwise trim operation to make all years formally sound.
Thus a booth's **syntax** uses trimmed records; it is engaged
only when the records were sound anyway (so trim makes no difference).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp

open scoped Ac

lemma lit_of_fit {B : Bench} {p : Lamp B}
    (fit : p.eye.Fitted) (h : p.eye.Rich) : p.Lit := by
  constructor
  all_goals intros; simp_rw [wr_eq_fitted p fit h]
  · rename_i A Y
    exact (fit.port.sz A Y).trans (congrArg (_ * ·) (fit.rank Y))
  · apply fit.port.ten.cyl_sup
  · symm; apply fit.port.ten.cyl_map
  · apply fit.port.ten.cyl_nat
  · apply fit.port.ten.cyl_assoc

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp


namespace OAI.NumberTheory.Langlands.LatticeModifications.Script.Record
open Supply
variable {S : Script}

open scoped Classical in
def snip (r : S.Record) : S.Record :=
  if r.Sound then r else ⟨∅,r.plan.repair,r.scale⟩

lemma snip_self {r : S.Record} (h : r.Sound) : r.snip = r := by
  rw [snip,ite_eq_left h]

lemma snip_sound (r : S.Record) : r.snip.Sound := by
  unfold snip
  split
  · assumption
  · exact ⟨fun _ hx => (Finset.notMem_empty _ hx).elim,r.plan.on_repair _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Script.Record

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


namespace Rise

variable (x t s)

abbrev trim (x : Rise l y I) {t : Timbral m} (r : x.Forms t) : x.Forms t :=
  fun i => (r i).snip

omit [VelocityKit] in
lemma lit (H) : (x.run t s H).Lit := by
  intro i
  let a := (t.here (x.host i)).armor
  let u := Cloud.normalize (H i)
  exact Lamp.lit_of_fit (a.socket u).fit (a.rich u)

variable {x t s}

variable {Flt : Fleet B.rates p} {d : Deck U}

omit [QLinear B.N] in
lemma Status.trim_eq (h : x.Status t f d r) : x.trim r = r :=
  funext fun i => Script.Record.snip_self (h.sound i)

lemma trim_raw [JacketKit] (c : t.DayRights s l y Flt) (r : x.Forms t) :
    x.RawD s (x.trim r) :=
  let a := c.mood.charter
  fun i => ((t.charter _ a).key _).shiny.toReady.garbed a.ready.on ((r i).snip_sound) rfl

end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
