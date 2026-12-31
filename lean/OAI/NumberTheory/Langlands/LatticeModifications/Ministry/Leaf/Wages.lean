module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf

/-!
## Accounting for seasonal area
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology
open Pillar (Annual)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Set (Offset S.n F)} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
variable {R : Turret} {u : e.O.Sale}

namespace Leaf
variable (w : Leaf r e R) {Q : Floor r h e}
variable {A : R.Year I → Tokens}

/-- Year splitting into fixed leaves and eras inside each leaf. -/
lemma eventual_split (R : Turret) (Q : Floor r h e) {P : R.Year I → Prop} :
    (∀ᶠ y in (R.frame r.U).f, P y) ↔
    ∀ᶠ y in (R.frame r.U).f, ∀ᶠ i in (Q.year y.2).f, P (y.1, i) :=
  ⟨fun g => R.U.eventually_prod.mpr <|
    (R.U.eventually_prod.mp g).mono fun _ h => Q.D.epoch.eventually_iff.mp h,
    fun g => R.U.eventually_prod.mpr <|
    (R.U.eventually_prod.mp g).mono fun _ h => Q.D.epoch.eventually_iff.mpr h⟩

lemma setup (q : Q.Basic) (hu : e.Usable u) : (w.calendar Q u).Setup where
  sound := hu.sound
  window := q.imprint.pos
  area := .of_forall fun _ => w.pos ..
  year := eventual_split R Q
  sleeve := R.U.eventually_prod.mpr <| .of_forall fun _ => q.sleeve

/-- For a buyer whose badges are read faithfully during this era,
the seasonal area scalar on coins applies literally. -/
lemma tune (u : e.O.Sale) (t : R.T) (k : I)
    (hr : Reads Q.b (Q.year k) (A ∘ Prod.mk t) (A (t,k)).pay) :
    (w.calendar Q u).InTune A (t,k) := by
  apply hr.paid.mono
  intro i hi
  let cost α := (Q.Z.page α i).stall.width * (Q.Z.page α i).stall.unit
  exact congrArg (fun α => cost α * w.area t) hi

private lemma bill_stall [PrintingKit] (q : Q.Basic) {x : Qty}
    {A : I → Tokens} {m : I → Marker} (ord : OrdMark r x A m) :
    ∀ᶠ i in r.U.f,
      (Q.Z.page (A i).pay i).stall.width = (h i).width / Q.W ∧
      (Q.Z.page (A i).pay i).stall.unit = r.unit m i := by
  have cl := PrintingKit.claims q.printing
  apply Q.D.epoch.eventually_iff.mpr
  filter_upwards [cl.page (PrintingKit.ord ord), q.imprint.alignment,
    Q.D.epoch.eventually_iff.mp (cl.rate ord)] with t pg hd rt
  filter_upwards [(hd _ pg.1).2.2, pg.2.paid, rt] with i hw hp hr
  rw [← hp] at hw
  exact ⟨(eq_div_iff q.imprint.pos.ne').mpr hw.1, hw.2.trans hr⟩

lemma pledged [PrintingKit] (q : Q.Basic) (u : e.O.Sale) {m : R.Year I → Marker}
    (ord : ∀ᶠ t in R.U.f, ∃ x, OrdMark r x (A ∘ Prod.mk t) (m ∘ Prod.mk t)) :
    (w.calendar Q u).Pledged A m := by
  apply R.U.eventually_prod.mpr
  apply ord.mono
  rintro t ⟨x,g⟩
  apply (bill_stall q g).mono
  intro i hi
  let stall := (Q.Z.page (A (t,i)).pay i).stall
  change stall.width * stall.unit * w.area t =
    r.unit (m ∘ Prod.mk t) i * ((h i).width / Q.W) *
      ((L i).factor / ((L i).factor / w.area t))
  rw [← hi.1, ← hi.2, div_div_cancel₀ (L i).pos.ne']
  rw [mul_comm stall.width]
  rfl

end Leaf
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
