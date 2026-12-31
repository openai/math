module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Collapse
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Slug
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Year paycheck

The issuance of a charge uses
* priced lifting,
* pinned to seed earnings in the live region,
* on representatives by payroll on articles.

We certify at actual paid transactions
and for every receipt (even through another mint).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory DG Lab _root_.Filter Topology PIT Teller Wall

variable {I : Type} {M : Machine I} {D : Type} [AddCommGroup D]
  {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} (b : Berth M D Q)
  {A : Scene (orthant σ)} (i : A.seed.Map b.B.seeds)
  (Y : Mint b.B.reader.heart)
  (a : b.B.test.Feasible Y.metal.C) (m : Seal.Mode)

/-- Pin on the bare seed: through an assignment drawing its probe earnings on the live region. -/
abbrev Pins :=
  (b.B.test.portrait Y.metal).Draws ((b.B.roll.post Y.up).pre i)

/-- How to lift a bare section into deferred paid display. -/
def Pinned (f) :=
  ∃ g, Pins b i Y g ∧ A.Ticket m (b.tillOver Y a).home Q.dir.old g 1 f

abbrev Stipend := Payroll Q b.B.test b.relief Y.metal.price

/-- Blueprint for a payment on a bare section:
lift ticket, choose representative, pay on articles. -/
def Wage (s : Q.desk.Script) (X : (A.sec m).C.Obj) (c : ℂ) : Prop :=
  ∃ f, Pinned b i Y a m f ∧ ∃ v, Of (b.logOver i Y a) m f X v ∧
    ∃ p : ℕ → _, (∀ j, Stipend b Y s (v.1 j) (p j)) ∧
      Tendsto (fun j => MvPolynomial.eval 0 (p j)) UFrame.omega.f (𝓝 c)

/-- The blueprint is exactly how the charge is paid. -/
structure Paycheck (n : ℕ) : Prop where
  reprints : (b.logOver i Y a).Reprints (b.passbook A i) m n
  candor : Candor b.B.studio Y n
  audited : Audited Q b.B.test b.relief Y.metal.price a
  disburses : Disburses (b.logOver i Y a) m n
  pinned (f) : Pinned b i Y a m f ↔ Lift (b.logOver i Y a) m f
  paid {s} : Q.dir.Eligible s → ∀ X c,
    Wage b i Y a m s X c ↔ (b.passbook A i).issue m s X = c

variable {b i Y a m} {n : ℕ}
variable (k : Candor b.B.studio Y n)
include k

lemma Candor.pins : Pins b i Y ((b.B.studio.shadow Y).pre i) :=
  ⟨k.draws.some.pre i⟩

lemma Candor.pinned (f) :
    Pinned b i Y a m f ↔ Lift (b.logOver i Y a) m f := by
  refine ⟨?_,fun h => ⟨_, k.pins,h⟩⟩
  rintro ⟨g,p,t⟩
  obtain ⟨e,_⟩ := k.clean.agree (R := (b.B.roll.post Y.up).pre i)
    ⟨fun _ => k.positive.live _,fun {_ _} => k.positive.ok⟩
    p.some k.pins.some
  exact t.of_iso (Graph.Rep.isoPost e _)

omit k

theorem Shop.paycheck [BookLaw] [SealLaw] (ready : A.Ready) {o} (shop : Shop b o n)
    (y : Y.Good 1) (r : (b.logOver i Y a).Reprints (b.passbook A i) m n) :
    Paycheck b i Y a m n := by
  let p₀ := b.logOver i Y a
  have k := shop.candor y
  have auth := shop.audited a y r.valid.valid
  have d := disburses r.valid r.sold ready
  refine ⟨r, k, auth, d, k.pinned, ?_⟩
  intro s h X c
  have pay v j := (auth.formula h.sound ((v : (catalog p₀).bup.pre.Obj).1 j) _).mpr rfl
  have read := r.valid.valid.register.reads h.sound
  rw [← r.same h]
  constructor
  · rintro ⟨f,pin,v,v',p,p',t⟩
    have e j := (auth.formula h.sound _ _).mp (p' j)
    have l := d.wage X v h ((k.pinned f).mp pin) read v'
    refine tendsto_nhds_unique l (t.congr ?_)
    exact fun j => congrArg _ (e j).symm
  · rintro rfl
    obtain ⟨f,t,_⟩ := d.lift
    obtain ⟨v,v'⟩ := d.representative f X
    exact ⟨f, (k.pinned _).mpr t, v, v', _, pay v, d.wage X v h t read v'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
