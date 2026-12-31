module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read
import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Interpreting a collapse ticket

The first part of payment authentication for papers 4 and 5.

Given a paying display on a scene (with hypotheses, including a unit-scale ticket),
we certify how a section charge used by the passbook is computed: Euler differentiation via
supports, on representatives of a uniquely matched collapse lift.
`Disburses` is the reader checkpoint.

Section prices, the paying display itself (marking, pricing and evaluation) and its arithmetic
realization are addressed separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory DG Lab _root_.Filter Topology

variable {σ : Type} {L : Lab σ} {d : Direction L} {A : Scene L}
    (P : A.Passbook d) (m : Seal.Mode)

/-- On this scene use the given paying venue. -/
abbrev paid := P.till.home

/-- The book for collapsing from paid to horizontal prices. -/
abbrev catalog := (paid P).deferCat L d.old
abbrev book := (paid P).defer L d.old
abbrev delay := (paid P).delay L d.old

/-- Criterion: this arrow lifts the seed assignment (into the collapsed paid venue),
displaying at all horizontal prices. -/
abbrev Lift := A.Ticket m (paid P) d.old P.seed 1

/-- At mark support, the polynomial answer on the paid venue is governed by
the additive/piece rule of the specified script. -/
abbrev Reads (s) :=
  d.desk.Reads (paid P).C.triCat P.till.sp (paid P).P.χ s

/-- Representative of a section's lifted object in the book. -/
def Of (f : (A.sec m).C ⟶ (book P).C) (X : (A.sec m).C.Obj)
    (v : (catalog P).bup.pre.Obj) : Prop :=
  Nonempty ((catalog P).bup.ob v ≅ f.h.obj X)

/-- Payment by priced lifting and Euler assessment. `collapse` covers the quotient,
prices, and existence of representatives for every lifted object via the `Valid` law. -/
structure Disburses (n : ℕ) : Prop where
  valid : P.Valid m n
  collapse : (catalog P).Success n (catalog P).canon
  diagonal : (catalog P).bup.Exec (fun _ => 𝟙 (paid P).C) (delay P)
  lift : ∃! f, Lift P m f
  representative (f X) : ∃ v, Of P m f X v
  uniqueReads {s} : d.desk.Sound s → ∃! Q, Reads P s Q
  wage {s f Q} (X v) : d.Eligible s → Lift P m f → Reads P s Q → Of P m f X v →
    Tendsto (fun i => MvPolynomial.eval 0 (Q (v.1 i))) UFrame.omega.f (𝓝 (P.issue m s X))

variable [BookLaw] [SealLaw] {P m} {n : ℕ}

theorem disburses (p : P.Valid m n) (h : ∃ f, Lift P m f) (a : A.Ready) :
    Disburses P m n := by
  let := p.finite
  have g := p.valid.register
  have u := p.license
  have W : (catalog P).Stock n := Venue.stock_deferCat g.bench g.direction.safe
  refine ⟨p, BookLaw.success W.inPrint, (paid P).exec_delay L d.old, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f,t⟩ := h
    exact ⟨f, t, fun _ j => a.unique (u.seats m) j t⟩
  · exact fun _ _ => W.inPrint.valid.verdier.essSurj.mem_essImage _
  · intro s e
    exact ⟨_, g.reads e, fun _ ih => funext fun X => g.laws.unique e ih (g.reads e) X (g.top X)⟩
  intro s f Q X v e t q o
  have j := g.through_old e
  have r := j.defer.summable W.inPrint
  have h₁ := r.tendsto W.inPrint.valid v
  have e₁ := (p.tender s).via a u j t
  rw [DMap.collect_one] at e₁
  have e₂ := IsCharge.iso (r.isCharge W.inPrint.valid) o.some
  have e₃ : Q = P.till.register.read s := funext fun _ =>
    g.laws.unique e.sound q (g.reads e.sound) _ (g.top _)
  rw [e₂.trans (congrFun e₁ X)] at h₁
  rw [e₃]
  exact h₁

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
