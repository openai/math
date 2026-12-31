module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Silent
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Recover

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory DG
open Wall Wall.Ordnance
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

variable [Serre.Available.{0}]
    (r : Spool x U V)


/-- We have recovery and simultaneous Ward credentials:
at every active rig the resulting matinee has an explicit print through
**each** revival (even replays). The reads and χ on this print
are literally merger salary and χ. Thus the polynomial wage is
precisely its horizontal restriction. We have vanishing
on verticals, in Ward. -/
structure Archived (p₀ : a.Photo) (c : Seal.Mode) : Prop extends r.Playbill p₀ c where
  record : Emission.Archive c r.split r.years r.grade p₀.g (r.records a)
  recovered {z P'} : p₀.stage.book.ok z → r.Replays p₀ z P' → r.Recovered p₀ z P' c
  printed {z P' l} :
    p₀.stage.book.shelf.Active z → r.Replays p₀ z P' →
    (r.board p₀ z P' c).Revival (r.scan p₀.g a c) l →
    ∀ X, ∃ p : Paper (p₀.counter z),
      (r.showing p₀ c X).Printed z p ∧
      p.χ = (r.board p₀ z P' c).merger.P.χ (l.obj X) ∧
      p.read = (Till.salary V (r.board p₀ z P' c).T · (l.obj X))

variable {r} in
theorem Archived.silent {c} (h : r.Archived p₀ c) (X) :
    (r.showing p₀ c X).Silent := by
  intro z az
  obtain ⟨_,l,_⟩ := (h.recovered az.1 (r.replays ..)).revive
  obtain ⟨_,printed,_,_⟩ := h.printed az (r.replays ..) l X
  exact ⟨_,printed⟩

variable [LocalCore C] [SemTensor C] [TailTensor C]

/-- The scalar Ward reading credential. -/
structure Lease (border : Legend.Patch l) : Prop extends r.OnStage border where
  archive {b : Album x U} {a : b.Snap} {p₀ : a.Photo} :
    p₀.Admitted border → ∀ c, r.Archived p₀ c
  passage {b : Album x U} {a a' : b.Snap} {f g : Face} {j} {J : S.Jog} :
    b.Enlisted border → a.Lane f → a'.Lane g →
    a.lastTempo = a'.lastTempo →
    f ⊆ g → f.slots = {j} → g.slots = {j} →
    J.Runs f a.t a'.t j → ∀ c,
    ∃ ψ, r.Passage border f g j J a a' c (J.settlement p) ψ

/-- Every spool scheduled from this producer has a lease. -/
structure _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Salvage (x : Tape P D) (H : Fleet R p) (border : Legend.Patch l) : Prop
    extends Tape.Producer x H border where
  lease {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr} [U.CI] [V.CI] (v : Kyr → Hours U) :
    Tendsto (fun j => (v j).W) V.f atTop → (schedule toMailbox v V).Lease border

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
