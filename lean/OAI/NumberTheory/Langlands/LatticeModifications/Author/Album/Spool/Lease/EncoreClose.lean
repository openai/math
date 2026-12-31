module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Metal
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Replay
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

/-! # Encore activated -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {border : Legend.Patch l}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap}
    [Serre.Available.{0}]
    [LocalCore C] [SemTensor C] [TailTensor C]
    {r : Spool x U V} {p₀ : a.Photo}

/-- The individual rows thus have the Fits credential (eventually).
Use e.g. for applicability of `Fits.measure` in Linotype. -/
theorem Lease.fits (h : r.Lease border) (hp : p₀.Admitted border)
    {z} (ok : p₀.stage.book.ok z) :
    r.Fits p₀ z := by
  let := Closure.linkKit
  exact h.toTurning.fit_depots hp ok

/-- With any good mints one can recover through paid sections. -/
theorem Lease.encore (h : r.Lease border) (hp : p₀.Admitted border)
    {z} (ok : p₀.stage.book.ok z)
    {Y} (v : r.GoodMetal p₀ z Y) :
    r.Encore p₀ z Y := by
  let := BookLaw.proved
  let := Price.InitialAPI.proved
  let := sealLaw
  refine h.encore_of_certified hp ok ?_
  filter_upwards [h.fits hp ok,v] with j hj yj
  refine ⟨fun c => hj.imprint_any c yj,?_⟩
  obtain ⟨q,_,g⟩ := hj.playsAgain yj
  rw [(r.depot p₀ z j).invoice_eq _ q]
  exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
