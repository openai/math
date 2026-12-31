module
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Bolt
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Quote
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight.Serve

/-!
# Acquisition from coupled receipts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {c : Counter W}

namespace Flux

variable {r s : Rider c a} {t : r.Place} {u : s.Place}
variable (f : Flux r t s u)
include f

theorem pass (g : Delight W D) (h : r.Scene t D) :
    Pass r.stay t r.tune c.j := by
  intro I U ci d m k
  have reads := (f.couples k).1
  exact ⟨g.serve h k reads.collects,reads⟩

theorem booked (p : Pass s.stay u s.tune c.j)
    {I : Type} {U : UFrame I} {d : Deck U} {m z}
    (b : r.Booked t d m z) : s.Booked u d m z := by
  let := b.ci
  obtain ⟨_,b'⟩ := (p (s.change_rank (s := r) (u := t) u b.rank)).1
  exact ⟨b'.rank,b.ci,
    reprice (b.claim.transfer (f.couples b.rank).2.2 b'.claim.resonates.audited) b'.claim⟩

theorem surge (g : Delight W D) (hr : r.Scene t D) (hs : s.Scene u D) :
    Bolt r t s u :=
  ⟨f.pass g hr,f.symm.pass g hs,f,fun _ _ _ =>
    ⟨f.booked (f.symm.pass g hs),f.symm.booked (f.pass g hr)⟩⟩

end Flux

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
