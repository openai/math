module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Flywheel
import OAI.NumberTheory.Langlands.Stock.Step.RoteStep
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Compare

/-! # Trailers for tomorrow -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

open _root_.CategoryTheory
variable {g : Focus O} {e : Spool f U}
variable {k : Mount e g} {r : Lens g} {a : O.Scope} {u : a.Open}


set_option backward.isDefEq.respectTransparency.types false in
/-- Evidence to produce year flashes and wind the apparatus,
except for static actor/echo hypotheses and price display on the
acceleration. -/
structure Trailer (d : O.Acc) (k : Mount e g) (r : Lens g) (u : a.Open) where
  reel : Pair.Reel (k.setup r u).player O.future
  same : Nonempty (reel.acc.untri ≅ d.h)
  tune : reel.TunesAll e.cast
  fast (i) : ∃ v : Flash reel e.cast ((k.setup r u).eye i), v.Upright

structure ProjectsForward (d : O.Acc) (P : Price O.C) : Prop where
  fits : O.future.MatchesNow (fun _ => P)
  disp : P.Display (O.future.nowPrice (fun _ => P) fits.priced) d.h

namespace Trailer
variable {d : O.Acc} (v : Trailer d k r u)

lemma ready [Stock.StepLaw] [Law.PortCriterion] (h : f.Bright) (bank : f.T.Bank f.regionSeed) :
    (k.setup r u).Ready v.reel e.cast where
  link p x := e.z.wr p x
  co := k.showpiece.coherent
  coeff := e.z.coherent
  real := (e.step.rote _ (fun _ => h.rote)).real e.z e.step.stock.essSurj
  exact x := by
    let p := k.showpiece.restrict (U.rankedDiagT f.H)
    intro X Y Z a' b t
    have map {X Y : O.C} (g' : X ⟶ Y) :
        ((k.setup r u).turn.right x).untri.map g' = (p.actor x).h.map g' :=
      p.actor_map x (O.C.packMor g')
    erw [map,map]
    exact (p.actor x).exact t
  current := h.current
  legal := e.legal _ bank
  tune := v.tune

variable [Stock.StepLaw] [Law.PortCriterion] [PowerAPI] [U.CI]

include v in
lemma powered (h : f.Bright) (bank : f.T.Bank f.regionSeed)
    {P : Price O.C} (disp : ProjectsForward d P)
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    {band : (r.album a).Band p} {b : Budget}
    (fit : band.Fits b P)
    {ψ : I → O.C → ℝ} {χ}
    (lit : ∀ i, Spark (k.showpiece.action.restrict (U.rankedDiagT f.H)) P (ψ i))
    (rise : Beckons d ψ χ) :
    Powered (f.bank U) ((k.setup r u).booth band b P).station χ :=
  Album.SetUp.powered (v.ready h bank)
    ⟨disp.fits,disp.disp.of_iso v.same.some.symm⟩ fit
    (fun _ => v.fast _) ⟨_,lit,fun Y X i =>
      rise Y X (i.map ((v.same.some.symm.app Y).trans ·))⟩

end Trailer

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
