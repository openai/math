module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pocketlet.Shrink
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Drop

/-!
# A common positive lift across grids

Fix an upstairs offer (e.g., any lift against the frozen spectator,
by upstairs goodness). Given a change of gauge for that spectator,
rotate it into the *original* pocket and precompose the offer arrows.
The result works irrespective of which other lines are being used,
or how small a pocket they would require (pocket shrinking is to fit
many gauges simultaneously). Here we're assuming gauges satisfy
`Swivels` on the selected grids.

We follow `Swivels.pulse` from `GaugeAPI`; the point
here is that neither the spin nor
naturality for its action on the original venue requires moving into
the smaller pocket.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Palette

open Pair
open scoped Ac

universe u v k l

set_option backward.isDefEq.lazyProjDelta false

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  [Tensor R] [Abel R] [Measured R]
  {F : AF S E} {A : Active F} {T : Store.{0}}
  {d : Stored T A} {r : T.Region}
  {t : Tax R S} {M : Type}

def gear (br : T.Bank r) {P Q : S} (α : IsoA (F P) (F Q)) :
    IsoA (Pocket.passive d r P) (Pocket.passive d r Q) :=
  Pocket.package (d.moveIso br.choose α) ((d.supports_move ..).mono br.choose_spec)

def steer (x : Venue.{u} d r) (br : T.Bank r) {P Q : S} (α : IsoA (F P) (F Q)) :
    IsoA (x.hall.w P) (x.hall.w Q) :=
  x.stage.cast.iso (gear br α)

variable {x : Venue.{u} d r} {y : Venue.{v} d r}
  {s : Pocketlet T r} {D : Deal x.hall y.hall M}
  {X : Mint.{u, k} t (s.shrink x)} {Y : Mint.{v, l} t (s.shrink y)}
  {a : Deal X.lodge.down Y.lodge.down M}

private theorem pulse (br : T.Bank r)
    (h : X.Swivels Y a (s.deal D)) :
    Pulse X.lodge Y.lodge (s.deal D) a (fun j => steer x br (Y.twist j)) where
  mass := h.mass
  ker i j ω := by
    let g := (gear (d := d) br (Y.twist j)).hom
    have move : (A.map (X.twist i).hom g.1).push (F.sub (t.liftCut (a.ker i j ω))) =
        F.sub (D.ker (X.idx i) (Y.idx j) ω) := by
      simpa only [d.move_one] using! (h.test i j ω).push 1 br.choose
    let k := X.idx i
    change ((x.stage.cast.seq (x.stage.view k)).map g).push
      (((A.wr (X.twist i).hom _) ≫ₐ (x.stage.run k _).hom).push _) =
      (x.stage.run k _).hom.push _
    erw [← move, ← Mor.seq_push, Mor.seq_assoc, ← Mor.seq_push, Active.map, Mor.seq_assoc,
      ← (x.stage.read k).natural g]
    rfl

variable [GeneralizedBooleanAlgebra M]

/-- The same target and steered arrows work in every such grid pair. -/
theorem offered (br : T.Bank r) (hx : x.hall.Good)
    (h : X.Swivels Y a (s.deal D))
    {j : Y.ix} {u : D.OfferAt (Y.idx j)} {Ω}
    (hu : D.Offered Ω u) :
    a.Offered (j := j) Ω
      ⟨u.tgt, fun b => (steer x br (Y.twist j)).hom ≫ₐ u.arrow b⟩ := by
  let u' : (s.deal D).OfferAt (Y.idx j) := ⟨u.tgt, u.arrow⟩
  have hh : (s.deal D).Offered Ω u' := ⟨hu.pos, hu.assembly⟩
  exact (pulse br h).offered (j := j) (X.up_good (s.hall_good hx)) hh

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Palette
