module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

/-!
# Moving a pair of kernels along a comparison

We provide for every target viewer a source viewer, with eye-wire change and
square witnessing how the viewer comparison reads at the seed (all
spectators). And compatibility: in the gauges given by these wire changes,
the kernels read back as the source kernels.

No price condition here; attach this to the specific `go` you need.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u u'

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}

set_option backward.isDefEq.respectTransparency.types false in
structure Spread (v w : Venue.{u} d r) (go : AF v.cat.ac w.cat.ac) where
  pick : w.ix → v.ix
  gauge (i) : IsoA (F (w.hall.wire i)) (F (v.hall.wire (pick i)))
  seed : AI (v.hall.w.seq go) w.hall.w
  read (i) : AI (v.hall.view (pick i)) (go.seq (w.hall.view i))
  spectate (i a) :
    A.wr (gauge i).hom a ≫ₐ ((v.hall.atom (pick i)).run a).hom ≫ₐ ((read i).app _).hom ≫ₐ
      (w.hall.view i).map (seed.app a).hom = ((w.hall.atom i).run a).hom

structure Spread.Paired {v w : Venue.{u} d r} {v' w' : Venue.{u'} d r} {go go'} {M : Type}
    (p : Spread v w go) (q : Spread v' w' go')
    (c : Deal v.hall v'.hall M) (b : Deal w.hall w'.hall M) : Prop where
  test (i j ω) : Swivel d (p.gauge i) (q.gauge j)
    (F.sub (b.ker i j ω)) (F.sub (c.ker (p.pick i) (q.pick j) ω))
  mass (i j) : b.mass i j = c.mass (p.pick i) (q.pick j)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
