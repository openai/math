module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.PackDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint.Combo
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint.Houses
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Drop

/-!
# Station on a stamped grid via ordinary batching (P4 Gauges)

On a stamp, the chosen gauge at each point represents the
canonical wire; compatibility is checked individually.
`dress` is the mosaic on slots with those representatives,
using the stamp arrows.
Its booth uses ordinary Hall batching (direct sum readings etc.).
Here we align it with the booth coming from currency packing,
which is how we'll call the transplant solver.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint

open CategoryTheory.Langlands

open Pair
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {R S E : Ac.{0}} [Tensor R] [Abel R] [Measured R]
  [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {t : Tax R S} {s : Pocketlet T r} {v : Venue.{0} d r}

theorem down_batch_good [TensorExact R] [TensorExact S] (x : Mint.{0,0} t (s.shrink v))
    (hv : v.hall.Good) :
    x.lodge.down.batch.Good := by
  rw [← x.pack_down]
  exact x.pack.lodge.good (x.packUp hv)

namespace Stamp

variable {ι : Type} {n : ι → ℕ} {p : Panel n}
variable {x : Mint.{0,0} t (s.shrink v)} {m : Mosaic v.hall p} (σ : x.Stamp m)

abbrev dress : Mosaic x.lodge.down p where
  tile := σ.slot
  edge := σ.raster.edge
  printArrow := σ.arrow

theorem dress_passes (issue : σ.Issued) (passes : m.Passes) :
    σ.dress.Passes := by
  rcases m with ⟨tile, edge, print⟩
  rcases σ with ⟨slot, which, arrow⟩
  change _ = tile at which
  subst tile
  intro u k j i
  exact x.style_edge (arrow u k j i) (print u k j i) (issue u k j i) (passes u k j i)

theorem dress_station [Finite ι] (b : Budget) (P : Price v.cat) :
    (σ.dress.booth b P).station = (σ.booth b P).station :=
  congrArg (Station.mk _ _ _ _ _ _) (funext fun _ => (x.pack_compare _).symm)

variable [TensorExact R] [TensorExact S] [Finite ι] (b : Budget) (P : Price v.cat)

theorem dress_good (hv : v.hall.Good) (pass : σ.dress.Passes)
    (proj : (σ.dress.raster.screen b).Projects P) :
    (σ.dress.booth b P).Good := by
  -- As Mosaic.good, with batch-good in place of adapted.
  refine Booth.good _ (x.down_batch_good hv) proj ?_
  intro a u k
  change p.Test at u
  exact Bus.edge_sum
    (fun i => x.lodge.down.bus (σ.slot (u.pt i)))
    (fun j => x.lodge.down.bus (σ.slot (u.pt j)))
    (σ.arrow u k) (σ.dress.edge u k) (pass u k) a

theorem good_of_dress (hv : v.hall.Good) (pass : σ.dress.Passes)
    (proj : (σ.dress.raster.screen b).Projects P) :
    (σ.booth b P).Good := by
  show (σ.booth b P).station.Good
  rw [← σ.dress_station]
  exact σ.dress_good b P hv pass proj

end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint
