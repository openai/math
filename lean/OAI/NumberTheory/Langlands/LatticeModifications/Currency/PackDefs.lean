module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pack

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

/-!
# Stamping the booths

Validity of a ledger requires coverage of observations at common prices
(`Hall.Covers`). Here we work on coverage in a *packed* ledger.
To obtain coverage assume tensor exact (both systems) and a good original hall.
Then in the `Rooms` criterion, one supplies stamps for individual panels:
for each observation needed, find a panel with that observation (up to
isomorphism) among its points, and assign mint slots and small-wire arrows
on that panel (across finitely many requests, use a common price; see
`Fits` for the conditions on these data). Such a panel gives a good
booth in the hall obtained from the packed mint. Since a packed
observation is one original observation or a sum of finitely many, it can then be spanned
as required. There's also a second route (`by_booths`) using one price and
exhibiting each mint slot among the terms of the batch at a label of some
good booth there.
-/

variable {R S E : Ac.{0}} [Tensor R] [Abel R] [Measured R]
  [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {t : Tax R S} {s : Pocketlet T r} {v w : Venue.{0} d r}

namespace Mint

variable {ι : Type} {a : ι → ℕ} {p : Panel a}

/-- Slots and downstairs arrows for a mosaic. Their match with the
upstairs arrows is the condition `Issued`. -/
structure Stamp (x : Mint.{0,0} t (s.shrink v)) (m : Mosaic v.hall p) where
  slot : p.Point → x.ix
  which : x.idx ∘ slot = m.tile
  arrow (u : p.Test) (k : ℕ) (j : u.Layer (k+1)) (i : u.Layer k) :
    Mor (x.wire (slot (u.pt i))) (x.wire (slot (u.pt j)))

namespace Stamp

variable {x : Mint.{0,0} t (s.shrink v)} {m : Mosaic v.hall p}
variable (σ : x.Stamp m)

def twist (q : p.Point) :
    IsoA (F (t (x.wire (σ.slot q)))) (F (v.hall.wire (m.tile q))) :=
  cast (congrArg (fun i => IsoA _ (F (v.hall.wire i))) (congrFun σ.which q))
    (x.twist (σ.slot q))

def Issued : Prop :=
  ∀ u k j i,
    (σ.twist _).hom ≫ₐ F.map (m.printArrow u k j i) =
    F.map (t.map (σ.arrow u k j i)) ≫ₐ (σ.twist _).hom

variable [Finite ι] (b : Budget) (P : Price v.cat)

structure Fits : Prop where
  issued : σ.Issued
  passes : m.Passes
  projects : (m.raster.screen b).Projects P

/-- Observation part, indexed via stamp (transport of m.raster). -/
abbrev raster : Raster p v.cat E where
  view := v.hall.view ∘ x.idx ∘ σ.slot
  edge := by
    erw [σ.which]
    exact m.edge

@[implicit_reducible]
def booth : Booth x.pack.lodge.down where
  shape := p.format b
  price := P
  idx l := Batch.sum fun i => σ.slot (Panel.entry b l i)
  edge u k := bipro.matrix (σ.arrow u k)
  move := (σ.raster.screen b).edge

theorem booth_screen : (σ.booth b P).screen = m.raster.screen b := by
  rcases m with ⟨tile,edge,printArrow⟩
  rcases σ with ⟨slot,which,arrow⟩
  change _ = tile at which
  subst tile
  rfl

theorem booth_idx : x.pack.idx ∘ (σ.booth b P).idx = (m.booth b P).idx := by
  rcases m with ⟨tile,edge,printArrow⟩
  rcases σ with ⟨slot,which,arrow⟩
  change _ = tile at which
  subst tile
  rfl

end Stamp

/-- A stamped test sees the asked-for observation as a tile (up to iso). -/
inductive Site (x : Mint.{0,0} t (s.shrink v)) (P : Price v.cat) (i : x.ix) : Prop
  | of_stamp {ι : Type} [Finite ι] {a : ι → ℕ} {p : Panel a} {m : Mosaic v.hall p}
      {σ : x.Stamp m} {b : Budget} (fit : σ.Fits b P) (q : p.Point)
      (iso : AI (v.hall.view (x.idx i)) (v.hall.view (m.tile q)))

theorem Stamp.Fits.site [Finite ι] {x : Mint.{0,0} t (s.shrink v)}
    {m : Mosaic v.hall p} {σ : x.Stamp m} {b : Budget} {P : Price v.cat}
    (fit : σ.Fits b P) (q : p.Point) {i : x.ix}
    (iso : AI (v.hall.view (x.idx i)) (v.hall.view (m.tile q))) : x.Site P i :=
  .of_stamp fit q iso

def Rooms (x : Mint.{0,0} t (s.shrink v)) : Prop :=
  ∀ g : Finset x.ix, ∃ P, ∀ i ∈ g, x.Site P i

end Mint

variable {M : Type} {x y u : Venue.{0} d r}

namespace Ledger

structure Fiscal (l : Ledger.{0,0} t s x y u M) (Dx : Deal x.hall y.hall M)
    (Du : Deal y.hall u.hall M) : Prop where
  xcovers : l.X.pack.lodge.down.Covers
  ycovers : l.Y.pack.lodge.down.Covers
  ucovers : l.U.pack.lodge.down.Covers
  closed : Bank.Closed l.bank
  ordinary : l.X.Swivels l.Y l.ordinary (s.deal Dx)
  paid : l.Y.Swivels l.U l.paid (s.deal Du)
  credit i j ω : l.bank (l.ordinary.ker i j ω) 0
  paid_credit i j ω : l.bank (l.paid.ker i j ω) 0

end Ledger

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
