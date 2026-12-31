module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed.Sheet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack
public import OAI.NumberTheory.Langlands.LayoutBipro

/-!
# Slot and piece packs at a station

Local at a single place, horizontal position. Slab windows by endpoints as in
`PlaceDiagram`. At order determined by width, slots pack by individual jet maps;
pieces pack by stacks instead.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Incidence Restr
open scoped Ac

variable {A G ι : Type}

/-- Stack corresponding to a piece. -/
def Incidence.Meshed.stack (Q : Meshed G ι) (P : PhaseData G) (i : Q.Piece P) : Stack G :=
  ⟨(Q.cell i.1).lo, (Q.cell i.1).hi, P.fiber Q.S i.2⟩

@[simp] theorem Incidence.Meshed.band_stack (Q : Meshed G ι) (P : PhaseData G) (i : Q.Piece P) :
    (Q.stack P i).band = Q.pieceBand P i := rfl

namespace Sparse

/-- Local width, position, and hub. -/
structure Station (A : Type) where
  H : ℝ
  x : A → ℝ
  hub : ℝ

/-- Station hypotheses. -/
structure Station.Ok {V : Type} [Fintype A] (z : Station A) (W : World V A G) (v : V) : Prop where
  H_nonneg : 0 ≤ z.H
  width : width z.x = z.H
  hub : z.hub = W.hub v z.x

end Sparse

namespace Restr.PlaceDiagram

open Sparse

variable {C : Ac} (p : PlaceDiagram C A G) (z : Station A) (Q : Meshed G ι) (P : PhaseData G)

/-- Source for a slot. -/
abbrev slotJet (i : Q.Vert) : Win C :=
  p.jet z.hub (Q.highOrd z.H) (Q.slotBand i)

/-- Source for a piece. -/
abbrev pieceJet (i : Q.Piece P) : Win C :=
  p.jet z.hub (Q.highOrd z.H) (Q.pieceBand P i)

abbrev slotEmit (i : Q.Vert) : Mor (p.slotJet z Q i) (p.slab z.x) :=
  p.emit z.hub (Q.highOrd z.H) (Q.slotBand i) z.x

abbrev pieceEmit (i : Q.Piece P) : Mor (p.pieceJet z Q P i) (p.slab z.x) :=
  p.emit z.hub (Q.highOrd z.H) (Q.pieceBand P i) z.x

variable [Fintype ι] (l t : ℝ)

/-- Packs, on a window. -/
def slotPack : Mor (bipro fun i => p.slotJet z Q i l t) (p.slab z.x l t) :=
  bipro.desc fun i => (p.slotEmit z Q i).seg l t

def piecePack : Mor (bipro fun i => p.pieceJet z Q P i l t) (p.slab z.x l t) :=
  bipro.desc fun i => (p.pieceEmit z Q P i).seg l t

def slotLayout [Abel C] : Layout (p.slab z.x l t) Q.Vert :=
  ⟨_, bipro.split _, (p.slotPack z Q l t).asRel⟩

variable [Abel C]

/-- Piece block. -/
def piece (i : Q.Piece P) : Sb (p.slab z.x l t) :=
  ((p.pieceEmit z Q P i).seg l t).range

/-- Age prefix within a piece, by emitting directly with lower order. -/
def pieceAge (s : ℝ) (i : Q.Piece P) : Sb (p.slab z.x l t) :=
  ((p.emit z.hub (s * Q.highOrd z.H) (Q.pieceBand P i) z.x).seg l t).range

/-- Whole age prefix. -/
def age (s : ℝ) : Sb (p.slab z.x l t) :=
  Finset.univ.sup (p.pieceAge z Q P l t s)

open Classical in
/-- Sum of pieces on a set of cells. -/
def cells (u : Set ι) : Sb (p.slab z.x l t) :=
  (Finset.univ.filter (fun i : Q.Piece P => i.1 ∈ u)).sup (p.piece z Q P l t)

end Restr.PlaceDiagram

end OAI.NumberTheory.Langlands.WeightMonodromy
