module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pack
public import OAI.NumberTheory.Langlands.Defect
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
public import OAI.NumberTheory.Langlands.PhaseData.PhaseRel

/-!
# Packing on sheets

Conclusion `p.Packs` at a particular station and window.
Interface `Sparse.PackingAPI` (class Prop).

Both packs are canonical. The piece pack is an iso (gives a split).
The slot pack, refining it, is monic on each block and has an explicit bound
on defect via contacts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Real Incidence Sparse Restr
open scoped Ac

variable {V A G ι : Type}
variable {C : Ac.{0}} [Abel C] [Measured C]

namespace Restr.PlaceDiagram

variable [Fintype ι] (p : PlaceDiagram C A G) (n : ℝ) (z : Station A)
variable (Q : Meshed G ι) (P : PhaseData G) (l t : ℝ)

/-- The piece split is characterized by its blocks. -/
def PieceSplit (S : Split (p.slab z.x l t) (Q.Piece P)) : Prop :=
  ∀ i, S.block i = p.piece z Q P l t i

/-- Properties of the packs on a window (with n slab weight). -/
structure Packs : Prop where
  -- Pieces
  piecePack_iso : (p.piecePack z Q P l t).IsIso
  piece_mono (i) : ((p.pieceEmit z Q P i).seg l t).Monic
  exists_pieceSplit : ∃ S, p.PieceSplit z Q P l t S
  age_len {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (len C).sb (p.age z Q P l t s) = n * (t - l) * (s * z.H)
  age_mono : MonotoneOn (p.age z Q P l t) (Set.Icc 0 1)
  age_inf {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) (i) :
    p.age z Q P l t s ⊓ p.piece z Q P l t i = p.pieceAge z Q P l t s i
  age_stable {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) {S}
      (hS : p.PieceSplit z Q P l t S) :
    S.Stable (p.age z Q P l t s)
  -- Slots
  slot_mono (i) : ((p.slotEmit z Q i).seg l t).Monic
  slot_len (i) :
    len C (p.slotJet z Q i l t) = n * (t - l) * Q.highMass z.H i
  slot_total : len C (p.slotLayout z Q l t).obj = n * (t - l) * z.H
  slot_defect {b} (hb : P.ContactLE Q.S b) :
    (p.slotLayout z Q l t).defect (len C) ≤
      100 * n * z.H * Q.highOrd z.H * b * exp Q.I.hi
  slot_age {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let A := p.joint z.hub (fun _ => s * Q.highOrd z.H) Q.slotBand z.x l t
    A ≤ p.age z Q P l t s ∧
      (len C).sb (p.age z Q P l t s) ≤ (len C).sb A + (p.slotLayout z Q l t).defect (len C)
  slot_le (i) :
    ((p.slotEmit z Q i).seg l t).range ≤ p.piece z Q P l t (Q.pieceOf P i)
  slot_refines {S} (hS : p.PieceSplit z Q P l t S) :
    (p.slotLayout z Q l t).Refines (len C) S.layout (Q.pieceOf P)
      (2 * (p.slotLayout z Q l t).defect (len C))

variable {p n z Q P l t}

@[no_expose] def Packs.split (h : p.Packs n z Q P l t) : Split (p.slab z.x l t) (Q.Piece P) :=
  h.exists_pieceSplit.choose

theorem Packs.pieceSplit (h : p.Packs n z Q P l t) :
    p.PieceSplit z Q P l t h.split :=
  h.exists_pieceSplit.choose_spec

variable [Fintype A]

/-- Inputs for packing. -/
structure SheetBase (W : World V A G) (v : V) (p : PlaceDiagram C A G)
    (n : ℝ) (P : PhaseData G) : Prop where
  phase : P.Valid
  ultra : P.Ultrametric
  span : 1 / 10 ≤ W.span
  weight : 0 < n
  basic : p.Basic W v n
  wild : p.Wild W v P n

/-- Packings at one station, including complementarity between sheets.
Invariant under changing f, k with the sheet. -/
structure PacksAll (p : PlaceDiagram C A G) (n : ℝ) (z : Station A)
    (P : PhaseData G) : Prop where
  packs {ι : Type} [Fintype ι] {Q : Meshed G ι} {f k} (h : Q.Sheet P f k) {l t}
      (hlt : l ≤ t) : p.Packs n z Q P l t
  age_isCompl {ι κ : Type} [Fintype ι] [Fintype κ]
      {Q : Meshed G ι} {f k} (h : Q.Sheet P f k)
      {Q' : Meshed G κ} {f' k'} (h' : Q'.Sheet P f' k')
      (disj : Disjoint (P.support Q.S) (P.support Q'.S))
      {l t} (hlt : l ≤ t) {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsCompl (p.age z Q P l t s) (p.age z Q' P l t (1 - s))

end Restr.PlaceDiagram

/-- Packing theorem. -/
class Sparse.PackingAPI : Prop where
  packsAll {V A G : Type} [Fintype A] [Finite G] [Nonempty G]
      {C : Ac.{0}} [Abel C] [Measured C]
      {W : World V A G} {v} {p : PlaceDiagram C A G} {n P} :
    PlaceDiagram.SheetBase W v p n P → ∀ {z}, Station.Ok z W v → p.PacksAll n z P

end OAI.NumberTheory.Langlands.WeightMonodromy
