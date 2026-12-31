module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Year
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Jacket at a record

The ambient graded coefficient algebra is globally static. The actor sees a
quotient by a graded ideal. Actual coefficients (gear) sit as a graded
subalgebra of this quotient. Thus we have the span needed by `Coat`.

This file is also the interface to jacket construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {K N : Ac.{0}} [Tensor K] [Tensor N]

namespace Graded

variable (F : TFun K N)
variable {G : Type} [AddCommGroup G]

private theorem nat₁ {X X' : K} (f : Mor X X') (Y : K) :
    F.map f ▷ₐ F Y ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ F.map (f ▷ₐ Y) := by
  rw [← F.mul_nat, F.map_aid]

private theorem nat₂ (X : K) {Y Y' : K} (g : Mor Y Y') :
    F X ◁ₐ F.map g ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ F.map (X ◁ₐ g) := by
  rw [← F.mul_nat, F.map_aid]

-- cf. Book.Valid.map
def moveAlong (R : Graded K G) : Graded N G where
  v x := F (R.v x)
  unit := F.unit.trans (F.iso R.unit)
  mul e := (F.mul _ _).hom ≫ₐ F.map (R.mul e)
  assoc p q r t := by
    simp only [wr_seq, wl_seq, Mor.seq_assoc]
    rw [raₐ% nat₁, raₐ% nat₂, ← F.map_seq, R.assoc p q r t, F.map_seq, raₐ% F.assoc,
      F.map_seq]
  braid p q := by
    rw [R.braid p q, F.map_seq, raₐ% F.braid]
  lunit _ := by
    rw [IsoA.trans_hom]
    change (F.unit.hom ≫ₐ F.map _) ▷ₐ _ ≫ₐ _ = _
    rw [wr_seq, Mor.seq_assoc, raₐ% nat₁, ← F.map_seq, R.lunit, F.lunit]
  runit _ := by
    rw [IsoA.trans_hom]
    change _ ◁ₐ (F.unit.hom ≫ₐ F.map _) ≫ₐ _ = _
    rw [wl_seq, Mor.seq_assoc, raₐ% nat₂, ← F.map_seq, R.runit, F.runit]

end Graded

open Supply Dust

abbrev Dust.Mill.columnBook (m : Mill N Badge) (T : Tray) :=
  T.colBook m.b m.r.book

abbrev Costumer.columns (E : Costumer K) (T : Tray) :=
  (E.mill T).columnBook T

def Costumer.ambient (E : Costumer K) (T : Tray) :=
  (E.columns T).grade T.kit.tokens

namespace Costume

variable {E : Costumer K} {S : Script}
variable (x : Costume E S) (a : S.Record)

abbrev backdrop (T : Tray) := (E.ambient T).moveAlong x.wire

def pigment := ((x.chart a).mill.columnBook a.tray).grade a.tray.kit.tokens

/-- Coat facts on a valid tray (an explicit argument, often shared between actors). -/
structure Jacket (T : Tray) where
  π : (x.backdrop T).Hom (x.pigment a)
  i : (x.gear a).Hom (x.pigment a)
  σ (g) : Mor ((x.pigment a).v g) ((x.backdrop T).v g)
  ρ (g) : Mor ((x.pigment a).v g) ((x.gear a).v g)
  σπ (g) : σ g ≫ₐ π.app g = aid _
  iρ (g) : i.app g ≫ₐ ρ g = aid _
  π_deg {A} : A ⊆ T.kit.tokens →
    ArrowEq (π.app (deg A)) ((x.chart a).col (T.cell A)).down
  σ_deg {A} : A ⊆ T.kit.tokens →
    ArrowEq (σ (deg A)) ((x.chart a).col (T.cell A)).up
  i_deg {A} : A ⊆ T.kit.tokens →
    ArrowEq (i.app (deg A)) ((x.weave a).inc (T.cell A))
  ρ_deg {A} : A ⊆ T.kit.tokens →
    ArrowEq (ρ (deg A)) ((x.weave a).retract (T.cell A))

variable {x a} {T : Tray}

def Jacket.coat (j : x.Jacket a T) : Coat (x.gear a) where
  B := x.backdrop T
  A := x.pigment a
  π := j.π
  i := j.i
  σ := j.σ
  ρ := j.ρ
  σπ := j.σπ
  iρ := j.iρ

/-- Availability hypothesis; the jacket constructed is unique on
`IsDeg` components by its `ArrowEq` properties. -/
def Garbed (x : Costume E S) (a : S.Record) (T : Tray) : Prop := Nonempty (x.Jacket a T)

def Garbed.jacket (h : x.Garbed a T) : x.Jacket a T := h.some

end Costume

class JacketKit : Prop where
  cols {K : Ac.{0}} [Tensor K] {m : Mill K Badge} {T : Tray} :
    T.Names → m.Valid T.badges → (m.columnBook T).Valid T.kit.tokens
  garbed {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
      {x : Costume E S} {a : S.Record} {T : Tray} :
    a.tray = T → T.Names → (E.mill T).Valid T.badges → (x.chart a).Valid T.badges →
      x.Garbed a T

end OAI.NumberTheory.Langlands.LatticeModifications
