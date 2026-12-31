module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Strict
public import OAI.NumberTheory.Langlands.LatticeModifications.Flame

/-!
# Reprinting: lights

A `Bound` original pencil has a faithful reprint. In `Power` (see
`Strict`) this meant matching line readings, naturally in both
the sections and the line category and with pins on the positive
identifications. Here we also ask for isomorphism as probe-valued
evaluations (comparing on H⁰). We don't further ask for compatibility
of these isomorphisms or enhancements.

On the other hand, dropping even the stencil coverage requirement
(`WeakBound`), we can still ask for literal reprinting (`Copy`): the
new packets and arrows use the exact same raw data. We get matching
live readings on seeds, not claiming comparison on all sections
in this case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax
open Bonus Emission PIT Supply FullTest _root_.CategoryTheory DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {σ τ : Type} {d : σ → ℕ} {g : τ → ℕ}

variable (P : Port K T)

inductive WeakBound (π : (I → Tokens) → Prop) (p : P.x.Buttons) (s : ℕ → ℕ) :
    {σ : Type} → {d : σ → ℕ} → Rule P d → Prop
| day {σ : Type} [Finite σ] {L : Daylot σ}
    (ok : L.Ok P.F s)
    {z : P.x.Floatwheel p P.m L} (ready : z.Ready P.U P.F) (budget : π z.atlas.whole) :
    WeakBound π p s z.ruler
| cut {σ τ : Type} {d : σ → ℕ} {g : τ → ℕ} {r : Rule P d}
    (j : Line ℚ g ⥤ Line ℚ d) (add : j.Additive) (k : Keeps j)
    (h : WeakBound π p s r) :
    WeakBound π p s (coast j r)

structure Copy (π : (I → Tokens) → Prop) (r : Rule P d) : Prop extends Print P π r where
  add : acts.line.Additive
  koszul : Koszul _ acts.line

variable {P} {π : (I → Tokens) → Prop} {p : P.x.Buttons} {s : ℕ → ℕ} {r : Rule P d}

omit [Serre.Available] in
theorem Bound.weak (h : Bound P π p s r) : WeakBound P π p s r := by
  induction h with
  | day ok _ _ ready budget => exact .day ok ready budget
  | cut j add k _ ih => exact .cut j add k ih

omit [Serre.Available] in
theorem Bound.cabled (h : Bound P π p s r) : Cabled P p s r := by
  induction h with
  | day ok cov ent ready _ => exact Cabled.day ok cov ent ready
  | cut j add k _ ih => exact Cabled.cut j add k ih

theorem Receipt.copy (h : Receipt P π s r) : Copy P π r := ⟨h.toPrint,h.add,h.koszul⟩

namespace Copy

variable (h : Copy P π r)

def issue [Finite σ] {v} (c : r.Calibrated P.bill.edict v) :
    (stock P π).test.Pencil d v where
  f := h.acts.line
  add := h.add
  rank := c.rank
  label := c.label
  koszul := h.koszul

section

variable [Fintype σ] {v : Lab.Stencil σ P.F}
    (c : r.Calibrated P.bill.edict v)

def film :
    ((small P).film c.pencil).Match ((studio P π).film (h.issue c)) :=
  h.toPrint.satin

def flip :
    ((studio P π).film (h.issue c)).Match ((small P).film c.pencil) where
  live := id
  iso _ _ _ := Iso.refl _
  test i _ _ f a b := (Category.comp_id _).trans
    ((h.shared i f a b).trans (Category.id_comp _).symm)
  edge _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

end

include h in
theorem cut (j : Line ℚ g ⥤ Line ℚ d) (add' : j.Additive) (k : Keeps j) :
    Copy P π (coast j r) where
  runs := {
    accepts t := h.runs.accepts (j.obj t)
    go f := h.runs.go (j.map f)
    id t := (j ⋙ r.pipe _ h.runs).map_id t
    comp f g := (j ⋙ r.pipe _ h.runs).map_comp f g
  }
  acts := {
    allowed t := h.acts.allowed (j.obj t)
    go f := h.acts.go (j.map f)
    id t := (j ⋙ h.acts.line).map_id t
    comp f g := (j ⋙ h.acts.line).map_comp f g
  }
  shared i _ _ f := h.shared i (j.map f)
  add := by
    have := h.add
    exact inferInstanceAs (j ⋙ h.acts.line).Additive
  koszul := k _ _ _ h.koszul

end Copy

structure Selvedge (P : Port K T) (p : P.x.Buttons) (s : ℕ → ℕ) : Prop extends Power P p s where
  arsenal : (stock P FullTest.free).Arsenal s
  copy {π : (I → Tokens) → Prop} {σ : Type} {d : σ → ℕ} {r : Rule P d} (arm : (stock P π).Arsenal s)
    (l : WeakBound P π p s r) : Copy P π r
  light [CanvasLaw] {π : (I → Tokens) → Prop} {σ : Type} [Fintype σ] {d : σ → ℕ} {r : Rule P d} (arm : (stock P π).Arsenal s)
    (b : Bound P π p s r) {v} (c : r.Calibrated P.bill.edict v)
    {Y : Mint P.heart} (y : Y.Good 1) {m e} (ce : e.Certified)
    {z : P.Sibling m e} (w : P.Monitor s Y π z) :
    Nonempty ((P.bill.studio.look Y P.F.cone m ≫ c.pencil.light Y.metal).h ≅
      (w.flame ((trimmed arm b).issue c)).h)

end OAI.NumberTheory.Langlands.LatticeModifications.Coax
