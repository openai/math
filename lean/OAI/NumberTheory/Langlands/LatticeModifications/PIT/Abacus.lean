module
public import OAI.NumberTheory.Langlands.AF.InRoll

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ruler
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite

/-! # Film from stamp and reel -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory Probe DG

variable {I : Type}

/-- A stamp and a ruler (reel with tag witnesses). -/
structure Abacus (M : Machine I) (D T : Type) [SmallCategory T] where
  stamp : Stamp M
  ruler : Ruler M D T

namespace Abacus

variable {M : Machine I} {D T ι : Type} [AddCommGroup D]

section

variable [SmallCategory T] (a : Abacus M D T) (B : Playbill M D ι)

def start (x : B.seeds.Obj) : Sheet M.N D :=
  a.stamp.sheet D * B.grove.sheet x

def plate (x : B.seeds.Obj) (t : T) : Sheet M.N D :=
  a.start B x * a.ruler.sheet t

def nav (x : B.seeds.Obj) {t u} (f : t ⟶ u) :
    MX M (a.plate B x t).box (a.plate B x u).box :=
  (a.ruler.reel.map f).wl _

def stroke {x y} (e : B.seeds.edge x y) (t) :
    MX M (a.plate B x t).box (a.plate B y t).box :=
  ((B.grove.mx _ e).wl a.stamp.batch).wr _

/-- The roll, with preferred live domain given by plate positivity. -/
def roll : Roll B.seeds T B.reader.heart.C where
  live x t := B.edict.head.Live (a.plate B x t).tag
  obj x t := B.reader.obj (a.plate B x t)
  map x {_ _} f := B.reader.map _ _ (a.nav B x f)
  stroke e t := B.reader.map _ _ (a.stroke B e t)


variable {G : Graph}

/-- Scaled stamp sitting after the indicated seeds and packets. No need
to sit after *all* packet or seed stocks. -/
structure Placed (r : ℝ) (f : G.Map B.seeds) : Prop where
  pos : 0 < r
  scaled : a.stamp.Scaled B.edict.st r
  packet (t) : a.stamp.Fits B.edict.st (a.ruler.reel.packet t)
  seed (v) : a.stamp.Fits B.edict.st (B.grove.sheet (f.obj v)).box

theorem Placed.pre {a : Abacus M D T} {B : Playbill M D ι} {r} {f : G.Map B.seeds} (h : a.Placed B r f)
    {H : Graph} (g : H.Map G) : a.Placed B r (g.comp f) :=
  ⟨h.pos, h.scaled, h.packet, fun v => h.seed (g.obj v)⟩

end

variable {σ : Type} [Finite σ] {d : σ → ℕ}
    (a : Abacus M D (Line ℚ d)) (B : Playbill M D ι) {G : Graph}

/-- Inputs for feeding a covering (or restricted-face) line pencil with
the given roll at the given scale, on the given seeds. -/
structure Valid (s : Lab.Stencil σ ι) (r : ℝ) (f : G.Map B.seeds) : Prop
    extends a.Placed B r f where
  calibrated : a.ruler.Calibrated B.edict s

end Abacus
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

namespace Abacus

variable {T : Type} [SmallCategory T]

/-- Restore the standard permanent stamp. -/
def reset (a : Abacus M D T) (B : Playbill M D ι) : Abacus M D T :=
  ⟨B.stamp, a.ruler⟩

/-- Switch to the requested stamp via `F`. -/
abbrev Switch (a : Abacus M D T) (B : Playbill M D ι)
    {G : Graph} (f : G.Map B.seeds)
    (F : AF B.reader.heart.C B.reader.heart.C) :=
  ((((a.reset B).roll B).pre f).post F.inRoll).Match ((a.roll B).pre f)

end Abacus

namespace Playbill

/-- Production with arbitrary scaled-stamp switches.
For each request, on any seeds admitting the stamp,
the receipt agrees with the permanent-stamp one transformed
by a length-scaled coefficient-change. -/
structure Polished (B : Playbill M D ι) (L : Lab ι) (b : ℕ) : Prop
    extends B.Production L b where
  switch {T : Type} [SmallCategory T] {G : Graph} {a : Abacus M D T} {r}
      {f : G.Map B.seeds} :
    a.ruler.Runs B.edict → a.Placed B r f →
    ∃ F, F.Scales r ∧ Nonempty (a.Switch B f F)

end Playbill
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
