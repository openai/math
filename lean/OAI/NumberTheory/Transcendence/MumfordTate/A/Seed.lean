module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSpec
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiBasis
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys

@[expose] public noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate Deep

variable {k : Type} [Field k] [ERep k]

/-- Data on a cell's Betti and de Rham bases.
Give the Betti basis by dual cycles; give the de Rham basis vectors,
via the algebraic cocycle representation. -/
def frameData {s : k →+* ℂ} {A : Cell (SchFT k)} [CellRep A] {i : ℤ}
    {n : Type} [ERep n] (f : A.Frames s i n) : ETask :=
  bettiBasis f.b ∧ₑ (INPUT a, getE (f.d a))

/-- Construction task. -/
def frameTask (s : k →+* ℂ) (A : Cell (SchFT k)) [CellRep A] (i : ℤ) : ETask :=
  SOME (n : ℕ) (f : A.Frames s i (Fin n)), getE n ∧ₑ frameData f

/-- Present X by a cell over k and frames. -/
def cellSeed (pp : PP) (s : k →+* ℂ)
    (K : IntermediateField ℚ ℂ) {n : Type} [DecidableEq n] [Fintype n] [ERep n]
    (X : Sys K n) : ETask :=
  SOME (A : DCell k) (i : ℤ) (f : A.obj.Frames s i n),
    getE A ∧ₑ getE i ∧ₑ ensureE (X = f.sys pp K) (frameData f)

/-- Input format for generators. -/
def geoSeed (pp : PP) : SysData :=
  fun K _ n _ _ _ X => SOME tag : Fin 3, getE tag ∧ₑ
    if tag = 0 then cellSeed pp (algebraMap ℚ ℂ) K X
    else if tag = 1 then cellSeed pp (algebraMap K ℂ) K X
    else ensureE (∃ e : Unit ≃ n, X = (tateSys.base bot_le).reindex e) idleE

/-- Basic data for the field on which the cell lives. -/
def cellBaseData (s : k →+* ℂ) : ETask :=
  enumField k ∧ₑ (INPUT x, exactC (s x))

/-- Frame construction and generator input corroboration. -/
class GeneratorInput : Prop where
  /-- Every number field here admits input data. -/
  numberField (K : IntermediateField ℚ ℂ) [NumberField K] : Can (nfData K)
  rat : Can (cellBaseData (algebraMap ℚ ℂ))
  base : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
    nfData K ⟶ₑ cellBaseData (algebraMap K ℂ))
  cell {k : Type} [Field k] [ERep k] (s : k →+* ℂ)
      (h : Can (cellBaseData s)) (A : Cell (SchFT k)) :
    ∃ _ : CellRep A, Can (cellData A)
  frames {k : Type} [Field k] [ERep k] (s : k →+* ℂ)
      (h : Can (cellBaseData s)) (A : Cell (SchFT k)) [CellRep A]
      (hA : Can (cellData A)) (i : ℤ) (n : Type) [Fintype n] [ERep n] (hn : Can (finData n))
      (f : A.Frames s i n) :
    Can (frameData f)
  construct : Can (ALL (k : Type) [Field k] [ERep k] (s : k →+* ℂ),
    cellBaseData s ⟶ₑ
    ALL (A : Cell (SchFT k)) [CellRep A], cellData A ⟶ₑ
      INPUT i, frameTask s A i)
  /-- Even construct de Rham basis to go with a supplied Betti basis. -/
  extend : Can (ALL (k : Type) [Field k] [ERep k] (s : k →+* ℂ),
    cellBaseData s ⟶ₑ
    ALL (A : Cell (SchFT k)) [CellRep A], cellData A ⟶ₑ
      INPUT i, ALL (n : Type) [Fintype n] [ERep n], finData n ⟶ₑ
        ALL b, bettiBasis b ⟶ₑ SOME f : A.Frames s i n,
          ensureE (f.b = b) (frameData f))

/-- Theorem A, geometric assertions. Also validity/completion for expressions,
period-input version and common capture result. -/
structure GeometricAlgorithm (pp : PP) : Prop where
  algorithm : GeoAlgorithm (Geometric pp) (geoSeed pp)
  byPeriod : GeoByPeriod (Geometric pp) (geoSeed pp)
  capture : GeoCapture (Geometric pp)

end OAI.NumberTheory.Transcendence.Effective
