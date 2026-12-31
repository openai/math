module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Diviner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.Cup.Tally

/-!
# Calibrated leaf computation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open Topology.Langlands

open _root_.CategoryTheory MeasureTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k] {S : Shape R}

def Resolves {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
    {O : Space k} {G : GD O} {d : ℤ} (μ : Cup.Degree G d) : Prop :=
  ∀ {X : Space k} {H : GD X} {f : X ⟶ O} {n ls},
    Cup.Ticket G d n H f ls →
    ∀ z : ECy X n, ∀ w, Cup.Tally μ H f ls z w ↔ μ.cup.app H f ls z = w

/-- Result for raw-atlas intersections. -/
structure RawSounding (S : Shape R) (l : ℕ) [NeZero l] : Prop where
  resolves : Resolves (S.rawDegree l)
  leaf {X : Space R.k} {H : GD X} {f : X ⟶ S.atlas l} :
    Cup.Stage (S.gd l) H f → DimLE X (S.overhead l) → IrreducibleSpace X.Pt →
      Calibration S f ∧
      ∀ (b : Badge S (baseAlg R.k)) (x),
      b.low l = f.app x →
      ∀ z : ECy X (S.overhead l),
        (S.rawDegree l).cup.app H f [] z =
          ↑(∑ᶠ y : {y // f.app y = b.low l}, S.wingNumber f z y) /
            R.Haar.real b.stabilizer

/-- Result for labelled intersections. -/
structure ScreenSounding {D : Setting R} {O : Layer S} [NeZero O.level]
    (r : Reading D O) (ν : D.Trace) : Prop where
  resolves : Resolves (r.rate ν)
  leaf {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} :
    Cup.Stage O.spAct.gd H f → DimLE X (S.overhead O.level) → IrreducibleSpace X.Pt →
      Calibration S (f ≫ O.spBase) ∧
      (∀ a, Finite {x // f.app (A := baseAlg R.k) x = a}) ∧
      ∀ (b : Badge S (baseAlg R.k)) (x),
      b.low O.level = (f ≫ O.spBase).app x →
      ∀ z : ECy X (S.overhead O.level),
        (r.rate ν).cup.app H f [] z =
          ν (r.wingSample b f z) / R.Haar.real b.stabilizer

structure Soundings (S : Shape R) : Prop where
  vol (b : Badge S (baseAlg R.k)) :
    IsCO b.stabilizer ∧ 0 < R.Haar.real b.stabilizer
  diviner : Diviner S
  raw (l : ℕ) [NeZero l] : RawSounding S l
  screen {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) {ν : D.Trace} :
    O.Valid → D.Balanced ν → ScreenSounding r ν

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
