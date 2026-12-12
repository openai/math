module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Double
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Trail

/-!
# Leakage of the doubled gate

*Arithmetic estimates* H4d (December 9). Quantitative rather than little-o notation.
`DoubleLeakage` is the packaged claim.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Filter ShiftedLattice CompositeHeights SurfaceEnergy.JetCost

section
variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}]
  {X Y : ThermalReg W.thermalScale}

/-- Averages over target dimension (includes mode dimension). -/
structure Bares (x : LocusState W X) (y : LocusState W Y) (A : PMat Y X) (a : ℝ) : Prop where
  src : Ample x
  tgt : Ample y
  easy : Easy X Y A
  bound : sLeak x y A ≤ a

abbrev shell (x : LocusState W X) (M : ThermalReg W.thermalScale) := x ⊠ sOrigin W M

abbrev Twin {w : ThermalScale ι} (M : ThermalReg w) := ThermalReg.const w Bool ◇ M

/-- A trajectory from x to y, composite matrix A, at most n steps,
all steps having leakage at most a. -/
abbrev Flight (x y : LocusState W X) (A : PMat X X) (n : ℕ) (a : ℝ) :=
  Trail (fun x y f => Bares x y f a) n x y A

variable (W)

open scoped Matrix.Norms.L2Operator

structure LeakageLaw : Prop where
  /-- Using state x on X, with a trivial mode factor on M. -/
  mode {X : ThermalReg W.thermalScale} {x : LocusState W X} (hx : Ample x) (M : ThermalReg W.thermalScale) :
    Ample (shell x M)
  /-- Relabel rows and columns independently. -/
  relabel {X Y : ThermalReg W.thermalScale} {x : LocusState W X} {y : LocusState W Y} {A : PMat Y X}
      (hx : Ample x) (hy : Ample y) (h : Easy X Y A)
      (p : ∀ i, X i ≃ X i) (q : ∀ i, Y i ≃ Y i) :
    let B := fun i => Matrix.reindex (q i) (p i) (A i)
    let x' := run (MatrixIso.perm p) x
    let y' := run (MatrixIso.perm q) y
    Ample x' ∧ Ample y' ∧ Easy X Y B ∧ sLeak x' y' B = sLeak x y A
  /-- A permutation step has leakage given by the gap, hence bounded by distance. -/
  perm {X Y : ThermalReg W.thermalScale} {x : LocusState W X} {y : LocusState W Y}
      (hx : Ample x) (hy : Ample y) (p : ∀ i, X i ≃ Y i) :
    let g := MatrixIso.perm p
    sLeak x y g.mat = gap (run g x) y ∧ Bares x y g.mat (dist (run g x) y)
  /-- Double two loops (not necessarily inverse).

  `a` bounds leakage of *each* step (both loops).
  Output leakage and both gaps equal and bounded by
  `n * a + m * a / 2`; the gate and inverse
  have bounded scaled log norm in the cloud limit.
  -/
  pair {X M : ThermalReg W.thermalScale} {x : LocusState W X} (hx : Ample x)
      {a} (ha : 0 ≤ a)
      {n m} {A B : PMat (X ◇ M) (X ◇ M)}
      (hA : Flight (shell x M) (shell x M) A n a)
      (hB : Flight (shell x M) (shell x M) B m a) :
    let T := X ◇ Twin M
    let U i := double (A i) (B i)
    let V : PMat T T := fun i => (U i).val
    let y := shell x (Twin M)
    let l := sLeak y y V
    Bares y y V (n * a + m * a / 2) ∧
    0 ≤ l ∧
    (∀ {ε R : ℝ}, 0 < ε → 0 < R →
      a ≤ (ε / ((n : ℝ) + (m : ℝ) / 2 + 1)) * R → l < ε * R) ∧
    (∃ r, ∀ᶠ i in W.U,
      |W.thermalScale.temp i * Real.log ‖V i‖| ≤ r ∧
      |W.thermalScale.temp i * Real.log ‖((U i)⁻¹).val‖| ≤ r) ∧
    (∃ d : MatrixIso T T, d.mat = V) ∧
    ∀ d : MatrixIso T T, d.mat = V →
      vol (run d y) = vol y ∧ gap (run d y) y = l ∧ gap y (run d y) = l

end

def DoubleLeakage : Prop :=
  ∃ (_ : Sound) (_ : HasCellAction) (_ : Stabilize.{1,1}),
    ∀ {ι : Type} (W : Env ι), LeakageLaw W

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
