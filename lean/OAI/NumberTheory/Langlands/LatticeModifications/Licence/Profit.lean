module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Lease
public import OAI.NumberTheory.Langlands.Elastic
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan
import OAI.NumberTheory.Langlands.LatticeModifications.LeaseScan
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail

/-! # Benefits of a lease -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence
open DG Lab

variable {ι : Type} [Fintype ι]

/-- Handy package: a lease, with authentication benefits.
Solid even on resolving generators, at every good mint. -/
structure Profit (d : ι → ℕ) (U : Studio ι) (b : ℕ) (m : Seal.Mode)
    (V : Venue (orthant ι)) (g : U.seed.Rep V.C.Obj) : Prop where
  lease : Lease U (orthant ι) b m V g
  axis : Axis d U.test
  cone : U.test.cone = orthant ι
  scan : ∃ f : Scan g U.roll, f.Detects U.test.high
  stretches (Y : Mint U.heart) : Y.Good 1 →
    Stretches d U.test U.seed Y.metal (U.roll.post Y.up) m V.C V.P.price g

theorem Lease.profit [CanvasLaw] {d : ι → ℕ} {U : Studio ι} {b} {m}
    {V : Venue (orthant ι)} {g : U.seed.Rep V.C.Obj}
    (p : Lease U (orthant ι) b m V g)
    (a : Axis d U.test) (c : U.test.cone = orthant ι) :
    Profit d U b m V g :=
  ⟨p,a,c,p.scan,fun _ => p.stretches a c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
