module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrPatch

/-!
# Sparing two charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {γ : ReturnGerm B.P}

structure Probe (B : Base) [B.R.NeutralTensor]
    (D : B.R.wires.SubRightAct (TimeGroup G)) where
  A : B.R.N
  Y : NC A
  mem : Member D A Y

def Probe.face (p : Probe B D) (k : G) : NC p.A :=
  turn D p.A (kLift k) p.Y

omit [TopologicalSpace G] [MeasurableSpace G] in
theorem Probe.face_one (p : Probe B D) : p.face 1 = p.Y :=
  p.mem.one

omit [TopologicalSpace G] [MeasurableSpace G] in
theorem Probe.face_mem (p : Probe B D) (k) : Member D p.A (p.face k) :=
  p.mem.move _

structure Pair (D : B.R.wires.SubRightAct (TimeGroup G)) (γ : ReturnGerm B.P) where
  l : Chart D γ
  r : Chart D γ
  b : ℝ
  d : ℝ
  wide : 0 < b
  pos : 0 < d

variable (p : Pair D γ)

/-- Directed discrepancy (normalized). -/
def cost (q : Probe B D) (k : G) : ℝ :=
  gap (p.l.atWin p.d q.A q.Y) (p.r.atWin p.d q.A (q.face k)) / p.d

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {C : B.R.N}

variable (s : Stage B D C) (I : Set G)

def L := p.l.atWin p.b C (s.film (tauBack 0) I)

def R (E : Set G) := p.r.atWin p.b C (s.film (tauBack 0) E)

def mass (E) := rk (L p s I ⊓ R p s E)

def spot (q : Probe B D) :=
  p.l.atWin p.b (q.A ⊗ₒ C) (tile q.A C q.Y (s.film (tauBack 0) I))

def backdrop (q : Probe B D) :=
  p.r.atWin p.b (q.A ⊗ₒ C) (s.corr 0 q.A q.Y)

def zone (q : Probe B D) (E) :=
  γ.right (B.R.ofN q.A) (B.R.ofN C) p.b (R p s E)

def potential (q : Probe B D) (E) :=
  gap (spot p s I q ⊓ zone p s q E) (backdrop p s q)

def fee (q : Probe B D) :=
  gap (p.l.atWin p.b (q.A ⊗ₒ C) (s.corr 0 q.A q.Y)) (backdrop p s q)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match
