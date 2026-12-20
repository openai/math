/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Smaller

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
set_option synthInstance.maxSize 4096


open HX.Obj
variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {V : H.Obj}

/-- Side gain, per horizontal volume, before α/2 weighting.
Y,Z,L are side center, probe, vote on the cell. Δ is the global
trace increment probe − center. -/
def gain (Δ d : G.R) (Y Z L : V.Flag) : G.R :=
  Z.nd L ^ 2 - Y.nd L ^ 2 + 2 * d * (Z.ntr - Y.ntr - Δ)

@[legal] theorem legal_gain : Legal (@gain G _ H) := by unfold gain; legal

/-- A chamber analytical test.

* ε is the movement scale; h the finer target scale.
* ν horizontal cell volume, c chamber capacity (volume/width).
* ρ global displacement of probe from center; Δ global trace increment.
* η barycenter error ratio.
* B,A chamber representatives for center and probe.
* r rebate allocated to cell.
-/
structure Cellar (V : H.Obj) where
  ε : G.R
  h : G.R
  ν : G.R
  c : G.R
  ρ : G.R
  Δ : G.R
  η : G.R
  B : V.Flag
  A : V.Flag
  r : G.R


namespace Cellar

variable (t : Cellar V)

@[trop_unfold] def Scales :=
  0 < t.h ∧ 0 < t.ε ∧ t.h ≺ t.ε ∧
  0 < t.ν ∧ 0 < t.c ∧ t.c ≤ t.ν ∧ (t.ν-t.c)*t.ε ≺ t.ν*t.h ∧
  0 ≤ t.η ∧ t.η ≼ 1 ∧ 0 ≤ t.ρ ∧ t.ρ ≼ t.h

structure Sound : Prop where
  scales : t.Scales
  unit : V.volumeUnit = V.dim
  close : t.A.nd t.B ⪯ₒ[t.h] 2*t.ρ
  trace : t.A.ntr - t.B.ntr - t.Δ ≺ t.h

@[trop_unfold] def Radius (d : G.R) : Prop := 0 < d ∧ d ≼ t.ε ∧ t.ε ≼ d

/-- Chamber competitor gain. -/
def stain (C : V.Flag) := t.A.nd C ^ 2 - t.B.nd C ^ 2

variable {κD : HX.Sig G} {D : HX G κD} {U : D.Obj}

/-- One side with comparator C in the chamber. -/
structure Run (Y Z L : U.Flag) (C : V.Flag) (d : G.R) : Prop where
  radius : t.Radius d
  unit : U.volumeUnit = U.dim
  bounded : Y.nd L ≼ t.ε
  trace : Y.ntr - L.ntr ≺ t.h
  trace_C : t.B.ntr - C.ntr ≺ t.h
  power : Y.nd L ^ 2 ⪯ₒ[t.ε*t.h] t.B.nd C ^ 2
  left : t.B.ntail C (-d) ≺ t.h
  right : C.ntail t.B (-d) ≺ t.h
  fee {s} (lo : -d ≤ s) (hi : s ≤ d) : t.c * t.A.nowe C s ⪯ₒ[t.ν*t.h] t.ν * Z.nowe L s + t.r


/-- The two competitors C,E have an approximate suffix barycenter B+P. -/
structure Coupe (C E P : V.Flag) (d e : G.R) (u : ℝˢ) : Prop where
  nn : 0 ≤ u
  le : u ≤ 1
  ratio : G.res u = d/(d+e)
  gap : Prism.gap t.B C E u ≺ t.ε*t.h
  bary : (C.seg E u).nd (t.B + P) ⪯ₒ[t.ε] t.η * min d e
  neutral : t.A.npair P - t.B.npair P ≺ t.ε*t.h

/-- Stain comparison for side gain x. -/
structure Win (C : V.Flag) (d x : G.R) : Prop where
  radius : t.Radius d
  paid : t.c * t.stain C ⪯ₒ[t.ν*t.ε*t.h] t.ν * x + 4*d*t.r

end Cellar

end OAI.NumberTheory.RankCircuits.Square.Prism
