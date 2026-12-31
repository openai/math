module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Coin


/-!
# Calibration data on two sides
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

open Classical Sum

abbrev Sides (M : ModeAlg) := Fin M.mass ⊕ Fin M.mass

section
variable {M : ModeAlg}

def lead : Sides M → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

def linkLocal : Sides M → Sides M → ℝ
  | inl _, inl _ => 4
  | inr _, inr _ => 4/3
  | _, _ => 1

def linkRemote : Sides M → Sides M → ℝ
  | inr _, inr _ => 2/3
  | _, _ => 0

omit [Serre.Available] in
lemma linkLocal_symm (j k : Sides M) : linkLocal j k = linkLocal k j := by
  cases j <;> cases k <;> rfl

end

variable {J : Type} [Fintype J]

def toll (p : J → J → LProfile G) (j : J) := ∑ k, (p j k).moment

structure Coin.Calibrated (C : Coin T (Sides T.M)) : Prop where
  tip j : ((C.pin j).ray ()).tip = lead j • 1
  near {j k} : j ≠ k → T.coord (C.intra k j) = linkLocal j k • 1
  far j k : T.coord (C.cross k j) = linkRemote j k • 1
  amount j : (C.pin j).k = T.a * linkLocal j j + toll C.intra j + toll C.cross j
  cost j : toll C.cross j = T.a * C.extra * (1 - lead j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
