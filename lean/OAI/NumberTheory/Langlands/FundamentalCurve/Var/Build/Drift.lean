module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Pulse


/-!
# Action on pulses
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

abbrev π (T : System t) := ModeAlg.piOfTimeMode T.mode T.ge

lemma coord_right (P : LProfile G) (z : TimeGroup G) :
    T.coord (P.right z) = Real.sqrt z.scale • (T.coord P * π T z) := by
  apply ModeAlg.Mat.ext
  simp [TimeMode.S_apply, π, ModeAlg.piOfTimeMode]
  rfl

variable {z : Tick → TimeGroup G} {w : TimeGroup G} (h : Tendsto z later (𝓝 w))

namespace Ray

@[instance_reducible]
def move (r : Ray T false) (h : Tendsto z later (𝓝 w)) : Ray T false where
  wave i := (r.wave i).right (z i)
  pure i := T.wave.right (r.pure i) _
  cheap i := by simpa using r.cheap i
  tip := Real.sqrt w.scale • (r.tip * π T w)
  limit := by
    refine (((TimeGroup.continuous_scale.tendsto w).comp h).sqrt.smul
      (r.limit.mul (((ModeAlg.continuous_piOfTimeMode ..).tendsto w).comp h))).congr fun i ↦ ?_
    rw [coord_right, smul_mul_assoc, smul_comm]
    rfl

lemma move_cost (r : Ray T false) (i) :
    (r.move h).cost i = (z i).scale * r.cost i := by
  simp [move,cost,TimeGroup.scale]
  ring

end Ray

namespace Pulse
variable {A : Shape} (p : Pulse T A)

private lemma charge_move (i) :
    charge (fun j ↦ (p.ray j).move h) i = (z i).scale * p.cost i := by
  simp only [charge,cost,Ray.move_cost,Finset.mul_sum]

@[instance_reducible]
def move (p : Pulse T A) (h : Tendsto z later (𝓝 w)) : Pulse T A where
  ray j := (p.ray j).move h
  live := p.live
  off l j := by
    obtain ⟨a,b⟩ := p.off l j
    simp [Ray.move,a,b]
    rfl
  grows l := by
    exact (((TimeGroup.continuous_scale.tendsto w).comp h).pos_mul_atTop
      (TimeGroup.scale_pos _) (p.grows l)).congr fun i ↦ (p.charge_move h i).symm

lemma move_cost (i) : (p.move h).cost i = (z i).scale * p.cost i :=
  p.charge_move h i

end Pulse
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
