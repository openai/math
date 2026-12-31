module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Packet

/-!
# Algebraic tests at the equal-rod triangle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev oidx (G : Type) [Group G] [TopologicalSpace G] := Fin (finrank ℝ (LieAlg G))

abbrev axes (G : Type) [Group G] [TopologicalSpace G] :
    OrthonormalBasis (oidx G) ℝ (LieAlg G) := stdOrthonormalBasis ℝ (LieAlg G)

variable (J : Wheel G V)

/-- Lie component of a velocity paired against u. -/
def aim (u : V) : V →L[ℝ] LieAlg G :=
  ∑ i, ((innerSL ℝ u).comp (J (axes G i))).smulRight (axes G i)

lemma aim_eq (u v : V) :
    aim J u v = ∑ i, ⟪u,J (axes G i) v⟫ • axes G i := by
  rw [aim,sum_apply]
  rfl

lemma aim_inner (x : LieAlg G) (u v : V) :
    ⟪x,aim J u v⟫ = ⟪u,J x v⟫ := by
  rw [aim_eq,inner_sum]
  conv_rhs => rw [← (axes G).sum_repr' x,map_sum,sum_apply,inner_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [real_inner_smul_right,map_smul,smul_apply,real_inner_smul_right,
      real_inner_comm x (axes G i),mul_comm])

/-- Rotate the angular tuple. -/
def yaw (g : G) : Wheel G V :=
  J.comp (Ad g).toLinearEquiv.toLinearMap

/-- One coupled test. -/
structure Badge (J : Wheel G V) where
  g : G
  u : V
  w : V

namespace Badge

variable {J} (t : Badge J)

abbrev wheel := yaw J t.g
abbrev fee := ⟪t.u,t.w⟫
def tip := aim t.wheel t.u t.w

/-- Action term in bracket constraint. -/
def arm (Q : LieAlg G →ₗ[ℝ] LieAlg G) : LieAlg G →ₗ[ℝ] LieAlg G where
  toFun x := t.fee • x + aim t.wheel t.u (t.wheel (Q x) t.w)
  map_add' x y := by
    simp only [smul_add,map_add,add_apply]
    abel
  map_smul' r x := by
    simp only [map_smul,smul_apply,RingHom.id_apply,smul_add]
    rw [smul_comm]

lemma arm_apply (Q : LieAlg G →ₗ[ℝ] LieAlg G) (x) :
    t.arm Q x = t.fee • x + aim t.wheel t.u (t.wheel (Q x) t.w) := rfl

end Badge

/-- Final algebraic constraints on Q. -/
structure Wrist (Q : LieAlg G →ₗ[ℝ] LieAlg G) : Prop where
  sym : Q.IsSymmetric
  twist (t s : Badge J) :
    Q (s.arm Q t.tip - t.arm Q s.tip - ⁅t.tip,s.tip⁆) = 0
  charge (v : V) :
    ∑ i, ∑ j, ⟪J (axes G i) v, J (axes G j) v⟫ * ⟪Q (axes G i), axes G j⟫ = 2 * ‖v‖^2

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
