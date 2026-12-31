module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Roll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.PrefixDist

/-!
# The seed: one fixed cut and one jet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Set TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R}

section Prefix
variable [TangentAPI] [GermSpecAPI]
variable {γ : ReturnGerm P} (hg : γ.Good) (A : R.Bundle)
variable {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b)
include hg ha le

theorem prefix_rk (X : ℝ → A.Cut) :
    rk (γ.bar A b X ⊓ γ.mark A b a) = rk (γ.bar A (b-a) X) := by
  have h := prefix_dist A hg (fun _ => ⊥) X ha le
  rwa [hg.bar_bot, hg.bar_bot, bot_inf_eq, dist_eq_rdist, dist_eq_rdist,
    rdist_of_le bot_le, rdist_of_le bot_le, γ.rk_bot, γ.rk_bot, sub_zero,
    sub_zero] at h

theorem prefix_meet (X Y : ℝ → A.Cut) :
    rk (γ.bar A b X ⊓ γ.bar A b Y ⊓ γ.mark A b a) =
      rk (γ.bar A (b-a) X ⊓ γ.bar A (b-a) Y) := by
  have h := prefix_dist A hg X Y ha le
  simp only [dist_eq_rdist, rdist, gap, prefix_rk hg A ha le] at h
  rw [inf_comm (γ.bar _ (b-a) Y),
    inf_comm (γ.bar _ b Y ⊓ γ.mark _ _ _) (γ.bar _ b X ⊓ _),
    inf_inf_inf_comm (γ.bar _ b X), inf_idem] at h
  linarith only [h]

end Prefix

variable {G : Type} [Group G] [R.NeutralTensor]

structure ProbeSeed (D : R.wires.SubRightAct (TimeGroup G)) (C : R.N) where
  X : (R.ofN C).Cut
  Y : (R.ofN C).Cut
  jet : Member D C Y

variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N}

def ProbeSeed.expr (s : ProbeSeed D C) : SeedExpr D C :=
  .inf (.leaf (.fixed s.X)) (.leaf (.jet s.Y s.jet))

namespace Sight

variable [TopologicalSpace G] [MeasurableSpace G]
variable (v : Sight P D) (z : TimeGroup G) (s : ProbeSeed D C)

def drive : ℝ → (R.ofN C).Cut := fun n => turn D C (z * v.θ⁻¹ * tauBack n) s.Y

def echoLen (d : ℝ) :=
  rk (v.γ.bar (R.ofN C) d (fun _ => s.X) ⊓ v.γ.bar _ d (v.drive z s))

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [TangentAPI] [GermSpecAPI]

theorem probe_curve {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc 0 1) :
    v.curves d z s.expr [] x = v.echoLen z s (x*d) / d := by
  have h := Polar.mem hd hx
  rw [show x*d = d - (1-x)*d by ring, echoLen,
    ← prefix_meet v.good _ h.1 h.2]
  rfl

end Sight
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
