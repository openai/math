module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Stage
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.FixedOptimizer

/-!
# Optimizing toward invariant cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {R : Arith}

theorem nc_rd_nonpos {A : R.N} {Y : NC A} (h : (R.ofN A).Rational Y) :
    (R.ofN A).rd Y ≤ 0 := by
  rw [← EReal.coe_le_coe_iff, h.coe_rd]
  exact (R.neutral_ofN A).nonpos _

variable {G : Type} [Group G]

/-- Invariance under a prescribed part of the group. -/
def Invar [R.NeutralTensor] (d : R.wires.SubRightAct (TimeGroup G))
    (H : Set G) (A : R.N) (Y : NC A) : Prop :=
  Member d A Y ∧ ∀ k ∈ H, turn d A (kLift k) Y = Y

variable [TopologicalSpace G] [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {A : B.R.N} {Y : NC A}

theorem invar_all (hd : IsCover B D) :
    Invar D univ A Y ↔ Member B.D A Y := by
  change _ ↔ B.D.sub.mem (X := A) Y
  rw [← hd.fix, D.fiber.mem_fix]
  rfl

variable [B.R.Coherent]

theorem Invar.optimize (hd : IsCover B D) {H} (hy : Invar D H A Y)
    {w : ℝ} (hw : 0 ≤ w) :
    ∃ Z, Invar D H A Z ∧ (B.R.ofN A).Rational Z ∧
      ∀ U, Member D A U → (B.R.ofN A).Rational U →
        (B.R.ofN A).rd U - w * dist Y U ≤
        (B.R.ofN A).rd Z - w * dist Y Z := by
  have := hd.complete
  obtain ⟨Z,hz,r,m⟩ := hd.scales.exists_fix_dist
    ((D.fiber.mem_fix (X := A)).mpr hy) ⟨w,hw⟩
  have rz : (B.R.ofN A).Rational Z := Bundle.d_ne_bot.mp r
  refine ⟨_, D.fiber.mem_fix.mp hz, rz, fun U h r => ?_⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_sub, EReal.coe_sub, rz.coe_rd, r.coe_rd]
  exact m U h

theorem Invar.approx (hd : IsCover B D) {H} (hy : Invar D H A Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Z, Invar D H A Z ∧ (B.R.ofN A).Rational Z ∧ dist Y Z < ε := by
  obtain ⟨U,h,r,d⟩ := hy.1.code hd he
  let w := (1 - (B.R.ofN A).rd U) / (ε - dist Y U)
  have wp : 0 < w := div_pos (by linarith [nc_rd_nonpos r]) (by linarith)
  obtain ⟨Z,hz,rz,m⟩ := hy.optimize hd wp.le
  have we : w * (ε - dist Y U) = _ := div_mul_cancel₀ _ (sub_pos.mpr d).ne'
  refine ⟨Z,hz,rz, (mul_lt_mul_iff_right₀ wp).mp ?_⟩
  linarith [m U h r, nc_rd_nonpos rz]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
