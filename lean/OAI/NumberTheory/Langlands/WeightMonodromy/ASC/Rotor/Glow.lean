module

import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Halo
public import OAI.NumberTheory.Langlands.ArithGeneric
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.LMS.Centered

/-! A solar map gives a halo. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
open _root_.Filter
open scoped _root_.Topology

variable {R : Arith} [LengthComplete R.G] [LMS.CompletionTheory.{0}] {v : R.Place}
    (σ : R.generic.Solar v.system)

/-- The fee equals solar J in rank units. -/
def Glow (l : Halo v) : Prop :=
  ∀ (A : Row R.B) (u : A.bdl.Cut) (z : v.system A),
    l.value A u z = A.dim * σ.J (A.ofScore (.ind u)) z

omit [LMS.CompletionTheory] in
private theorem act {A B : Row R.B} (e : A.Iso B) (u : A.bdl.Cut) :
    R.generic.act e (A.ofScore (.ind u)) =
      B.ofScore (.ind (e.bdlGen.hom.push u)) := by
  apply B.toScore.injective
  rw [Row.toScore_ofScore]
  apply Score2.toScore_injective
  rw [Row.toScore_act, Row.toScore_ofScore]
  exact e.bdlGen.rankHom.mapScore_ind _

omit [LMS.CompletionTheory] in
private theorem extend (A B : Row R.B) (u : A.bdl.Cut) :
    R.generic.mul (A.ofScore (.ind u)) (0 : R.generic B) =
      (A * B).ofScore (.ind (Sb.tensor u ⊤)) := by
  apply (A * B).toScore.injective
  rw [Row.toScore_mul, Row.toScore_ofScore, Row.toScore_ofScore, Row.toScore_zero]
  apply Score2.toScore_injective
  change (Sb.pair _ _).tensor (.ind u) 0 = .ind _
  rw [IndepPair.tensor_zero, RankHom.mapScore_ind, Sb.tensor_top]
  rfl

theorem glow_of_sequence
    (seqJ : ∀ {A} (x : R.generic A) (z : v.system A),
      Tendsto (fun t : ℝ => (t ^ 2 * dist x 0 ^ 2 - dist (σ (dilate t x)) z ^ 2) / (2*t))
        atTop (𝓝 (σ.J x z))) :
    ∃ l, Glow σ l := by
  refine ⟨{
    ray := fun A u t => σ (dilate t (A.ofScore (.ind u)))
    value := fun A u z => A.dim * σ.J (A.ofScore (.ind u)) z
    act := fun e u t => by rw [← σ.map_act, R.generic.act_dilate, act]
    extend := fun A B u t => by
      rw [← extend, ← R.generic.mul_dilate, dilate_zero, σ.map_mul, σ.map_zero]
    cross := fun A B x y hy => by
      rw [(v.system.centered_zero B).dist_mul_sq_right hy, dist_comm (0 : v.system B)]
    limit := fun A u z => ?_
  }, fun _ _ _ => rfl⟩
  refine Tendsto.const_mul _ ?_
  have delta : Tendsto (fun t : ℝ => dist z 0 ^ 2 / (2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  rw [← add_zero (σ.J _ z)]
  refine ((seqJ _ z).add delta).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [σ.dist_zero, dist_dilate_zero _ ht, mul_pow]
  ring
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
