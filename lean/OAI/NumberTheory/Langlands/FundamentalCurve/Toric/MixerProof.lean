module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Venue.MixPut
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Paint
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Credit

/-!
# Mixer assembly
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} {ι : Type} [Fintype ι] {p : ι → R.Place}

namespace Venue
variable (v : Venue p)
variable [Full R]
variable [∀ q : R.Place, q.canSpec.Good] {A X : Reg R}
variable (w : ∀ i, Wall (p i) A.b) (U : ∀ i, (w i).Block → BS X)

lemma projects (cap : ∀ i r, (U i r).s.InRange (-1) 1) :
    v.mix.Projects (v.out (A ⊗ᵣ X) (fun i => Paint.paint (w i) (U i))) w U := by
  intro F hF h over x c load t
  obtain ⟨D,f,a,hd,ha,rfl,kill⟩ := load
  let y := fun i => Paint.paint (w i) (U i)
  obtain ⟨k,k'⟩ := v.focus (A := A) (pane F p) y hd (f := D.map A.b f)
    ⟨_,rfl⟩ 0 (by
      intro i; rw [Form.shift_zero]
      exact Paint.pass (w i) (U i) (cap i) (hF i) (h i) (over i) f (kill i)) t
  have ht : t-c ≤ t+a-0 := by linarith
  exact ⟨k.trans (Score.ge_antitone _ ht),
    (k' (fun i => Paint.upper _ _)).lower (by linarith)⟩

theorem good : v.mix.Good where
  mono := v.mono _ _
  mean := v.mean
  mv := v.mv
  tensor := v.tensor
  fixed := v.fixed
  credit := v.credit
  projects {A X} w U δ η hη hη' hδ mass cap m := by
    refine ⟨_, ?_, v.projects w U cap⟩
    rw [v.out_mean, div_le_iff₀ (Reg.pos _), Reg.rank_tensor]
    rw [← one_mul ((η+δ) * _)]
    rw [← v.mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Paint.rank (w i) (U i) (cap i) hη hη' hδ (mass i) (m i)) (p i).weight_pos.le

end Venue

public theorem hasMixer (R : Arith) [Full R] [∀ q : R.Place, q.canSpec.Good] :
    HasMixer R := by
  intro I _ p h k
  have v : Venue p := ⟨h,k⟩
  exact ⟨_,v.good⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
