module

public import OAI.NumberTheory.Langlands.LocalResidue

import OAI.NumberTheory.Langlands.LocalRecipe.Wash
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.LawProof
import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.NumberTheory.Langlands.GenericClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # Residue kit construction by scalar zoom -/

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac Topology
open Filter MeasureTheory

universe u

namespace BuildResidue

open CategoryTheory.Langlands

attribute [local instance] GenericKit.proved

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
    (R : LocalRecipe UFrame.omega (fun _ => C))

def make [Subsingleton (Eval R.cat)]
    (h : R.Washes) (hc : Tendsto (fun i => R.depth i 1) UFrame.omega.f (𝓝 0)) :
    ResidueData C where
  cat := FG R.cat
  f := R.fixedT.seq (genT R.cat)
  mono k := (R.fixed_mono k).gen
  epi k := (R.fixed_epi k).gen
  short k := (R.fixed_short k).gen
  length A := (len_gen _).trans (h.len_fixed _)
  tends g := by
    have k := tendsto_gen_rank (R.fixed.map g)
    have eq := tendsto_nhds_unique k
      (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono
        (fun d hd => (h.residue_fixed hc g hd).symm)))
    exact eq.symm ▸ (len C).tendsto_winZero g

def choose [Subsingleton (Eval C)] : ResidueData C := by
  let e := Classical.choice (evalLaw C).nonempty_of_neZero
  let R := (LocalRecipe.standard UFrame.omega (fun _ => C)).withUnit
    (fun n => 1 / (n+1)) (fun n => by positivity)
  let S := R.atPoint (fun _ => e)
  haveI : Subsingleton (Eval S.cat) := R.subsingleton_atPoint _
  refine make S ?_ ?_
  · intro i X
    unfold S
    rw [LocalRecipe.atPoint_mean,LocalRecipe.scale_apply,LocalRecipe.atPoint_depth,
      evlen_scalar]
  · change Tendsto (fun n : ℕ => (1:ℝ)/(n+1) * 1) _ _
    simp only [mul_one]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop

end BuildResidue

public opaque ResidueKit.proved : ResidueKit.{u} :=
  ⟨fun _ => BuildResidue.choose⟩

end OAI.NumberTheory.Langlands
