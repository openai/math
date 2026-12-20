module
public import OAI.NumberTheory.RankCircuits.Dynamo.Read

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

def beta : ℝˢ := edge 1 / (1 + edge 1)

private theorem edge1 :
    1 - 1 / (spanN:ℝˢ) ≤ edge 1 ∧ edge 1 ≤ 1 ∧
    |edge 1 - 1 + 1/spanN| ≤ (1/(spanN:ℝˢ))^2 := by
  have p : 1 < (spanN:ℝˢ) := by trop
  standardize with p
  push_cast at *
  refine ⟨?_,Real.exp_le_one_iff.mpr (by cash),?_⟩
  · exact le_trans (by ring_nf; exact le_rfl) (Real.add_one_le_exp (-1/_))
  rw [neg_div,← sub_neg_eq_add]
  simpa using Real.abs_exp_sub_one_sub_id_le (x := -(1/_)) (by cash)

@[trop_trigger beta] theorem beta_est : 1/3 ≤ beta ∧ beta ≤ 1/2 := by
  unfold beta; xtrop [edge1]

private theorem drift_est :
    (1 - 2*beta) * (spanN:ℝˢ) =ₐ[2] 1/2 := by
  have g : (edge 1 - 1) * (spanN:ℝˢ) =ₐ[2] -1 := by xtrop [edge1]
  have e : (1 - 2*beta) * (1 + edge 1) = 1 - edge 1 := by
    unfold beta; xtrop [edge1]
  xtrop

theorem beta_unit : 0 ≤ beta ∧ beta ≤ 1 := by trop

def weights := Weights.two beta beta_unit

/-- Right fraction in residue. -/
def leanR := ρ beta

/-- Left minus right. -/
def drift := 1 - 2 * leanR

@[trop_trigger leanR] theorem lean_bounds : 1/3 ≤ leanR ∧ leanR ≤ 1/2 := by
  unfold leanR; xrtrop

@[trop_trigger drift] theorem drift_eq : drift = 1 - 2 * leanR := rfl

theorem drift_short : drift * rn spanN =ₐ[2] 1/2 := by
  have d : drift = ρ (1 - 2*beta) := by unfold drift leanR; xrtrop
  rw [d,rn,readout_eq (by trop),← Scale.res_mul (by trop) (by trop)]
  rtrop [drift_est]

theorem drift_bounds : 0 ≤ drift ∧ drift ≤ 1/rn spanN := by
  have p : 0 < rn spanN := by xrtrop
  xtrop [drift_short]

theorem weights_E (f : Pin → 𝕜) :
    weights.E f = (1-leanR)*f .a + leanR*f .b := Weights.E_two ..

theorem edge_ratio {j : ℕˢ} (lo : 1 ≤ j) :
    edge j / (edge (j-1)+edge j) = beta := by
  have z : edge j = edge (j-1)*edge 1 := by
    standardize with lo
    rw [← Real.exp_add,Nat.cast_sub lo]
    congr 1; ring
  have p (i) : 0 < edge i := by standardize; exact Real.exp_pos _
  unfold beta
  cash [p j,p (j-1),p 1]

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
