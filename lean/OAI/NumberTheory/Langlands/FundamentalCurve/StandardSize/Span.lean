module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize.Budget
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fabric
import OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize.Metric
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Suitability

/-!
# Sequence coding on word endomorphisms
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open Cardinal
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

private theorem many (n : ℕ) :
    ∃ W : B.R.NG, (n : ℝ) + 1 ≤ len B.R.G (B.R.ng W) := by
  induction n with
  | zero =>
    refine ⟨tUnit _, ?_⟩
    change _ ≤ len B.R.G (tUnit _)
    simp
  | succ n ih =>
    obtain ⟨W,h⟩ := ih
    refine ⟨bip W (tUnit _), ?_⟩
    change _ ≤ len B.R.G (bip (B.R.ng W) (tUnit _))
    simpa

variable [HaveSupply] [B.Valid]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]

include T

theorem end_code (X : B.R.NG) :
    ∃ Z : B.R.NG, #(ℕ → Mor X X) ≤ #(Mor Z Z) := by
  choose W hw using many (B := B)
  let L : T.Level := ⊥
  have size (U : B.R.NG) : L.wires.size U = len B.R.G (B.R.ng U) :=
    (len B.R.G).rk_aid _
  obtain ⟨Z,hz,p⟩ := L.pack (fun n => bip X (W n)) (by simp [aleph0_le_continuum])
    (fun n => by
      rw [size]
      change 0 < len B.R.G (bip (B.R.ng X) (B.R.ng (W n)))
      rw [Length.bip]
      exact add_pos_of_nonneg_of_pos ((len _).nonneg _)
        ((by positivity : 0 < (n : ℝ)+1).trans_le (hw _)))
  rw [size] at hz
  obtain ⟨f,hf⟩ := pack_code (B.R.ng X) (B.R.ng Z) hz (fun n => by
    obtain ⟨Y,hy,e,-⟩ := p n
    rw [size] at hy
    exact ⟨_,_,(le_add_of_nonneg_right zero_le_one).trans (hw n),hy,⟨B.R.ng.iso e⟩⟩)
  exact ⟨Z,mk_le_of_injective hf⟩
theorem word_code (s) :
    ∃ Z : B.R.NG, #(ℕ → B.model.onWord s) ≤ #(Mor Z Z) := by
  obtain ⟨X,le⟩ := word_end B s
  obtain ⟨Z,h⟩ := end_code T X
  refine ⟨Z, le_trans ?_ h⟩
  rw [mk_arrow, mk_arrow]
  simp only [lift_id]
  exact power_le_power_right le

end OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize
end
end

/-!
# Number of poses in the standard chart
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open ArithmeticIntersections

open Tower Standard Cardinal

variable (B : Base)

theorem pose_bound : #(Pose (Evaluations B)) ≤ #(B.R.C → ℝ) := by
  have h : 𝔠 ≤ #B.R.C := by
    let v := B.prime ⟨2, Nat.prime_two⟩
    rw [← mk_real]
    apply mk_le_of_injective (f := v.line)
    intro a b e
    apply mul_left_cancel₀ v.weight_pos.ne'
    rw [← v.path_deg, ← v.path_deg]
    exact congrArg B.R.deg e
  have e : #(B.R.C → ℝ) = 2 ^ #B.R.C := by
    have k := aleph0_le_continuum.trans h
    rw [mk_arrow, lift_id, lift_id, mk_real, ← two_power_aleph0,
      ← power_mul, mul_eq_right k k aleph0_ne_zero]
  rw [e]
  apply Scope.pose_size h
  intro p
  rw [← e]
  apply mk_le_of_injective (f := fun e : Evaluations B p => e.len)
  exact fun _ _ k => Arith.Place.Eval.ext (fun x _ => congrFun k x)

end OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize
end
end

/-!
# Joint inventory over retained stages
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open Cardinal Standard Tower Shadow TimeGroup

private theorem retained (B : Base) : #Retained ≤ B.capacity := by
  rw [Retained, mk_set]
  exact (power_le_power_left (by simp) (mk_le_aleph0.trans aleph0_le_continuum)).trans
    B.continuum_capacity

variable {G : Ground} {A : Arena G} {B : Base} [B.R.NeutralTensor]

theorem mid_budget (D : SpanData A B.model) :
    (sum fun S => #(Inventory (D.stage S))) ≤ B.capacity :=
  budget_sum (retained B) (fun _ => ordinary _)

variable [HaveSupply] [B.Valid] (T : Tower B) [T.Valid] [SecondCountableTopology T.K]

include T

theorem scope_word (D : Scope (Evaluations B) B.model) (i s) :
    #((D.model i).onWord s) ≤ root B := by
  obtain ⟨X,h⟩ := word_code T s
  obtain ⟨(_|l|l),_⟩ := i
  · exact word_root ..
  · exact ((D.lens l).model_size s).trans (h.trans (end_root ..))
  · exact ((D.lens l).model_size s).trans (h.trans (end_root ..))

theorem standard_budget (D : StageData (Evaluations B) A B.model) :
    (sum fun S => #(Inventory (D.stage S))) ≤ B.capacity :=
  budget_sum (retained B) (fun _ => inventory_budget _
    ((mk_subtype_le _).trans ((pose_bound B).trans (points_root B)))
    (fun i => scope_word T _ i.val))

end OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize
end
end
