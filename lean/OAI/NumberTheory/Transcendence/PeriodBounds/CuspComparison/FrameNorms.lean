module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LinearQueries
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoarsePartition

/-! # Linear and direct queries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {ι : Type} [Fintype ι]

omit [Digit] in
lemma norm_coordQ_le (i : ι) : ‖coordQ i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x i : ℂ)‖ ≤ _
  rw [Complex.norm_real, one_mul]
  exact norm_le_pi_norm x i

omit [Digit] in
lemma pairQ_apply (τ : ℂ) (x : Duo → ℝ) :
    pairQ τ x = x ((),false) + τ * x ((),true) := rfl

omit [Digit] in
lemma norm_pairQ (τ : ℂ) : ‖pairQ τ‖ ≤ 1 + ‖τ‖ := by
  apply (norm_add_le ..).trans
  rw [norm_smul]
  exact add_le_add (norm_coordQ_le _)
    (mul_le_of_le_one_right (norm_nonneg _) (norm_coordQ_le _))

omit [Digit] in
lemma frame_apply [DecidableEq ι] (q : Query ι) (g : Matrix ι ι ℝ) (x : ι → ℝ) :
    frame q g x = q (g⁻¹.mulVec x) := rfl

omit [Digit] in
lemma frame_one [DecidableEq ι] (q : Query ι) : frame q 1 = q :=
  ContinuousLinearMap.ext fun x => by simp [frame_apply]

variable {B : DigitBand ι}

lemma norm_fracVec (x : Labels B) : ‖fracVec x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  rw [fracVec, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

lemma norm_ask (q : Query ι) (x : Labels B) : ‖ask q x‖ ≤ ‖q‖ :=
  (q.le_opNorm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_fracVec x))

lemma ask_coordQ (i : ι) (x : Labels B) :
    ask (coordQ i) x = part i x := rfl

lemma ask_pairQ {B : DigitBand Duo} (τ : ℂ) (x : Labels B) :
    ask (pairQ τ) x = part ((), false) x + τ * part ((), true) x := rfl

omit [Fintype ι] in
lemma Blocks.direct {κ : Type} {lead : κ ↪ ι} {d C} {z : κ → Labels B → ℂ}
    (h : Blocks lead d C z) (hC : 0 ≤ C) :
    Direct lead d (1+C) z := by
  refine ⟨fun i => ?_, fun j x => ?_, fun j x y same => ?_⟩
  · by_cases hi : i ∈ Set.range lead
    · obtain ⟨j,rfl⟩ := hi; rw [slot_on]; exact h.1 _
    rw [slot_rest _ _ _ hi]
    exact ⟨(B i).le,le_rfl⟩
  · rcases h.2 j with e | ⟨i,-,τ,hτ,e⟩ <;> rw [e]
    · exact (norm_part ..).trans (by linarith)
    · apply (norm_add_le ..).trans
      rw [norm_mul]
      exact add_le_add (norm_part ..)
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_part ..)).trans hτ)
  · rcases h.2 j with e | ⟨i,hi,τ,-,e⟩ <;> rw [e]
    · simp
    · simp [part, Labels.xy, same _ hi]

lemma coord_blocks {d} (room : Straddles B d) :
    Blocks (Function.Embedding.refl ι) d 0
      (fun i => ask (B := B) (coordQ i)) :=
  ⟨room, fun _ => .inl rfl⟩

def leadPair : Unit ↪ Duo := ⟨fun _ => ((),false), fun _ _ _ => rfl⟩

lemma pair_blocks {B : DigitBand Duo} {d} (room : Straddles B d)
    {τ : ℂ} {D : ℝ} (h : ‖τ‖ ≤ D) :
    Blocks leadPair d D (fun _ => ask (B := B) (pairQ τ)) :=
  ⟨fun _ => room _, fun _ => .inr ⟨((),true), by
    rintro ⟨i, hi⟩
    exact Bool.noConfusion (congrArg Prod.snd hi), τ, h, rfl⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
