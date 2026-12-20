module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Paths
public import OAI.NumberTheory.RankCircuits.XL.Auto.Integral

/-!
# Farey edges generate paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto



open scoped OnePoint

/-- Connectivity by Farey edges. -/
@[elab_as_elim]
lemma edge_induction {C : P → Prop} (x : P)
    (base : C ∞)
    (step : ∀ γ, C (sgQ γ • ((0 : ℚ) : P)) → C (sgQ γ • (∞ : P))) : C x := by
  obtain ⟨γ,rfl⟩ := exists_sgQ_infty x
  generalize h : (γ 1 0).natAbs = n
  induction n using Nat.strong_induction_on generalizing γ with
  | h n ih =>
    by_cases c : γ 1 0 = 0
    · have : sgQ γ • (∞ : P) = ∞ := by simp [c]
      rwa [this]
    let i := -(γ 1 1 / γ 1 0)
    let a := γ * SG.upper i
    have ae : sgQ a • (∞ : P) = sgQ γ • (∞ : P) := by
      have : sgQ (SG.upper i) • (∞ : P) = ∞ := by rw [SG.sgQ_upper]; simp
      rw [show a = γ * SG.upper i from rfl,map_mul,mul_smul,this]
    rw [← ae]
    apply step
    have z : sgQ SG.turn • (∞ : P) = ((0 : ℚ) : P) := by
      rw [SG.sgQ_turn,QG.smul_infty]; simp
    rw [← z,← mul_smul,← map_mul]
    have e : (a * SG.turn) 1 0 = γ 1 1 % γ 1 0 := by
      change (GL2.ofSL ((γ * SG.upper i) * SG.turn)).c = _
      rw [map_mul,map_mul,SG.ofSL_turn,SG.ofSL_upper,Int.emod_def]
      simp [i,sub_eq_add_neg,add_comm]
    refine ih _ ?_ _ rfl
    rw [e,← h]
    have p := Int.emod_nonneg (γ 1 1) c
    have l := Int.emod_lt (γ 1 1) c
    omega

lemma Paths.ext_edge {W : Type*} [AddCommGroup W] {f g : Paths W}
    (h : ∀ γ,
      f (sgQ γ • ((0 : ℚ) : P)) (sgQ γ • (∞ : P)) =
      g (sgQ γ • ((0 : ℚ) : P)) (sgQ γ • (∞ : P))) :
    f = g := by
  have e (x : P) : f ∞ x = g ∞ x := by
    induction x using edge_induction with
    | base => simp
    | step γ i =>
      rw [← f.join ∞ (sgQ γ • ((0 : ℚ) : P)),i,h,g.join]
  exact Paths.ext fun x y => by rw [← f.diff ∞ x y,e,e,g.diff]

end OAI.NumberTheory.RankCircuits.XL.Auto
