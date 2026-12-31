module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curve

/-! Pencil of two sections. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]



omit [PhaseLaws]
section
omit [TorsionLaws]

def σ (i : Bool) (x : P) : K0 := if i then thetaFn x ^ 2
  else thetaFn (x + 1/4) * thetaFn (x + -(1/4))

lemma σ_mem (i) : σ i ∈ code 2 0 := by
  cases i
  · simpa only [add_neg_cancel] using! code_add_mul (theta_shift (1/4)) (theta_shift (-(1/4)))
  · have : σ true = (fun x => thetaFn x) * (fun x => thetaFn x) :=
      funext fun _ => sq _
    rw [this]
    simpa using code_add_mul (theta_shift 0) (theta_shift 0)

lemma curve_mem (a i) : (fun x => σ i (x+a)) ∈ code 2 (2*a) := by
  simpa using code_shift (σ_mem i) a

lemma orthogonal (a b i j) (h : a = -b) :
    (fun x => σ i (x+a)*σ j (x+b)) ∈ code 4 0 := by
  subst a
  simpa using! code_add_mul (curve_mem (-b) i) (curve_mem b j)

end
omit [UnaryLaws] [Phases] in

lemma fire (x) : ∃ i, σ i x ≠ 0 := by
  by_cases h : Period x
  · have hz : ¬ Period (1/4) :=
      fun h => not_period_half (by convert h.add h using 1; norm_num)
    use false
    simp [σ,TorsionLaws.zero_iff]
    refine ⟨fun ha => hz ?_,fun ha => hz ?_⟩
    · simpa using ha.sub h
    · simpa using (ha.sub h).neg
  · exact ⟨true,by simpa [σ,TorsionLaws.zero_iff]⟩



lemma fill {a : P} {d : ℤ} (hd : 2 < d)
    {f} (hf : f ∈ code (d+2) (2*a)) :
    ∃ g : Bool → code d 0, ∀ x, ∑ i, (g i).val x * σ i (x+a) = f x := by
  let y (i : Bool) : P := (if i then 1/4 else -(1/4)) - a
  have distinct : red (y true) ≠ red (y false) := by
    rw [Ne, red_eq_iff,show y true-y false = 1/2 by dsimp [y]; ring]
    exact not_period_half
  have hy : Function.Injective (red ∘ y) := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (distinct h.symm).elim
    · exact (distinct h).elim
    · rfl
  have prod (x) : ∏ i, thetaFn (x - y i) = σ false (x+a) := by
    rw [Fintype.prod_bool,mul_comm]
    simp [σ,y,sub_eq_add_neg,add_assoc]
  have ne (i) : σ true (y i+a) ≠ 0 := by
    obtain ⟨_|_,h⟩ := fire (y i+a)
    · rw [← prod] at h
      exact (h (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [TorsionLaws.zero_iff]))).elim
    · exact h
  obtain ⟨g,hg⟩ := eval_surjective 0 hy (d:=d) (by simpa)
    (fun i => f (y i) / σ true (y i+a))
  have hf' : (fun x => f x - g.val x * σ true (x+a)) ∈ code (d+2) (2*a) :=
    sub_mem hf (by simpa using! code_add_mul g.property (curve_mem a true))

  obtain ⟨k,hk,e⟩ := (code_div hf' hy (fun i => by
    rw [←eval_apply _ _ y g i,hg,div_mul_cancel₀ _ (ne i),sub_self])).exists
  have : k ∈ code d 0 := by
    rw [show 2*a + ∑ i, y i = 0 by rw [Fintype.sum_bool]; dsimp [y]; ring] at hk
    simpa using hk
  refine ⟨fun i => if i then g else ⟨k,this⟩, fun x => ?_⟩
  rw [Fintype.sum_bool]
  change g.val x * _ + k x * _ = _
  rw [← prod, ← e]
  abel

end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
