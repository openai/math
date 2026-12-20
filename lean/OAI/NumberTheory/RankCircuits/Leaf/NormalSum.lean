module
public import OAI.NumberTheory.RankCircuits.Leaf.NormalResidue

/-! Two complementary Gaussian tails recover the second moment. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Normal
open NSA Growth ProbabilityTheory MeasureTheory

local notation "ν" => gaussianReal 0 1

theorem tail_sum (σ a : ℝ) :
    tail σ a ^ 2 + tail σ (-a) ^ 2 = σ^2 + a^2 := by
  have e : tail σ (-a)^2 = tail (-σ) (-a)^2 := by
    rw [tail_sq,tail_sq]
    conv_lhs =>
      rw [← show Measure.map (fun x => -x) ν = ν by rw [gaussianReal_map_neg,neg_zero]]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp
  rw [e,tail_sq,tail_sq,← integral_add (hinge_mem ..).integrable_sq (hinge_mem ..).integrable_sq]
  have key (x : ℝ) :
      max (σ*x+a) 0 ^ 2 + max (-σ*x + -a) 0 ^ 2 = (σ*x+a)^2 := by
    rw [neg_mul, ← neg_add]
    rcases le_total (σ*x+a) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  simp_rw [key]
  have m : MemLp (fun x => σ*x) 2 ν := by
    apply MemLp.const_mul; change MemLp id 2 ν; simpa [id] using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have i := m.integrable (by norm_num)
  have v := variance_eq_sub (show MemLp (fun x => σ*x+a) 2 ν from m.add (memLp_const a))
  rw [integral_add i (integrable_const a),integral_const_mul,integral_id_gaussianReal,
    variance_add_const i.aestronglyMeasurable,variance_const_mul,variance_fun_id_gaussianReal] at v
  simpa using (eq_sub_iff_add_eq.mp v).symm

theorem htail_sum (σ a : ℝˢ) :
    htail σ a ^ 2 + htail σ (-a) ^ 2 = σ^2 + a^2 := by
  standardize; exact tail_sum ..

theorem rtail_sum {g : Scale} (σ a : g.R) :
    rtail σ a ^ 2 + rtail σ (-a) ^ 2 = σ^2 + a^2 := by
  have s : g.Mod σ.val := by rtrop
  have b : g.Mod a.val := by rtrop
  have n : g.Mod (-a.val) := by rtrop
  have h := congrArg g.res (htail_sum σ.val a.val)
  rw [Scale.res_add (by trop) (by trop), Scale.res_pow (by trop),
    Scale.res_pow (by trop),res_tail s b,res_tail s n,
    Scale.res_neg,Scale.res_add (by trop) (by trop),Scale.res_pow s,
    Scale.res_pow b] at h
  simpa using h

end OAI.NumberTheory.RankCircuits.Normal
