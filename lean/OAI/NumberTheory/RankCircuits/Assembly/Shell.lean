module

public import OAI.NumberTheory.RankCircuits.Assembly.Vane
public import OAI.NumberTheory.RankCircuits.Assembly.Mixing

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology


open Window MeasureTheory

/-- Rail measure on a fundamental period. -/
structure Shell (d θ : ℝ) where
  μ : Measure RailPoint
  finite : IsFiniteMeasure μ
  law (n : ℤ) :
    MeasurePreserving (fun z => (z.1, axis θ n z.2)) μ
      ((volume.restrict (Set.Ioc 0 d)).prod gauss)

attribute [instance] Shell.finite

/-- Vane distribution over a shell, with mixing functional having
Lebesgue positional marginals. -/
structure Dust (I : Type*) (d θ : ℝ) where
  pos : I → ℝ
  range (i : I) : pos i ∈ Set.Icc 0 d
  wind : I → Vane θ
  avg : Span I
  position (f : ℝ → ℝ) : Continuous f →
    avg.eval (f ∘ pos) = ∫ x in Set.Ioc 0 d, f x

namespace Dust

variable {I : Type*} {d θ : ℝ} (B : Dust I d θ)

/-- Expected value over a cell, keeping position. -/
def sample (f : RailPoint → ℝ) (i : I) := ∫ z, f (B.pos i,z) ∂(B.wind i).μ

def Blended (S : Shell d θ) : Prop :=
  ∀ (f : RailPoint → ℝ), Continuous f → ∀ {C : ℝ}, (∀ z, |f z| ≤ C) →
    ∫ z, f z ∂S.μ = B.avg.eval (B.sample f)

private def grain (i : I) : Measure RailPoint :=
  (B.wind i).μ.map (Prod.mk (B.pos i))

private instance (i : I) : IsProbabilityMeasure (B.grain i) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private theorem grain_exp (i : I) (hθ : sin θ ≠ 0) :
    Integrable (‖·‖) (B.grain i) ∧
    ∫ z, ‖z‖ ∂B.grain i ≤ d + (1+|sin θ|⁻¹)*4 := by
  let R := B.wind i
  let c := 1+|sin θ|⁻¹
  have hc : 1 ≤ c := by cash unfold [c]
  let f z := d + c * (|axis θ 0 z| + |axis θ 1 z|)
  have hx := B.range i
  have cmp (z : ℝ × ℝ) : ‖(B.pos i,z)‖ ≤ f z := by
    rw [Prod.norm_def,Prod.norm_def]
    simp only [f,axis,rot,Int.cast_zero,Int.cast_one,zero_mul,one_mul,cos_zero,sin_zero,
      add_zero,norm_eq_abs]
    have hy : |z.2| ≤ |sin θ|⁻¹ * (|z.1| + |cos θ*z.1+sin θ*z.2|) := by
      rw [le_inv_mul_iff₀ (by positivity),← abs_mul]
      cash [abs_cos_le_one θ]
    cash [hx.1,hx.2] unfold [c]
  have h (n : ℤ) : Integrable (fun z => |axis θ n z|) R.μ :=
    (R.projects n).integrable_comp_of_integrable gauss_intable.abs
  have hs : Integrable (fun z => |axis θ 0 z| + |axis θ 1 z|) R.μ := (h 0).add (h 1)
  have hf : Integrable f R.μ := (integrable_const _).add (hs.const_mul _)
  have hi : Integrable (fun z => ‖(B.pos i,z)‖) R.μ :=
    hf.mono' (by fun_prop) (Eventually.of_forall (fun z => by simpa only [norm_norm] using cmp z))
  constructor
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hi
  · rw [grain, integral_map (by fun_prop) (by fun_prop)]
    apply (integral_mono hi hf cmp).trans
    rw [integral_add (integrable_const _) (hs.const_mul _),
      integral_const, probReal_univ,one_smul, integral_const_mul, integral_add (h 0) (h 1)]
    rw [int_map (R.projects 0) (|·|) (by fun_prop),int_map (R.projects 1) (|·|) (by fun_prop)]
    change _ ≤ d+c*4
    cash [gauss_abs]

theorem exists_blended (hθ : sin θ ≠ 0) : ∃ S : Shell d θ, B.Blended S := by
  obtain ⟨μ,hμ,sp⟩ := B.avg.mixture B.grain (fun i => (B.grain_exp i hθ).1)
    (fun i => (B.grain_exp i hθ).2)
  have s (f : RailPoint → ℝ) (hf : Continuous f) {C} (hb : ∀ z, |f z| ≤ C) :
      ∫ z, f z ∂μ = B.avg.eval (B.sample f) := by
    rw [sp f hf hb]
    refine congrArg _ (funext fun i => ?_)
    rw [grain,integral_map (by fun_prop) hf.aestronglyMeasurable]; rfl
  refine ⟨⟨μ,hμ,?_⟩, s⟩
  intro n
  refine ⟨by fun_prop, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  have c : Continuous (fun x => ∫ v, f (x,v) ∂gauss) :=
    continuous_of_dominated (by fun_prop)
      (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
      (integrable_const _) (Eventually.of_forall fun _ => by fun_prop)
  rw [integral_map (by fun_prop) (by fun_prop),integral_prod f (f.integrable _),
    ← B.position _ c, s _ (by fun_prop) (fun _ => f.norm_coe_le_norm _)]
  refine congrArg _ (funext fun i => ?_)
  exact int_map ((B.wind i).projects n) (fun u => f (B.pos i,u)) (by fun_prop)

/-- One-sided evaluation on an open subinterval, from a per-sector bound.
f need only bounded there. -/
theorem dominates {S : Shell d θ} (hS : B.Blended S) (a b : ℝ)
    (f : RailPoint → ℝ) (hf : Continuous f)
    {C : ℝ} (hc : ∀ z, z.1 ∈ Set.Ioo a b → |f z| ≤ C)
    (A : I → ℝ) {K : ℝ} (hA : ∀ i, 0 ≤ A i ∧ A i ≤ K)
    (h : ∀ i, B.pos i ∈ Set.Ioo a b → B.sample f i ≤ A i) :
    ∫ z in Prod.fst ⁻¹' Set.Ioo a b, f z ∂S.μ ≤ B.avg.eval A := by
  let w (n : ℕ) (x : ℝ) := min 1 (max 0 (n * min (x-a) (b-x)))
  let g (n : ℕ) (z : RailPoint) := w n z.1 * f z
  have wn n x (hx : x ∉ Set.Ioo a b) : w n x = 0 := by
    have : min (x-a) (b-x) ≤ 0 := le_of_not_gt fun p =>
      hx ⟨by cash,by cash⟩
    cash unfold [w]
  have cont n : Continuous (g n) := by unfold g w; fun_prop
  have gb n z : |g n z| ≤ |C| := by
    unfold g
    by_cases hz : z.1 ∈ Set.Ioo a b
    · cash [hc z hz] unfold [w]
    · rw [wn n _ hz,zero_mul]; cash
  have ge n i : B.sample (g n) i ≤ A i := by
    have e : B.sample (g n) i = w n (B.pos i) * B.sample f i :=
      integral_const_mul (μ:=(B.wind i).μ) (w n (B.pos i)) (fun z => f (B.pos i,z))
    rw [e]
    by_cases hi : B.pos i ∈ Set.Ioo a b
    · cash [hA i,h i hi] unfold [w]
    · rw [wn n _ hi,zero_mul]; exact (hA i).1
  rw [← integral_indicator (measurable_fst measurableSet_Ioo)]
  have tend (z : RailPoint) :
      Tendsto (fun n => g n z) atTop (𝓝 ((Prod.fst ⁻¹' Set.Ioo a b).indicator f z)) := by
    by_cases hz : z ∈ Prod.fst ⁻¹' Set.Ioo a b
    · rw [Set.indicator_of_mem hz]
      change a < z.1 ∧ _ at hz
      have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show 0 < min (z.1-a) (b-z.1) by cash)).eventually (eventually_ge_atTop 1)
      apply tendsto_const_nhds.congr'
      filter_upwards [ht] with n hn
      simp only [g,w,min_eq_left (hn.trans (le_max_right (0:ℝ) _)),one_mul]
    · rw [Set.indicator_of_notMem hz]
      simp [g,show ∀ n, w n z.1 = 0 from fun n => wn n _ hz]
  apply le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun _ => |C|) (fun n => (cont n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (gb n)) (Eventually.of_forall tend))
  intro n
  rw [hS (g n) (cont n) (gb n)]
  refine B.avg.le (C:=K+|C|) _ _ fun i => ⟨ge n i, ?_⟩
  have : |B.sample (g n) i| ≤ |C| := abs_int_le (fun _ => gb n _)
  cash [hA i]
