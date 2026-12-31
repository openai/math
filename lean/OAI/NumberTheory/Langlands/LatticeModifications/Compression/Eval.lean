module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.EvalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Batch
public import OAI.NumberTheory.Langlands.EN.EvalGood.EvalCalc

/-!
# Compression eval laws

Proof through batch propagation and integration of finite-experiment
measurements. For the cost we use the uniform trial estimate.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN MeasureTheory EvalGood

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
  {w : ℝ} {H : Geo finiteKit} {μ : Measure Ω} {fiber : Ω → Geo finiteKit}
  {reg : ∀ {A}, State H A → Prop}
  {eval : ∀ ω {A}, State H A → State (fiber ω) A}

private lemma closed_sq [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ]
    {x : Option Ω → ℝ}
    (near : ∀ ε > (0 : ℝ), ∃ y : Option Ω → ℝ, Integrates μ (fun i => y i ^ 2) ∧
      ∀ i, dist (x i) (y i) ≤ ε) :
    Integrates μ (fun i => x i ^ 2) := by
  obtain ⟨z,hz,dz⟩ := near 1 one_pos
  obtain ⟨M,b⟩ := hz.bound
  let C := 1 + √M
  have bx (i) : |x i| ≤ C :=
    (show |x i| ≤ |x i - z i| + |z i| by
      simpa using abs_add_le (x i - z i) (z i)).trans
      (add_le_add ((Real.dist_eq ..).symm.le.trans (dz i))
        (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (b i)))
  have pos : 0 < 2*C + 1 := by unfold C; positivity
  refine Integrates.closed fun ε he => ?_
  obtain ⟨y,h,d⟩ := near (min (ε / (2*C+1)) 1) (by positivity)
  refine ⟨_, h, fun i => ?_⟩
  have p := (Real.dist_eq ..).symm.le.trans (d i)
  rw [Real.dist_eq, sq_sub_sq, abs_mul]
  have q : |x i + y i| ≤ 2*C+1 := by
    obtain ⟨_,_⟩ := abs_le.mp (p.trans (min_le_right ..))
    obtain ⟨_,_⟩ := abs_le.mp (bx i)
    rw [abs_le]; constructor <;> linarith
  exact (mul_le_mul_of_nonneg_right q (abs_nonneg _)).trans
    ((le_div_iff₀' pos).mp (p.trans (min_le_left ..)))

namespace EvalSetup

variable (E : EvalSetup w H μ fiber (@reg) (@eval))
variable [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  {ι B : Type} [Fintype ι] [AddCommGroup B]
  {M : Lab finiteKit} {D : ALab finiteKit}
  {m : Msg ι B M} {J : Mark ι B D} {T : ℝ}
include E

lemma warm [ThermalNaturalAPI] : WarmBatch E.toEvalGood.batch w where
  good
    | none => E.good
    | some ω => E.good_fiber ω
  warm b _ u T hT := by
    obtain ⟨H₀,h₀,_,C,f,g,hf,hg,coh⟩ := E.common
    have h := ((ThermalNaturalAPI.transfer C f h₀ E.good.toBasic hf).state b u hT).2
    change reg (b.state H u T) ∧ ∀ ω, eval ω (b.state H u T) = b.state (fiber ω) u T
    rw [← h]
    exact ⟨(coh _ _).1, fun ω => ((coh _ _).2 ω).trans
      ((ThermalNaturalAPI.transfer C (g ω) h₀ (E.good_fiber ω).toBasic (hg ω)).state b u hT).2⟩

omit [Fintype ι] in
lemma fiber_ok {x : State H D.lab} (h : OK w m J T x) (hx : reg x) (ω : Ω) :
    OK w m J T (eval ω x) :=
  ⟨E.good_fiber ω, h.msg, h.mark, (E.toEvalGood.caps_eval_iff hx).mpr h.caps ω⟩

variable [ActAPI]

lemma integrates_deficit {A N : Lab finiteKit}
    {y : ∀ i, State (family H fiber i) (Scene A N M)} (hy : E.toEvalGood.batch.mark y) (t : ℝ) :
    Integrates μ (fun i => deficit t (y i)) :=
  ((E.toEvalGood.integrates_rate N).cmul t).sub
    (E.toEvalGood.integrates_busemann (mark_joint E.toEvalGood.batch A N M)
      (E.toEvalGood.batch.zero _) hy)

lemma integrates_reduced_sq {A N : Lab finiteKit}
    {y : ∀ i, State (family H fiber i) (Scene A N M)} (hy : E.toEvalGood.batch.mark y)
    (hT : 0 ≤ T) :
    Integrates μ (fun i => reduced T (y i) ^ 2) := by
  simp_rw [ActAPI.reduced_sq hT]
  exact (((E.toEvalGood.integrates_dist_sq hy (E.toEvalGood.batch.zero _)).sub
    ((E.toEvalGood.integrates_lon hy).cmul T)).add
    (((E.toEvalGood.integrates_rate M).cmul _).div _)).add
    ((E.integrates_deficit hy T).cmul T)

variable {x : ∀ i, State (family H fiber i) D.lab} [ThermalNaturalAPI]

variable [Finite B] [FiniteAPI] [RealAPI] [ReadAPI]

lemma integrates_red_sq (ok : ∀ i, OK w m J T (x i)) (hx : E.toEvalGood.batch.mark x) :
    Integrates μ (fun i => red m J T (x i) ^ 2) := by
  refine closed_sq fun ε he => ?_
  obtain ⟨A,N,y,hy,d⟩ := E.warm.near_trial ok hx (fun _ => reduced T)
    (fun i => ReadAPI.reduced_ok (ok i).good (ok i).nonneg _) he
  exact ⟨_, E.integrates_reduced_sq hy (ok none).nonneg, d⟩

omit [RealAPI] [ReadAPI] in

lemma integrates_cost (ok : ∀ i, OK w m J T (x i)) (hx : E.toEvalGood.batch.mark x) :
    Integrates μ (fun i => cost m J T (x i)) := by
  refine Integrates.closed fun ε he => ?_
  have h := ok none
  have hp := mul_nonneg h.nonneg h.pos.le
  have test := FiniteAPI.trials h.msg h.mark
  obtain ⟨δ,hd,f⟩ := test.uniform (show 0 < ε/(T*w+1) by positivity)
  obtain ⟨t,ht,_⟩ := test.full hd
  refine ⟨_, E.integrates_deficit (E.warm.mark_trial ok hx ht) T, fun i => ?_⟩
  rw [dist_comm, Real.dist_eq]
  refine (f t ht (ok i).good (ok i).caps).2.2.trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (show T*w ≤ T*w+1 by linarith)
    (by positivity)).trans (div_mul_cancel₀ ε (show T*w+1 ≠ 0 by positivity)).le

variable [RayAPI]

lemma proof {x : State H D.lab} (h : OK w m J T x) (hx : reg x) : EvalLaws E m J T x := by
  have hx' := E.toEvalGood.mark_orbit hx
  have ok : ∀ i : Option Ω, OK w m J T (orbit (@eval) x i)
    | none => h
    | some ω => E.fiber_ok h hx ω
  have cmp := E.warm.mark_compress ok hx'
  have co := E.integrates_cost ok hx'
  have re := E.integrates_red_sq ok hx'
  refine ⟨E.fiber_ok h hx, cmp.1, cmp.2, co.continuous, co.integral, ?_, re.integral⟩
  exact re.continuous.sqrt.congr fun ω =>
    Real.sqrt_sq (ok (some ω)).calib.red_nonneg

end EvalSetup

theorem evalAPI [FiniteAPI] [ActAPI] [ThermalNaturalAPI] [RealAPI] [ReadAPI] [RayAPI] :
    EvalAPI where
  laws E := E.proof

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
