module

public import OAI.NumberTheory.Langlands.ED.LocalAPI
public import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-! # A diagonal criterion for convergence -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace

open Filter Topology

variable [Division] {R : Arith} {s : Scalar R}
variable {d : Type} [Fintype d] {A : Diagram d R.B}

/-- Convergence of ambient vectors and just the diagonal. -/
structure Tracks (s : Scalar R) (v : (d → ℂ) →ₗ[ℂ] s.H)
    (A : ℕ → Diagram d R.B) : Prop where
  horizontal (n) : s.Horizontal (A n)
  vectors (x) : Tendsto (fun n => s.vec (A n) x) atTop (𝓝 (v x))
  diagonal (i : d) : let e := Pi.basisFun ℂ d i
    Tendsto (fun n => (gram (A n) e e).re) atTop (𝓝 (‖v e‖^2))

def slack (s : Scalar R) (A : Diagram d R.B) (x : d → ℂ) : ℝ :=
  √((gram A x x).re - ‖s.vec A x‖^2)

omit [Division] in
private lemma core_bounds {E : Type} [AddCommGroup E] [Module ℂ E]
    (B : Module.Basis d ℂ E) (p : PreInnerProductSpace.Core ℂ E)
    (f : E → ℝ) (hf : ∀ x, f x = √(p.inner x x).re) (x y : E) :
    f x ≤ ∑ i, ‖B.repr x i‖ * f (B i) ∧ ‖p.inner x y‖ ≤ f x * f y := by
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (c := p)
  let := InnerProductSpace.ofCore p
  have : f = fun x => ‖x‖ := funext hf
  rw [this]
  refine ⟨?_, norm_inner_le_norm (𝕜 := ℂ) x y⟩
  simpa [B.sum_repr, norm_smul] using
    norm_sum_le Finset.univ (fun i => B.repr x i • B i)

variable [Division.Laws] [PencilExtension.{0}] [R.Compatible]

lemma slack_bounds (hs : s.Valid) (a : s.Horizontal A) (x y : d → ℂ) :
    slack s A x ≤ ∑ i, ‖x i‖ * slack s A (Pi.basisFun ℂ d i) ∧
      ‖gram A y x - ⟪s.vec A x, s.vec A y⟫_ℂ‖ ≤ slack s A x * slack s A y := by
  let p : PreInnerProductSpace.Core ℂ (d → ℂ) :=
    { inner := fun x y => gram A y x - ⟪s.vec A x, s.vec A y⟫_ℂ
      conj_inner_symm := fun _ _ => by rw [map_sub, a.conj_gram hs, inner_conj_symm]
      re_inner_nonneg := fun x => by
        simpa [pow_two] using sub_nonneg.mpr (a.norm_sq_le hs x)
      add_left := fun _ _ _ => by
        rw [a.gram_add_right hs, map_add, inner_add_left]; ring
      smul_left := fun _ _ _ => by
        rw [a.gram_smul_right hs, map_smul, inner_smul_left, mul_sub] }
  have he (x) : slack s A x = √(p.inner x x).re := by
    change slack s A x = √(gram A x x - ⟪s.vec A x, s.vec A x⟫_ℂ).re
    simp [slack, pow_two]
  simpa only [Pi.basisFun_repr] using! core_bounds (Pi.basisFun ℂ d) p _ he x y

namespace Tracks

variable {F : ℕ → Diagram d R.B} {v : (d → ℂ) →ₗ[ℂ] s.H}
    (h : Tracks s v F) (hs : s.Valid)
include h hs

lemma slack_limit (x) : Tendsto (fun n => slack s (F n) x) atTop (𝓝 0) := by
  have b (i : d) : Tendsto (fun n => slack s (F n) (Pi.basisFun ℂ d i)) atTop (𝓝 0) := by
    simpa [slack] using
      ((h.diagonal i).sub ((h.vectors (Pi.basisFun ℂ d i)).norm.pow 2)).sqrt
  apply squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (slack_bounds hs (h.horizontal n) x x).1)
  simpa using tendsto_finsetSum Finset.univ (fun i _ => (b i).const_mul ‖x i‖)

theorem gram_limit (x y) :
    Tendsto (fun n => gram (F n) x y) atTop (𝓝 ⟪v y, v x⟫_ℂ) := by
  have zero := squeeze_zero_norm (fun n => (slack_bounds hs (h.horizontal n) y x).2)
    (by simpa using (h.slack_limit hs y).mul (h.slack_limit hs x))
  simpa using zero.add ((h.vectors y).inner (h.vectors x))

theorem omega_limit [SkewAPI] (x y) :
    Tendsto (fun n => s.homega (F n) x y) atTop (𝓝 (s.omega (v x) (v y))) := by
  have bound (n) :
      ‖s.homega (F n) x y - s.omega (s.vec (F n) x) (s.vec (F n) y)‖ ≤
        slack s (F n) x * slack s (F n) y := by
    unfold slack
    rw [← Real.sqrt_mul (sub_nonneg.mpr ((h.horizontal n).norm_sq_le hs x))]
    exact Real.le_sqrt_of_sq_le (SkewAPI.error hs (h.horizontal n) x y)
  have zero := squeeze_zero_norm bound
    (by simpa using (h.slack_limit hs x).mul (h.slack_limit hs y))
  have cont : Continuous (fun p : s.H × s.H => s.omega p.1 p.2) := by fun_prop
  simpa [Function.comp_def] using zero.add
    ((cont.tendsto _).comp ((h.vectors x).prodMk_nhds (h.vectors y)))

end Tracks
end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
