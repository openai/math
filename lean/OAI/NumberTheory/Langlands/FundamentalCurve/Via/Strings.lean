module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Via.Columns

/-!
# Operators on columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Via

variable {ι κ τ H K : Type*}

section Algebra
variable [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
variable [Fintype ι]

/-- Linear combinations of columns. -/
def mix (a : Matrix κ ι ℂ) : Col ι H →ₗ[ℂ] Col κ H where
  toFun x := WithLp.toLp 2 (fun r => ∑ c, a r c • x c)
  map_add' x y := PiLp.ext (fun r => by
    change ∑ c, a r c • (x c + y c) = ∑ c, a r c • x c + ∑ c, a r c • y c
    simp [smul_add, Finset.sum_add_distrib])
  map_smul' t x := PiLp.ext (fun r => by
    change ∑ c, a r c • t • x c = t • ∑ c, a r c • x c
    simp [Finset.smul_sum, smul_comm t])

theorem mix_apply (a : Matrix κ ι ℂ) (x : Col ι H) (r) :
    mix a x r = ∑ c, a r c • x c := rfl

theorem mix_one [DecidableEq ι] (x : Col ι H) : mix 1 x = x :=
  PiLp.ext fun _ => by simp [mix_apply, Matrix.one_apply]

theorem mix_mul [Fintype κ] (a : Matrix τ κ ℂ) (b : Matrix κ ι ℂ) (x : Col ι H) :
    mix (a*b) x = mix a (mix b x) :=
  PiLp.ext fun _ => by
    simp only [mix_apply, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
    exact Finset.sum_comm

theorem cols_mix (f : H →ₗ[ℂ] K) (a : Matrix κ ι ℂ) (x : Col ι H) :
    cols f (mix a x) = mix a (cols f x) :=
  PiLp.ext fun _ => by simp [mix_apply, cols_apply]

theorem mv₂_base {A : Type*} [Semiring A] [Algebra ℂ A]
    (a : A →ₐ[ℂ] Module.End ℂ H) (m : Matrix ι ι ℂ) (x : Col ι H) :
    mv₂ a (m.map (algebraMap ℂ A)) x = mix m x :=
  PiLp.ext fun _ => of_base _ _ _ _

theorem mix_single [DecidableEq ι] (a : Matrix κ ι ℂ) (i : ι) (x : H) (j) :
    mix a (PiLp.single 2 i x) j = a j i • x := by
  simp [mix_apply, PiLp.single_apply]

end Algebra

variable [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
variable [Fintype ι]

@[fun_prop] theorem continuous_mix (a : Matrix κ ι ℂ) :
    Continuous (mix (H := H) a) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun _ => ?_
  fun_prop

/-- Apply operator coordinatewise. -/
def lines (f : H →L[ℂ] K) : Col ι H →L[ℂ] Col ι K where
  toLinearMap := cols f.toLinearMap
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    f.continuous.comp (PiLp.continuous_apply 2 _ i))

omit [Fintype ι] in
theorem lines_apply (f : H →L[ℂ] K) (x : Col ι H) (i) : lines f x i = f (x i) := rfl

theorem lines_mix (f : H →L[ℂ] K) (a : Matrix κ ι ℂ) (x : Col ι H) :
    lines f (mix a x) = mix a (lines f x) := cols_mix ..

omit [Fintype ι] in
theorem lines_single [DecidableEq ι] (f : H →L[ℂ] K) (i : ι) (x : H) :
    lines f (PiLp.single 2 i x) = PiLp.single 2 i (f x) :=
  PiLp.ext fun j => by by_cases h : j = i <;> simp [lines_apply, h]

/-- The invariant tensors for a family of right actions and coefficients
specified in the forward direction. -/
def knot {G : Type*} (u : G → H →L[ℂ] H) (m : G → Matrix ι ι ℂ) :
    Submodule ℂ (Col ι H) where
  carrier := {x | ∀ g, lines (u g) x = mix (m g) x}
  zero_mem' _ := by simp
  add_mem' := fun hx hy g => by rw [map_add,map_add,hx g,hy g]
  smul_mem' := fun t _ hx g => by rw [map_smul,map_smul,hx g]

instance {G : Type*} (u : G → H →L[ℂ] H) (m : G → Matrix ι ι ℂ) [CompleteSpace H] :
    CompleteSpace (knot u m) := by
  have : IsClosed (knot u m : Set (Col ι H)) := by
    change IsClosed {x | ∀ g, lines (u g) x = mix (m g) x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (lines _).continuous (continuous_mix _)
  exact IsClosed.completeSpace_coe

end OAI.NumberTheory.Langlands.FundamentalCurve.Via

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Via

open scoped InnerProductSpace

variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype ι]

theorem norm_lines (f : H →L[ℂ] K) (x : Col ι H)
    (h : ∀ i, ‖f (x i)‖ = ‖x i‖) : ‖lines f x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [lines_apply, h]

section
variable [CompleteSpace H] [CompleteSpace K]

theorem adjoint_lines (f : H →L[ℂ] K) :
    (lines (ι := ι) f).adjoint = lines f.adjoint := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, lines_apply, ContinuousLinearMap.adjoint_inner_right]

end

/-- Applying a unitary gauge. -/
def swing {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    [DecidableEq ι] [CompleteSpace H] (a : A →⋆ₐ[ℂ] H →L[ℂ] H) (u : Gauge ι A) :
    Col ι H →ₗᵢ[ℂ] Col ι H :=
  ⟨mv₂ (alg a) u.val, norm_mv₂ a u⟩

variable [CompleteSpace H] [CompleteSpace K]

theorem norm_adjoint_iso (f : H →L[ℂ] K) (y : K) (h : f (f.adjoint y) = y) :
    ‖f.adjoint y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_right, h,
    inner_self_eq_norm_sq]

theorem adjoint_eq_of_norm (f : H →L[ℂ] K) (h : ∀ y, f (f.adjoint y) = y)
    (x : H) (y : K) (e : f x = y) (n : ‖x‖ = ‖y‖) : x = f.adjoint y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, norm_sub_sq (𝕜 := ℂ), n,
    ContinuousLinearMap.adjoint_inner_right, e, inner_self_eq_norm_sq,
    norm_adjoint_iso f y (h y)]
  ring

def Hairpin (f : H →L[ℂ] K) := ∀ y, f (f.adjoint y) = y

theorem Hairpin.lines {f : H →L[ℂ] K} (h : Hairpin f) :
    Hairpin (lines (ι := ι) f) := by
  intro y
  rw [adjoint_lines]
  exact PiLp.ext (fun _ => h _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Via
