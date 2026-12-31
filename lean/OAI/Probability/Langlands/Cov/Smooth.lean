module

public import OAI.Probability.Langlands.Cov.Topology
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Smoothness of the covariance chart

Elementary use of functional calculus: to prove regularity of exp at A,
if B is in the kernel of the differential then B commutes with exp A
(differentiate the commutation identity). Thus B commutes with A by
continuous functional calculus. But along commuting directions the
derivative of exp is just multiplication by exp A.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "mat" => Matrix ι ι ℂ

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem comm_aux (A : Herm ι) (B : mat) (h : Commute (exp A).val B) :
    Commute ((2 : ℝ) • A.val) B := by
  rw [← Herm.val_smul, ← CFC.log_exp _ (((2 : ℝ) • A).isHermitian)]
  exact h.cfc_real _

open scoped Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius

/-- Matrix of exp as Hermitian. -/
def expH (A : Herm ι) : Herm ι := (exp A).herm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : WithTop ℕ∞} {x : E}

omit [DecidableEq ι] in
theorem contDiffAt_herm_iff {g : E → Herm ι} :
    ContDiffAt ℝ n g x ↔ ContDiffAt ℝ n (fun y ↦ (g y).val) x := by
  refine ⟨fun h ↦ (Herm.valL (ι := ι)).contDiff.contDiffAt.comp x h, fun h ↦ ?_⟩
  let p : mat →L[ℝ] Herm ι := (Herm.space ι).orthogonalProjectionOnto
  have e : g = p ∘ (fun y ↦ (g y).val) := funext fun y ↦
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Herm.space ι) (g y)).symm
  rw [e]
  exact p.contDiff.contDiffAt.comp x h

theorem contDiff_exp : ContDiff ℝ n (fun H : Herm ι ↦ (exp H).val) :=
  (contDiff_iff_contDiffAt.mpr (fun _ ↦ (NormedSpace.exp_analytic _).contDiffAt)).comp
    ((contDiff_const (c := (2 : ℝ))).smul (Herm.valL (ι := ι)).contDiff)

@[fun_prop]
theorem contDiff_expH : ContDiff ℝ n (expH (ι := ι)) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_herm_iff.mpr contDiff_exp.contDiffAt

theorem differentiable_expH : Differentiable ℝ (expH (ι := ι)) :=
  (contDiff_expH (n := 1)).differentiable (by simp)

private theorem line_deriv (A B : Herm ι) :
    HasDerivAt (fun s : ℝ ↦ (exp (A + s • B)).val) ((fderiv ℝ expH A) B).val 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ A + s • B) B 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
  have h' := (differentiable_expH _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  simp only [zero_smul, add_zero] at h'
  exact (Herm.valL (ι := ι)).hasFDerivAt.comp_hasDerivAt 0 h'

theorem fderiv_expH_comm {A B : Herm ι}
    (h : Commute ((2 : ℝ) • A.val) B.val) :
    ((fderiv ℝ expH A) B).val = (exp A).val * ((2 : ℝ) • B.val) := by
  refine (line_deriv A B).unique ?_
  have e (s : ℝ) : (exp (A + s • B)).val =
      (exp A).val * NormedSpace.exp (s • ((2 : ℝ) • B.val)) := by
    rw [val_exp, val_exp, Herm.val_add, Herm.val_smul, smul_add, smul_comm _ s]
    exact NormedSpace.exp_add_of_commute ((h.smul_right _).smul_right _)
  simp only [e]
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using!
    (hasDerivAt_exp_smul_const ((2 : ℝ) • B.val) (0 : ℝ)).const_mul (exp A).val

theorem injective_fderiv_expH (A : Herm ι) : Function.Injective (fderiv ℝ expH A) := by
  refine (injective_iff_map_eq_zero _).mpr fun B hB ↦ ?_
  have h := line_deriv A B
  rw [hB, Herm.val_zero] at h
  have h₁ : HasDerivAt (fun s : ℝ ↦ (A + s • B).val) B.val 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const B.val).const_add A.val
  have hc : Commute (exp A).val B.val := by
    have he (C : Herm ι) : (exp C).val * C.val = C.val * (exp C).val :=
      ((Commute.refl C.val).smul_left (2 : ℝ)).exp_left
    have h₂ := h.mul h₁
    simp only [Pi.mul_def, he] at h₂
    simpa using! h₂.unique (h₁.mul h)
  have hz := fderiv_expH_comm (comm_aux A B.val hc)
  rw [hB, Herm.val_zero] at hz
  have : (2 : ℝ) • B.val = 0 := (exp A).isUnit.mul_right_eq_zero.mp hz.symm
  exact Herm.ext ((smul_eq_zero.mp this).resolve_left (by norm_num))

theorem exists_hasFDerivAt_expH (A : Herm ι) :
    ∃ L : Herm ι ≃L[ℝ] Herm ι, HasFDerivAt expH (L : Herm ι →L[ℝ] Herm ι) A :=
  ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ expH A)
    (LinearMap.ker_eq_bot.mpr (injective_fderiv_expH A))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (injective_fderiv_expH A))), (differentiable_expH A).hasFDerivAt⟩

/-- Half-log (arbitrary outside positive cone). -/
def logH : Herm ι → Herm ι := Function.invFun expH

theorem expH_injective : Function.Injective (expH (ι := ι)) :=
  fun _ _ h ↦ log_spec.2.1.injective (Point.ext (congrArg Herm.val h))

@[simp] theorem logH_expH (A : Herm ι) : logH (expH A) = A :=
  Function.leftInverse_invFun expH_injective A

theorem expH_log (Q : Point ι) : expH (log Q) = Q.herm := by simp [expH]

@[simp]
theorem logH_herm (Q : Point ι) : logH Q.herm = log Q := by rw [← expH_log, logH_expH]

private theorem logH_aux (A : Herm ι) :
    ContDiffAt ℝ ⊤ logH (expH A) ∧
      ∀ᶠ B in 𝓝 (expH A), expH (logH B) = B := by
  obtain ⟨L,h⟩ := exists_hasFDerivAt_expH A
  have hf := (contDiff_expH (n := ⊤)).contDiffAt (x := A)
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph expH h hn
  have ht : expH A ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target h hn
  have hi := e.open_target.eventually_mem ht
  constructor
  · apply (hf.to_localInverse h hn).congr_of_eventuallyEq
    filter_upwards [hi] with B hB
    change logH B = e.symm B
    exact (congrArg logH (e.right_inv hB)).symm.trans (logH_expH _)
  · filter_upwards [hi] with B hB
    have : expH (e.symm B) = B := e.right_inv hB
    rw [← this, logH_expH]

theorem contDiffAt_logH (Q : Point ι) : ContDiffAt ℝ n logH Q.herm :=
  expH_log Q ▸ (logH_aux (log Q)).1.of_le le_top

theorem eventually_expH_logH (Q : Point ι) :
    ∀ᶠ B in 𝓝 Q.herm, expH (logH B) = B := expH_log Q ▸ (logH_aux (log Q)).2

@[simp] theorem expH_zero : expH (0 : Herm ι) = 1 := Herm.ext (by simp [expH])

@[simp] theorem logH_one : logH (1 : Herm ι) = 0 := by rw [← expH_zero, logH_expH]

theorem fderiv_expH_zero_apply (B : Herm ι) : fderiv ℝ expH 0 B = (2 : ℝ) • B := by
  apply Herm.ext
  rw [fderiv_expH_comm]
  · simp
  · simp [Commute, SemiconjBy]

theorem fderiv_logH_one_apply (B : Herm ι) : fderiv ℝ logH 1 B = (2 : ℝ)⁻¹ • B := by
  have hd : DifferentiableAt ℝ logH (expH (0 : Herm ι)) :=
    (logH_aux 0).1.differentiableAt (by simp)
  have hc := fderiv_comp 0 hd (differentiable_expH _)
  rw [show logH ∘ expH (ι := ι) = id from funext logH_expH, expH_zero, fderiv_id] at hc
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    fderiv_expH_zero_apply, smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using
      DFunLike.congr_fun hc.symm ((2 : ℝ)⁻¹ • B)

variable {p q : E → Point ι}

theorem contDiffAt_log (hp : ContDiffAt ℝ n (fun y ↦ (p y).val) x) :
    ContDiffAt ℝ n (fun y ↦ log (p y)) x := by
  simpa [Function.comp_def] using
    (contDiffAt_logH (p x)).comp x (f := fun y ↦ (p y).herm) (contDiffAt_herm_iff.mpr hp)

theorem contDiffAt_exp {g : E → Herm ι} (h : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ (exp (g y)).val) x :=
  contDiff_exp.contDiffAt.comp x h

theorem contDiffAt_pow {a : E → ℝ} (hp : ContDiffAt ℝ n (fun y ↦ (p y).val) x)
    (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ (pow (p y) (a y)).val) x :=
  contDiffAt_exp (ha.smul (contDiffAt_log hp))

theorem contDiffAt_root (hp : ContDiffAt ℝ n (fun y ↦ (p y).val) x) :
    ContDiffAt ℝ n (fun y ↦ (root (p y)).val) x :=
  contDiffAt_pow hp contDiffAt_const

theorem contDiffAt_inv (hp : ContDiffAt ℝ n (fun y ↦ (p y).val) x) :
    ContDiffAt ℝ n (fun y ↦ (p y)⁻¹.val) x := by
  simpa using contDiffAt_exp (contDiffAt_log hp).neg

theorem contDiffAt_smul {g : E → Frame ι} (hg : ContDiffAt ℝ n (fun y ↦ (g y : mat)) x)
    (hp : ContDiffAt ℝ n (fun y ↦ (p y).val) x) :
    ContDiffAt ℝ n (fun y ↦ (g y • p y).val) x :=
  (hg.mul hp).mul (((starL ℝ : mat ≃L[ℝ] mat)).contDiff.contDiffAt.comp x hg)

theorem contDiffAt_tail_log (hp : ContDiffAt ℝ n (fun y ↦ (p y).val) x)
    (hq : ContDiffAt ℝ n (fun y ↦ (q y).val) x) :
    ContDiffAt ℝ n (fun y ↦ log ((p y).frame⁻¹ • q y)) x := by
  refine contDiffAt_log (contDiffAt_smul ?_ hq)
  simp only [Matrix.GeneralLinearGroup.coe_inv, Point.coe_frame]
  exact contDiffAt_inv (contDiffAt_root hp)

theorem contDiffAt_line {a : E → ℝ}
    (hp : ContDiffAt ℝ n (fun y ↦ (p y).val) x)
    (hq : ContDiffAt ℝ n (fun y ↦ (q y).val) x)
    (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ (line (p y) (q y) (a y)).val) x :=
  contDiffAt_smul (g := fun y ↦ (p y).frame) (contDiffAt_root hp)
    (contDiffAt_exp (ha.smul (contDiffAt_tail_log hp hq)))

theorem contDiffAt_mid
    (hp : ContDiffAt ℝ n (fun y ↦ (p y).val) x)
    (hq : ContDiffAt ℝ n (fun y ↦ (q y).val) x) :
    ContDiffAt ℝ n (fun y ↦ (mid (p y) (q y)).val) x :=
  contDiffAt_line hp hq contDiffAt_const

theorem exists_dist_bound (hp : ContDiffAt ℝ 1 (fun y ↦ (p y).val) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
      dist (p y) (p z) ≤ C * dist y z := by
  have hg : ContDiffAt ℝ 1 (fun w : E × E ↦ log ((p w.1).frame⁻¹ • p w.2)) (x,x) :=
    contDiffAt_tail_log (hp.comp (x,x) (g := fun y ↦ (p y).val) (f := Prod.fst) contDiffAt_fst)
      (hp.comp (x,x) (g := fun y ↦ (p y).val) (f := Prod.snd) contDiffAt_snd)
  obtain ⟨C,t,ht,h⟩ := hg.exists_lipschitzOnWith
  rw [nhds_prod_eq, mem_prod_same_iff] at ht
  obtain ⟨s,hs,hst⟩ := ht
  refine ⟨C,C.coe_nonneg,s,hs,fun y hy z hz ↦ ?_⟩
  rw [dist_eq]
  simpa [Prod.dist_eq, dist_comm z y] using
    h.dist_le_mul (y,z) (hst ⟨hy,hz⟩) (y,y) (hst ⟨hy,hy⟩)

end OAI.Probability.Langlands.Cov
