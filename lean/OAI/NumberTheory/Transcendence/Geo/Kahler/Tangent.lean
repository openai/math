module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtBar
public import OAI.NumberTheory.Transcendence.Geo.Kahler.LefFurther
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-!
# Tangent Lefschetz triple

Positivity condition on two-forms and sl₂ on exterior algebra:
raising is multiplication by the positive form, lowering is a sum of
double contractions in an orthonormal frame.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Module Ext
open scoped ComplexConjugate ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]

/-! ### Complex structure and Weil operator -/

def J : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E

omit [FiniteDimensional ℝ E] in
lemma J_apply (v : E) : J v = Complex.I • v := by rfl
omit [FiniteDimensional ℝ E] in
@[simp] lemma J_J (v : E) : J (J v) = -v := by simp [J_apply, smul_smul]

/-- Weil operator (i on (1,0)-forms). -/
def weil : Ext E ≃ₐ[ℂ] Ext E :=
  AlgEquiv.ofAlgHom (pull J) (pull (-J))
    (by rw [← pull_comp, ← pull_id]; congr 1; ext; simp)
    (by rw [← pull_comp, ← pull_id]; congr 1; ext; simp)

lemma weil_def (x : Ext E) : weil x = pull J x := by rfl
lemma weil_symm_def (x : Ext E) : weil.symm x = pull (-J) x := by rfl

lemma weil_weil (x : Ext E) : weil (weil x) = sign x := by
  rw [weil_def, weil_def]
  refine DFunLike.congr_fun (show (pull J).comp (pull J) = sign from ?_) x
  ext ℓ
  simp
  rw [← map_neg]
  congr 1
  ext
  simp

lemma weil_pull (g : E →L[ℝ] F) (hg : ∀ v, g (J v) = J (g v)) (x : Ext F) :
    weil (pull g x) = pull g (weil x) := by
  rw [weil_def, weil_def]
  refine DFunLike.congr_fun (show (pull J).comp (pull g) = (pull g).comp (pull J) from ?_) x
  rw [← pull_comp, ← pull_comp]
  exact congrArg pull (ContinuousLinearMap.ext hg)

omit [FiniteDimensional ℝ E] in
lemma real_dim : finrank ℝ E = 2 * finrank ℂ E := by
  rw [← finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]

/-! ### Positive forms -/

/-- Tangent positivity. -/
structure Positive (ω : Ext E) : Prop where
  deg : HasDeg ω 2
  real : bar ω = ω
  weil_eq : weil ω = ω
  pos : ∀ v, v ≠ 0 → 0 < eval ![v, J v] ω

variable {ω : Ext E} {τ : Ext F}

lemma Positive.pull_of_injective (h : Positive τ) (g : E →L[ℝ] F)
    (hg : ∀ v, g (J v) = J (g v)) (hi : Function.Injective g) : Positive (pull g τ) where
  deg := h.deg.pull g
  real := by rw [bar_pull, h.real]
  weil_eq := by rw [weil_pull g hg, h.weil_eq]
  pos v hv := by
    rw [eval_pull, show (fun i => g (![v, J v] i)) = ![g v, J (g v)] by
      funext i; fin_cases i <;> simp [hg]]
    exact h.pos _ ((map_ne_zero_iff _ hi).mpr hv)

lemma Positive.smul (h : Positive ω) (c : ℂ) (hc : 0 < c) : Positive (c • ω) where
  deg := h.deg.smul c
  real := by rw [bar_smul, Complex.conj_eq_iff_im.mpr hc.2.symm, h.real]
  weil_eq := by rw [map_smul, h.weil_eq]
  pos v hv := by rw [map_smul, smul_eq_mul]; exact mul_pos hc (h.pos v hv)

omit [NormedSpace ℂ E] in
private lemma aug_smul (r : ℝ) (x : Ext E) :
    aug (r • x) = r • aug x := map_smul (aug.restrictScalars ℝ) r x

/-- Metric dual covector. -/
def flat (ω : Ext E) : E →ₗ[ℝ] Cov E where
  toFun v := LinearMap.toContinuousLinearMap
    { toFun := fun w => aug (contract (J w) (contract v ω))
      map_add' := by simp
      map_smul' := by simp [aug_smul] }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [aug_smul]

lemma flat_apply (ω : Ext E) (v w : E) : flat ω v w = eval ![v, J w] ω := by
  rw [eval_succ, eval_succ, eval_zero]
  rfl

namespace Positive
variable (h : Positive ω)
include h

lemma flat_J (v w : E) : flat ω (J v) w = eval ![v, w] ω := by
  nth_rw 2 [← h.weil_eq]
  rw [flat_apply, weil_def, eval_pull]
  congr 2
  funext i
  fin_cases i <;> rfl

lemma flat_J_J (v w : E) : flat ω (J v) (J w) = flat ω v w := by
  rw [h.flat_J, flat_apply]

lemma flat_comm (v w : E) : flat ω v w = flat ω w v := by
  calc
    _ = -flat ω (J (J v)) w := by simp
    _ = _ := by
      rw [h.flat_J, flat_apply]
      simp only [eval_succ, eval_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      rw [contract_comm, map_neg, neg_neg]

lemma flat_real (v w : E) : ((flat ω v w).re : ℂ) = flat ω v w := by
  rw [flat_apply, ← Complex.conj_eq_iff_re, ← eval_bar, h.real]

lemma flat_pos (v : E) (hv : v ≠ 0) : 0 < flat ω v v :=
  (flat_apply ω v v).symm ▸ h.pos v hv

lemma bar_flat (v : E) : bar (ι (flat ω v)) = ι (flat ω v) := by
  rw [bar_ι, ι_inj]
  ext w
  rw [Cov.bar_apply, Complex.conj_eq_iff_re, h.flat_real]

lemma contract_eq (v : E) : contract v ω = ι (flat ω (J v)) := by
  refine HasDeg.ext_eval (n := 1) (h.deg.contract v) (hasDeg_ι _) ?_
  intro w
  rw [eval_ι, h.flat_J, eval_succ ![v, w 0]]
  congr 2
  funext i
  fin_cases i; rfl

lemma weil_flat (v : E) : weil (ι (flat ω v)) = -ι (flat ω (J v)) := by
  rw [weil_def, pull_ι, ← map_neg, ι_inj]
  ext w
  calc
    _ = flat ω (J v) (J (J w)) := (h.flat_J_J v (J w)).symm
    _ = _ := by simp

end Positive

/-! ### A Parseval frame -/

private lemma parseval {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : InnerProductSpace.Core ℝ V) :
    letI := g.toInner
    ∃ b : Fin (finrank ℝ V) → V, (∀ i, inner ℝ (b i) (b i) = 1) ∧
      ∀ v, ∑ i, inner ℝ (b i) v • b i = v := by
  let := g
  let := g.toNormedAddCommGroup
  let := InnerProductSpace.ofCore g.toCore
  let b := stdOrthonormalBasis ℝ V
  exact ⟨b, fun i => (b.inner_eq_ite i i).trans (ite_eq_left rfl), b.sum_repr'⟩

structure IsFrame (ω : Ext E) (b : Fin (finrank ℝ E) → E) : Prop where
  one (i) : flat ω (b i) (b i) = 1
  sum (v : E) : ∑ i, (flat ω (b i) v).re • b i = v

lemma Positive.exists_frame (h : Positive ω) : ∃ b, IsFrame ω b := by
  let g : InnerProductSpace.Core ℝ E :=
    { inner v w := (flat ω v w).re
      conj_inner_symm v w := by rw [h.flat_comm]; rfl
      add_left := by simp
      smul_left := by simp
      re_inner_nonneg v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (h.flat_pos v hv).1.le
      definite v hv := by_contra fun hne => (h.flat_pos v hne).1.ne' hv }
  obtain ⟨b, hone, hsum⟩ := parseval g
  refine ⟨b, ?_, hsum⟩
  intro i
  rw [← h.flat_real]
  exact_mod_cast hone i

open Classical in
def frame (ω : Ext E) : Fin (finrank ℝ E) → E :=
  if h : Positive ω then h.exists_frame.choose else 0

lemma Positive.isFrame (h : Positive ω) : IsFrame ω (frame ω) := by
  rw [frame, dite_eq_left h]
  exact h.exists_frame.choose_spec

variable {b : Fin (finrank ℝ E) → E}

lemma IsFrame.rotated (hb : IsFrame ω b) (h : Positive ω) :
    IsFrame ω (fun i => J (b i)) where
  one i := by rw [h.flat_J_J, hb.one]
  sum v := by
    obtain ⟨w,rfl⟩ : ∃ w, J w = v := ⟨-J v, by simp⟩
    simp only [h.flat_J_J, ← map_smul J, ← map_sum, hb.sum]

lemma IsFrame.sum_cov (hb : IsFrame ω b) (h : Positive ω) (ℓ : Cov E) :
    ∑ i, ℓ (b i) • flat ω (b i) = ℓ := by
  ext v
  rw [sum_apply]
  conv_rhs => rw [← hb.sum v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, map_smul, smul_eq_mul, Complex.real_smul,
    h.flat_real, mul_comm]

lemma Positive.exists_flat (h : Positive ω) (ℓ : E →L[ℝ] ℝ) :
    ∃ v, flat ω v = Complex.ofRealCLM.comp ℓ := by
  obtain ⟨b,hb⟩ := h.exists_frame
  refine ⟨∑ i, ℓ (b i) • b i, ?_⟩
  rw [map_sum, ← hb.sum_cov h (Complex.ofRealCLM.comp ℓ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact (algebraMap_smul ℂ (ℓ (b i)) (flat ω (b i))).symm

variable {x : Ext E} {k : ℤ}

lemma IsFrame.euler (hb : IsFrame ω b) (h : Positive ω) (hx : HasDeg x k) :
    ∑ i, ι (flat ω (b i)) * contract (b i) x = (k:ℂ) • x := by
  induction hx using HasDeg.induction with
  | zero | algebraMap => simp
  | add x y k _ _ hx hy =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, smul_add]
  | ι_mul ℓ x k _ hx =>
    rw [Int.cast_add, add_smul, Int.cast_one, one_smul, ← mul_smul_comm, ← hx]
    nth_rw 2 [← hb.sum_cov h ℓ]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [contract_ι_mul, mul_sub, map_smul, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc _ (ι ℓ), ι_comm _ ℓ, neg_mul, mul_assoc, sub_neg_eq_add]

/-! ### Weight operator -/

/-- Centered grading. -/
def extWeight : End ℂ (Ext E) :=
  ∑ k ∈ Finset.Icc 0 (finrank ℝ E : ℤ), ((k:ℂ) - finrank ℂ E) • proj k

lemma extWeight_eq (hx : HasDeg x k) :
    extWeight x = ((k:ℂ) - finrank ℂ E) • x := by
  by_cases h : x = 0
  · simp [h]
  rw [extWeight, LinearMap.sum_apply, Finset.sum_eq_single_of_mem k
    (Finset.mem_Icc.mpr (hx.bounds h))]
  · rw [LinearMap.smul_apply, hx.proj_self]
  · intro j _ hj
    rw [LinearMap.smul_apply, hx.proj_eq, ite_eq_right hj, smul_zero]

lemma proj_extWeight (x : Ext E) (k : ℤ) :
    proj k (extWeight x) = ((k:ℂ) - finrank ℂ E) • proj k x := by
  induction x using homogeneous_induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  | hom n x hx =>
    rw [extWeight_eq hx, map_smul, hx.proj_eq]
    split
    · subst k; rfl
    · simp

lemma hasDeg_of_extWeight (h : extWeight x = ((k:ℂ) - finrank ℂ E) • x) :
    HasDeg x k := by
  refine proj_eq_self_iff.mp (ext_proj fun j => ?_)
  rw [proj_proj]
  split
  · subst j; rfl
  · rename_i hne
    by_contra h0
    have he := proj_extWeight x j
    rw [h, map_smul] at he
    exact hne <| Int.cast_injective <| sub_left_inj.mp <|
      smul_left_injective ℂ (Ne.symm h0) he.symm

lemma extWeight_pull (g : E →L[ℝ] F) (hd : finrank ℂ E = finrank ℂ F) (x : Ext F) :
    extWeight (pull g x) = pull g (extWeight x) := by
  induction x using homogeneous_induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | hom k x hx => rw [extWeight_eq hx, extWeight_eq (hx.pull g), hd, map_smul]

lemma extWeight_lie (A : End ℂ (Ext E)) (n : ℤ)
    (hA : ∀ x k, HasDeg x k → HasDeg (A x) (k+n)) :
    ⁅extWeight (E := E), A⁆ = (n:ℂ) • A := by
  ext x
  induction x using homogeneous_induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom k x hx =>
    change extWeight (A x) - A (extWeight x) = (n:ℂ) • A x
    rw [extWeight_eq hx, extWeight_eq (hA _ _ hx), map_smul, Int.cast_add]
    module

/-! ### Raising and lowering -/

def lower (ω : Ext E) : End ℂ (Ext E) :=
  (2:ℂ)⁻¹ • ∑ i, (contract (J (frame ω i))).comp (contract (frame ω i))

lemma lower_def (ω x : Ext E) :
    lower ω x = (2:ℂ)⁻¹ • ∑ i, contract (J (frame ω i)) (contract (frame ω i) x) := by
  simp [lower, LinearMap.sum_apply]

lemma lower_deg (ω : Ext E) (hx : HasDeg x k) : HasDeg (lower ω x) (k-2) := by
  rw [lower_def, show k-2=k-1-1 by omega]
  exact (hasDeg_sum fun _ _ => (hx.contract _).contract _).smul _

lemma lower_one (ω : Ext E) : lower ω 1 = 0 := by simp [lower_def]

lemma lower_bar (ω x : Ext E) : lower ω (bar x) = bar (lower ω x) := by
  simp [lower_def, contract_bar, map_ofNat]

lemma lower_nil (ω : Ext E) (m : ℕ) (hm : finrank ℂ E < m) :
    lower ω ^ m = 0 := by
  ext x
  induction x using homogeneous_induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom k x hx =>
    by_cases he : x = 0
    · simp [he]
    have hd (n : ℕ) : HasDeg ((lower ω ^ n) x) (k-2*n) := by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ', End.mul_apply, show k-2*n.succ=k-2*n-2 by omega]
        exact lower_deg _ ih
    have := hx.bounds he
    rw [real_dim] at this
    exact (hd m).eq_zero_of_neg (by omega)

namespace Positive
variable (h : Positive ω)
include h

lemma pow_eq_zero (m : ℕ) (hm : finrank ℂ E < m) : ω ^ m = 0 := by
  apply (h.deg.pow m).eq_zero_of_lt
  rw [real_dim]
  omega

lemma sign_eq : sign ω = ω := by rw [h.deg.sign_eq]; norm_num

lemma contract_mul (v : E) (x : Ext E) :
    contract v (ω * x) = ι (flat ω (J v)) * x + ω * contract v x := by
  rw [Ext.contract_mul, h.contract_eq, h.sign_eq]

private lemma summand (v : E) (hv : flat ω v v = 1) (x : Ext E) :
    ω * contract (J v) (contract v x) - contract (J v) (contract v (ω * x)) =
      ι (flat ω v) * contract v x + ι (flat ω (J v)) * contract (J v) x - x := by
  rw [h.contract_mul v, map_add, h.contract_mul (J v), contract_ι_mul,
    h.flat_J_J, hv, one_smul, J_J, map_neg, map_neg, neg_mul]
  abel

lemma comm (x : Ext E) : ω * lower ω x - lower ω (ω * x) = extWeight x := by
  induction x using homogeneous_induction with
  | add x y hx hy =>
    rw [map_add, mul_add, mul_add, map_add, map_add, ← hx, ← hy]; abel
  | hom k x hx =>
    rw [lower_def, lower_def, mul_smul_comm, ← smul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp only [h.summand _ (h.isFrame.one _), Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [h.isFrame.euler h hx, (h.isFrame.rotated h).euler h hx, extWeight_eq hx]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, real_dim, ← Nat.cast_smul_eq_nsmul ℂ,
      ← add_smul, ← sub_smul, smul_smul, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring

lemma raise_nil (m : ℕ) (hm : finrank ℂ E < m) :
    Algebra.lmul ℂ (Ext E) ω ^ m = 0 := by rw [← map_pow, h.pow_eq_zero m hm, map_zero]

@[expose] def triple : LefTriple ℂ (Ext E) where
  h := extWeight
  e := Algebra.lmul ℂ _ ω
  f := lower ω
  he := by
    rw [extWeight_lie _ 2, Int.cast_ofNat]
    intro x k hx
    rw [add_comm]
    exact h.deg.mul hx
  hf := by
    rw [extWeight_lie _ (-2) (fun _ _ hx => lower_deg ω hx), Int.cast_neg, Int.cast_ofNat]
  ef := LinearMap.ext h.comm
  nil_e := ⟨_, h.raise_nil _ (Nat.lt_succ_self _)⟩
  nil_f := ⟨_, lower_nil _ _ (Nat.lt_succ_self _)⟩

lemma lower_pull (h' : Positive τ) (g : E ≃L[ℝ] F)
    (hg : pull g τ = ω) (x : Ext F) :
    lower ω (pull g x) = pull g (lower τ x) := by
  have hd := g.toLinearEquiv.finrank_eq
  rw [real_dim, real_dim] at hd
  let p := AlgEquiv.ofAlgHom (pull (g : E →L[ℝ] F)) (pull g.symm)
    (by rw [← pull_comp, ← pull_id]; congr 1; ext; simp)
    (by rw [← pull_comp, ← pull_id]; congr 1; ext; simp)
  refine (h'.triple.f_equivariant h.triple p.toLinearEquiv
    (fun x => (extWeight_pull (g : E →L[ℝ] F) (by omega) x).symm) (fun y => ?_) x).symm
  change pull g (τ * y) = ω * pull g y
  rw [map_mul, hg]

lemma lower_weil (x : Ext E) : lower ω (weil x) = weil (lower ω x) := by
  refine (h.triple.f_equivariant h.triple weil.toLinearEquiv (fun y => ?_)
    (fun y => ?_) x).symm
  · change weil (extWeight y) = extWeight (weil y)
    rw [weil_def, weil_def, extWeight_pull _ rfl]
  · change weil (ω * y) = ω * weil y
    rw [map_mul, h.weil_eq]

end Positive

end OAI.NumberTheory.Transcendence.Analytic.Kahler
