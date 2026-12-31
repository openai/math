module

public import OAI.NumberTheory.Langlands.Near.Samples
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Finite sample linear algebra

A family of columns, indexed by a finite deck group H, evaluates to a
square matrix in each fiber. The Gram matrix has scalar coefficients, so
we can construct duals up to its determinant using the adjugate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open scoped Matrix

variable {X H K : Type} [NormedField K]

def fiber (F : H → Column X H K) (x : X) : Matrix H H K :=
  .of (fun h i => F i (x,h))

@[simp] lemma fiber_apply (F : H → Column X H K) (x : X) (h i : H) :
    fiber F x h i = F i (x,h) := rfl

variable [Fintype H]

def gram (F : H → Column X H K) : Matrix H H (Row X K) :=
  .of fun i j => sumAt id (F i * F j)

variable [DecidableEq H]

lemma gram_eval (F : H → Column X H K) (x : X) :
    (Row.eval x).mapMatrix (gram F) = (fiber F x)ᵀ * fiber F x := by
  ext
  simp [gram, sumAt_apply, Matrix.mul_apply]

def volume (F : H → Column X H K) : Row X K := (gram F).det

lemma volume_eval (F : H → Column X H K) (x : X) :
    volume F x = (fiber F x).det ^ 2 := by
  change Row.eval x (gram F).det = _
  rw [AlgHom.map_det, gram_eval, Matrix.det_mul, Matrix.det_transpose, pow_two]

/-- Dual up to a scalar. -/
def Dual (F G : H → Column X H K) (d : Row X K) : Prop :=
  ∀ x, fiber F x * (fiber G x)ᵀ = d x • (1 : Matrix H H K)

def coframe (F : H → Column X H K) (i : H) : Column X H K :=
  ∑ j, base ((gram F).adjugate i j) * F j

lemma dual_coframe (F : H → Column X H K) :
    Dual F (coframe F) (volume F) := by
  intro x
  have formula : (fiber (coframe F) x)ᵀ =
      (Row.eval x).mapMatrix (gram F).adjugate * (fiber F x)ᵀ := by
    ext
    simp [coframe, Matrix.mul_apply]
  rw [formula, AlgHom.map_adjugate, gram_eval, volume_eval]
  rw [Matrix.adjugate_mul_distrib, mul_assoc _ _ (fiber F x)ᵀ, Matrix.adjugate_mul,
    ← mul_assoc, Matrix.mul_adjugate]
  simp [pow_two, smul_smul]

namespace Dual

variable {F G : H → Column X H K} {d : Row X K}

lemma entry (h : Dual F G d) (x : X) (u v : H) :
    ∑ i, F i (x,u) * G i (x,v) = if u = v then d x else 0 := by
  have e := congrArg (fun M => M u v) (h x)
  simpa [Matrix.mul_apply, Matrix.one_apply] using e

lemma expand (h : Dual F G d) (f : Column X H K) :
    ∑ i, F i * base (sumAt id (G i * f)) = base d * f := by
  ext ⟨x,u⟩
  simp only [Row.sum_apply, Row.mul_apply, base_apply, sumAt_apply, id_eq, Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, h.entry]

lemma scale (h : Dual F G d) (a : Row X K) :
    Dual F (fun i => base a * G i) (a*d) := by
  intro x
  rw [show fiber (fun i => base a * G i) x = a x • fiber G x from rfl]
  simp [h x,smul_smul]

lemma trace (h : Dual F G 1) (i : H) :
    sumAt id (G i * F i) = 1 := by
  ext x
  have e : (fiber G x)ᵀ * fiber F x = 1 :=
    mul_eq_one_comm.mp (by simpa using h x)
  simpa [Matrix.mul_apply, sumAt_apply] using congrArg (fun M => M i i) e

lemma change {Y : Type} (h : Dual F G 1) (q : Y → X) :
    Dual (fun i => changeBase q (F i)) (fun i => changeBase q (G i)) 1 :=
  fun y => h (q y)

end Dual

lemma adjugate_mem {B : Type} [CommRing B] (T : Subring B) (M : Matrix H H B)
    (hm : ∀ i j, M i j ∈ T) :
    M.det ∈ T ∧ ∀ i j, M.adjugate i j ∈ T := by
  let N : Matrix H H T := .of fun i j => ⟨_,hm i j⟩
  change (T.subtype.mapMatrix N).det ∈ T ∧
    ∀ i j, (T.subtype.mapMatrix N).adjugate i j ∈ T
  rw [← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨N.det.property, fun i j => (N.adjugate i j).property⟩

namespace Samples

variable {R : Scalars X K} [Group H] [TopologicalSpace H]
    (S : Samples R H) {F : H → Column X H K}

omit [DecidableEq H] in
lemma gram_mem (hf : ∀ i, F i ∈ S.A) (i j : H) : gram F i j ∈ R :=
  S.trace (S.A.mul_mem (hf i) (hf j))

lemma volume_mem (hf : ∀ i, F i ∈ S.A) : volume F ∈ R :=
  (adjugate_mem R.toSubring _ (S.gram_mem hf)).1

lemma coframe_mem (hf : ∀ i, F i ∈ S.A) (i : H) : coframe F i ∈ S.A :=
  S.A.sum_mem fun j _ =>
    S.A.mul_mem (S.lift ((adjugate_mem R.toSubring _ (S.gram_mem hf)).2 i j)) (hf j)

lemma volume_one [IsTopologicalGroup H] (x : X) :
    ∃ F, (∀ i, F i ∈ S.A) ∧ volume F x = 1 := by
  choose F h o z using S.indicator x
  have : fiber F x = 1 := by
    ext k i
    rw [fiber_apply, Matrix.one_apply]
    split
    · subst k; exact o _
    · exact z _ _ ‹_›
  exact ⟨F,h,by rw [volume_eval, this, Matrix.det_one, one_pow]⟩

lemma closed_of_dual [IsUltrametricDist K] (hr : IsClosed (R : Set (Row X K)))
    {G} (hf : ∀ i, F i ∈ S.A) (hg : ∀ i, G i ∈ S.A) (h : Dual F G 1) :
    IsClosed (S.A : Set (Column X H K)) := by
  apply isClosed_of_closure_subset
  intro f hcl
  have e := h.expand f
  rw [map_one, one_mul] at e
  rw [← e]
  apply S.A.sum_mem
  intro i _
  apply S.A.mul_mem (hf i)
  apply S.lift
  exact (hr.preimage ((continuous_sumAt id).comp (continuous_const.mul continuous_id)))
    |>.closure_subset <| closure_mono (fun g h => S.trace (S.A.mul_mem (hg i) h)) hcl

omit [DecidableEq H]

/-- If scalar functions vanishing at x are divisible by T, then samples
vanishing on the entire fiber are divisible by T as well. -/
lemma divide [IsTopologicalGroup H] (x : X) {T : Row X K}
    (divis : ∀ a ∈ R, a x = 0 → ∃ b ∈ R, T*b = a)
    {f} (hf : f ∈ S.A) (h : ∀ k, f (x,k) = 0) :
    ∃ g ∈ S.A, base T * g = f := by
  classical
  obtain ⟨F,hF,v⟩ := S.volume_one x
  have term (i) := divis _ (S.trace (S.A.mul_mem (S.coframe_mem hF i) hf))
    (by simp [sumAt_apply,h])
  choose b bh be using term
  obtain ⟨a,ah,ae⟩ := divis _ (R.sub_mem R.one_mem (S.volume_mem hF)) (by simp [v])
  refine ⟨base a * f + ∑ i, F i * base (b i),
    S.A.add_mem (S.A.mul_mem (S.lift ah) hf)
      (S.A.sum_mem fun i _ => S.A.mul_mem (hF i) (S.lift (bh i))), ?_⟩
  rw [mul_add, ← mul_assoc, ← map_mul, ae, map_sub, map_one, sub_mul, one_mul,
    Finset.mul_sum, ← (dual_coframe F).expand f]
  simp only [mul_left_comm (base T), ← map_mul, be, sub_add_cancel]

lemma geometric {a b C : ℝ} (hb : 0 ≤ b) (h : ∀ n : ℕ, a^n ≤ b^n * C) : a ≤ b := by
  rcases hb.eq_or_lt with rfl|pos
  · simpa using h 1
  by_contra! lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div pos).mpr lt)
  rw [div_pow,lt_div_iff₀' (by positivity)] at hn
  exact hn.not_ge (h n)

/-- Scalar multiplication has multiplicative norm. Test at a point via an
indicator sample there, transferring high powers to scalars using trace. -/
lemma norm_base_mul [Nonempty X] [IsTopologicalGroup H] [IsUltrametricDist K]
    (m : ∀ a ∈ R, ∀ b ∈ R, ‖a*b‖ = ‖a‖ * ‖b‖)
    {a} (ha : a ∈ R) {f} (hf : f ∈ S.A) :
    ‖base a * f‖ = ‖a‖ * ‖f‖ := by
  apply le_antisymm
  · exact (norm_mul_le ..).trans (by rw [norm_base])
  by_cases e : a = 0
  · simp [e]
  rw [← le_div_iff₀' (norm_pos_iff.mpr e)]
  apply Row.bound'
  rintro ⟨x,k⟩
  rw [le_div_iff₀' (norm_pos_iff.mpr e)]
  obtain ⟨b,hb,w,z⟩ := S.indicator x k
  apply geometric (C := ‖b‖) (norm_nonneg _)
  intro n
  have pn : ‖a ^ n‖ = ‖a‖ ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, m _ (R.pow_mem ha _) _ ha, ih, pow_succ]
  have t := S.trace (S.A.mul_mem (S.A.pow_mem hf n) hb)
  have at_x : sumAt id (f ^ n * b) x = f (x,k) ^ n := by
    rw [sumAt_apply, Finset.sum_eq_single k]
    · simp [w]
    · exact fun i _ ne => by simp [z i ne]
    · simp
  rw [mul_pow, ← norm_pow (f _), ← at_x, ← pn]
  refine (mul_le_mul_of_nonneg_left (Row.le _ x) (norm_nonneg _)).trans ?_
  rw [← m _ (R.pow_mem ha _) _ t, ← sumAt_mul, ← mul_assoc, map_pow, ← mul_pow]
  exact (norm_sumAt ..).trans <| (norm_mul_le ..).trans <|
    mul_le_mul_of_nonneg_right (norm_pow_le ..) (norm_nonneg _)

end Samples

lemma volume_dependency [Nonempty H] (F : H → Column X H K) (x : X) (hz : volume F x = 0) :
    ∃ c : H → K, (∀ i, ‖c i‖ ≤ 1) ∧ (∃ i, c i = 1) ∧
      ∀ k, (∑ i, c i • F i) (x,k) = 0 := by
  rw [volume_eval, sq_eq_zero_iff] at hz
  obtain ⟨d,ne,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖d i‖) Finset.univ_nonempty
  have nz : d i ≠ 0 := by
    intro h
    exact ne (funext fun j => by simpa [h] using hi j (Finset.mem_univ j))
  let c := (d i)⁻¹ • d
  refine ⟨c, fun j => ?_, ⟨i, by simp [c,nz]⟩, fun k => ?_⟩
  · change ‖(d i)⁻¹ * d j‖ ≤ 1
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr nz),mul_one]
    exact hi _ (Finset.mem_univ _)
  · have : fiber F x *ᵥ c = 0 := by simp [c,Matrix.mulVec_smul,e]
    simpa [Matrix.mulVec,dotProduct,mul_comm] using congrFun this k

lemma volume_replace (F : H → Column X H K) (i : H) {T : Row X K}
    {g : Column X H K} {c : H → K} (hc : c i = 1)
    (e : base T * g = ∑ j, c j • F j) :
    T ^ 2 * volume (Function.update F i g) = volume F := by
  ext x
  have upd : fiber (Function.update F i g) x =
      (fiber F x).updateCol i (fun k => g (x,k)) := by
    ext k j
    by_cases eq : j = i <;> simp [eq]
  rw [Row.mul_apply, Row.pow_apply, volume_eval, volume_eval, upd, ← mul_pow,
    ← Matrix.det_updateCol_smul]
  have : T x • (fun k => g (x,k)) = (fun k => ∑ j, c j • fiber F x k j) := by
    ext k
    simpa using DFunLike.congr_fun e (x,k)
  rw [this, Matrix.det_updateCol_sum, hc, one_smul]

/-- Desingularize a basis at x, assuming we can divide samples vanishing
there by the parameter T without increasing norm. -/
lemma Samples.desingularize [Group H] [TopologicalSpace H] [IsUltrametricDist K]
    {R : Scalars X K} (S : Samples R H) (x : X) (T : Row X K)
    (division : ∀ f ∈ S.A, (∀ k, f (x,k) = 0) →
      ∃ g ∈ S.A, base T * g = f ∧ ‖g‖ ≤ ‖f‖)
    {F : H → Column X H K} (hf : ∀ i, F i ∈ S.A)
    {C : ℝ} (hb : ∀ i, ‖F i‖ ≤ C) (hz : volume F x = 0) :
    ∃ F', (∀ i, F' i ∈ S.A) ∧ (∀ i, ‖F' i‖ ≤ C) ∧ T^2 * volume F' = volume F := by
  obtain ⟨c,bc,⟨i,hc⟩,e⟩ := volume_dependency F x hz
  obtain ⟨g,hg,eg,bg⟩ := division _ (S.A.sum_mem fun _ _ => S.A.smul_mem (hf _) _) e
  have b : ‖g‖ ≤ C := by
    apply bg.trans
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty
    intro j _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bc j)).trans (hb j)
  refine ⟨_, fun j => ?_, fun j => ?_, volume_replace F i hc eg⟩
  · by_cases h : j = i <;> simp [h,hg,hf]
  · by_cases h : j = i <;> simp [h,b,hb]
