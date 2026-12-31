module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic
public import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Infinitesimal rotations: Gram spaces

For a sequence of rescaled means on a compact space and a real inner
product space E, construct a real Hilbert space by taking limiting Gram
matrices of continuous E-valued observables of bounded energy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor


structure Zoom (Ω : Type) [TopologicalSpace Ω] where
  m : ℕ → Mean Ω
  w : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ w n

namespace Zoom
open Set Filter Topology
open scoped RealInnerProductSpace
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def tail : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

variable (Z : Zoom Ω)

/-- Unnormalized mean. -/
def mass (n : ℕ) : (Ω → ℝ) →ₗ[ℝ] ℝ := Z.w n • (Z.m n).linear

def energy (f : Ω → E) (n : ℕ) : ℝ := Z.mass n (fun x => ‖f x‖^2)

structure Light (f : Ω → E) : Prop where
  cont : Continuous f
  bound : ∃ c, ∀ n, Z.energy f n ≤ c

lemma mono (n) {f g} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x ∈ (Z.m n).support, f x ≤ g x) : Z.mass n f ≤ Z.mass n g :=
  mul_le_mul_of_nonneg_left ((Z.m n).mono_support cf cg h) (Z.nonneg n)

variable {Z} {f g : Ω → E}

-- Hilbert structure not needed in basic estimates; supplied throughout.
set_option linter.unusedSectionVars false

lemma energy_le (cf : Continuous f) {g : Ω → F} (cg : Continuous g) (n) (c : ℝ)
    (h : ∀ x ∈ (Z.m n).support, ‖f x‖ ≤ c * ‖g x‖) :
    Z.energy f n ≤ c^2 * Z.energy g n :=
  (Z.mono n (cf.norm.pow 2) (continuous_const.mul (cg.norm.pow 2))
    (fun x hx => (pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2).trans_eq (mul_pow ..))).trans_eq
      (map_smul (Z.mass n) (c^2) (fun x => ‖g x‖^2))

lemma Light.dom (hf : Z.Light f) {g : Ω → F} (cg : Continuous g) (c : ℝ)
    (h : ∀ n, ∀ x ∈ (Z.m n).support, ‖g x‖ ≤ c * ‖f x‖) : Z.Light g :=
  let ⟨_,b⟩ := hf.bound
  ⟨cg, _, fun n => (energy_le cg hf.cont n c (h n)).trans
    (mul_le_mul_of_nonneg_left (b n) (sq_nonneg _))⟩

lemma Light.map (hf : Z.Light f) (T : E →L[ℝ] F) : Z.Light (fun x => T (f x)) :=
  hf.dom (T.continuous.comp hf.cont) ‖T‖ fun _ _ _ => T.le_opNorm _

lemma Light.smul (hf : Z.Light f) (a : ℝ) : Z.Light (fun x => a • f x) :=
  hf.dom (continuous_const.smul hf.cont) ‖a‖ fun _ _ _ => (norm_smul _ _).le

variable (Z) in
lemma light_zero : Z.Light (0 : Ω → E) :=
  ⟨continuous_const, 0, fun n => by simp [energy, show (fun _ : Ω => (0:ℝ)) = 0 from rfl]⟩

lemma Light.add (hf : Z.Light f) (hg : Z.Light g) : Z.Light (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,2*(a+b), fun n => ?_⟩
  let F x := ‖f x‖^2
  let G x := ‖g x‖^2
  calc
    _ ≤ Z.mass n ((2:ℝ) • (F + G)) := by
      apply Z.mono n ((hf.cont.add hg.cont).norm.pow 2)
        (continuous_const.mul ((hf.cont.norm.pow 2).add (hg.cont.norm.pow 2)))
      intro x _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (show (‖f x‖ + ‖g x‖)^2 ≤ 2*(‖f x‖^2+‖g x‖^2) by
          linarith [sq_nonneg (‖f x‖-‖g x‖)])
    _ ≤ _ := by
      rw [map_smul,map_add,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (ha n) (hb n)) (by norm_num)

variable (Z)

lemma energy_nonneg (cf : Continuous f) (n) : 0 ≤ Z.energy f n :=
  mul_nonneg (Z.nonneg n) ((Z.m n).nonneg (cf.norm.pow 2) (fun _ => sq_nonneg _))

private def pair (f g : Ω → E) (n : ℕ) := Z.mass n (fun x => ⟪f x,g x⟫)

private def dot (f g : Ω → E) := limUnder (tail : Filter ℕ) (Z.pair f g)

private lemma self (f : Ω → E) : Z.pair f f = Z.energy f := by
  funext n; simp only [pair,energy,real_inner_self_eq_norm_sq]

variable {Z}

private lemma convergent (hf : Z.Light f) : ∃ a, Tendsto (Z.energy f) tail (𝓝 a) :=
  let ⟨b,h⟩ := hf.bound
  have m : Icc 0 b ∈ tail.map (Z.energy f) :=
    show ∀ᶠ n in (tail : Filter ℕ), Z.energy f n ∈ Icc 0 b from
      Eventually.of_forall fun n => ⟨Z.energy_nonneg hf.cont n, h n⟩
  let ⟨a,_,l⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc _ m
  ⟨a,l⟩

private lemma tendsto_dot (hf : Z.Light f) (hg : Z.Light g) :
    Tendsto (Z.pair f g) tail (𝓝 (Z.dot f g)) := by
  obtain ⟨a,ha⟩ := convergent hf
  obtain ⟨b,hb⟩ := convergent hg
  obtain ⟨s,hs⟩ := convergent (hf.add hg)
  refine tendsto_nhds_limUnder ⟨_, (((hs.sub ha).sub hb).const_mul (1/2)).congr
    (fun n => ?_)⟩
  change (1/2:ℝ) • (Z.energy (fun x => f x + g x) n - Z.energy f n - Z.energy g n) = _
  unfold energy pair
  rw [← map_sub,← map_sub,← map_smul]
  refine congrArg (Z.mass n) (funext fun x => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,norm_add_sq_real]
  ring

variable (Z E) in
private def lightSub : Submodule ℝ (Ω → E) where
  carrier := {f | Z.Light f}
  add_mem' := Light.add
  zero_mem' := Z.light_zero
  smul_mem' a _ h := Light.smul h a

variable (Z E) in
private def Raw := ↥(Z.lightSub E)
deriving AddCommGroup, Module ℝ

private def inc (Z : Zoom Ω) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Z.Raw E →ₗ[ℝ] (Ω → E) := (Z.lightSub E).subtype

private lemma light (x : Z.Raw E) : Z.Light (Z.inc E x) := x.2

private lemma inc_inj : Function.Injective (Z.inc E) := Subtype.val_injective

variable (Z E)

@[instance_reducible] private def core : PreInnerProductSpace.Core ℝ (Z.Raw E) where
  inner x y := Z.dot (Z.inc E x) (Z.inc E y)
  conj_inner_symm x y := by
    change Z.dot (Z.inc E y) (Z.inc E x) = Z.dot (Z.inc E x) (Z.inc E y)
    unfold dot pair; simp only [real_inner_comm]
  re_inner_nonneg x := by
    have h := tendsto_dot (light x) (light x)
    rw [self] at h
    exact ge_of_tendsto' h (Z.energy_nonneg (light x).cont)
  add_left x y z := by
    refine tendsto_nhds_unique (tendsto_dot (light (x+y)) (light z))
      (((tendsto_dot (light x) (light z)).add (tendsto_dot (light y) (light z))).congr
        (fun n => ?_))
    unfold pair
    rw [← map_add,map_add (Z.inc E)]
    exact congrArg (Z.mass n) (funext (fun w => (inner_add_left ..).symm))
  smul_left x y a := by
    refine tendsto_nhds_unique (tendsto_dot (light (a • x)) (light y))
      (((tendsto_dot (light x) (light y)).const_mul a).congr (fun n => ?_))
    change a • Z.pair _ _ n = _
    unfold pair
    rw [← map_smul,map_smul (Z.inc E)]
    exact congrArg (Z.mass n) (funext (fun w => (real_inner_smul_left ..).symm))

private instance : SeminormedAddCommGroup (Z.Raw E) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := Z.core E)

private instance : InnerProductSpace ℝ (Z.Raw E) :=
  InnerProductSpace.ofCore (Z.core E)

open UniformSpace

/-- Completed Gram space. -/
@[no_expose] def Gram : Type := Completion (Z.Raw E)

@[no_expose] instance : NormedAddCommGroup (Z.Gram E) :=
  inferInstanceAs (NormedAddCommGroup (Completion (Z.Raw E)))

@[no_expose] instance : InnerProductSpace ℝ (Z.Gram E) :=
  inferInstanceAs (InnerProductSpace ℝ (Completion (Z.Raw E)))

instance : CompleteSpace (Z.Gram E) := inferInstanceAs (CompleteSpace (Completion (Z.Raw E)))

private def rawVec : Z.Raw E →ₗ[ℝ] Z.Gram E :=
  Completion.toComplL.toLinearMap

variable {E}

/-- Gram vector. Extended linearly beyond the light inputs for convenience. -/
@[no_expose] def vec : (Ω → E) →ₗ[ℝ] Z.Gram E :=
  (Z.rawVec E).comp (Z.inc E).leftInverse

variable {Z}

private lemma vec_raw (x : Z.Raw E) : Z.vec (Z.inc E x) = Z.rawVec E x :=
  congrArg (Z.rawVec E) (LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr inc_inj) x)

lemma tendsto_inner (hf : Z.Light f) (hg : Z.Light g) :
    Tendsto (fun n => Z.mass n (fun x => ⟪f x,g x⟫)) tail (𝓝 ⟪Z.vec f,Z.vec g⟫) := by
  let x : Z.Raw E := ⟨f,hf⟩
  let y : Z.Raw E := ⟨g,hg⟩
  have eq : ⟪Z.vec f,Z.vec g⟫ = Z.dot f g := by
    change ⟪Z.vec (Z.inc E x),Z.vec (Z.inc E y)⟫ = _
    rw [vec_raw,vec_raw]
    exact Completion.inner_coe x y
  rw [eq]
  exact tendsto_dot hf hg

lemma Light.tendsto (hf : Z.Light f) :
    Tendsto (Z.energy f) tail (𝓝 (‖Z.vec f‖^2)) := by
  simpa only [energy,real_inner_self_eq_norm_sq] using! tendsto_inner hf hf

lemma induction_gram {p : Z.Gram E → Prop} (closed : IsClosed {x | p x})
    (base : ∀ f, Z.Light f → p (Z.vec f)) (x) : p x :=
  Completion.induction_on x closed fun f => (congrArg p (vec_raw f)).mp (base _ (light f))

lemma norm_vec_le (hf : Z.Light f) {g : Ω → F} (hg : Z.Light g)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ n, ∀ x ∈ (Z.m n).support, ‖f x‖ ≤ c * ‖g x‖) :
    ‖Z.vec f‖ ≤ c * ‖Z.vec g‖ :=
  le_of_sq_le_sq ((le_of_tendsto_of_tendsto' hf.tendsto (hg.tendsto.const_mul _)
    (fun n => energy_le hf.cont hg.cont n c (h n))).trans_eq (mul_pow ..).symm)
      (by positivity)

private lemma norm_raw (x : Z.Raw E) : ‖Z.vec (Z.inc E x)‖ = ‖x‖ := by
  rw [vec_raw]
  exact Completion.norm_coe x

variable (Z)

private def rawMap (T : E →L[ℝ] F) : Z.Raw E →L[ℝ] Z.Raw F :=
  let l : Z.Raw E →ₗ[ℝ] Z.Raw F :=
    { toFun := fun x => ⟨_,(light x).map T⟩
      map_add' := fun x y => inc_inj (funext (fun _ => map_add T _ _))
      map_smul' := fun a x => inc_inj (funext (fun _ => map_smul T a _)) }
  l.mkContinuous ‖T‖ fun x => by
    rw [← norm_raw, ← norm_raw x]
    exact norm_vec_le (light (l x)) (light x) (norm_nonneg T)
      (fun _ _ _ => T.le_opNorm _)

/-- Transporting a linear operation to Gram space. -/
@[no_expose] def map (T : E →L[ℝ] F) : Z.Gram E →L[ℝ] Z.Gram F :=
  (Z.rawMap T).completion

variable {Z}

lemma map_vec (T : E →L[ℝ] F) (hf : Z.Light f) :
    Z.map T (Z.vec f) = Z.vec (fun x => T (f x)) := by
  let x : Z.Raw E := ⟨f,hf⟩
  change Z.map T (Z.vec (Z.inc E x)) = Z.vec (Z.inc F (Z.rawMap T x))
  rw [vec_raw,vec_raw]
  exact (Z.rawMap T).completion_apply_coe x

end Zoom

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor
