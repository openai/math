module

public import OAI.NumberTheory.Langlands.UFrame.Hyper
public import OAI.Analysis.Langlands.Scale
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Additive representative modulo negligible errors

For a scale `s` in the hyperreals, there is an additive choice of
representative modulo negligible error which fixes standard reals
and is multiplicative on moderate elements.

Take a maximal subfield F containing the standards within the moderates.
Any moderate x has a representative in F. Indeed if F(x) is not within
the moderates, some nonzero polynomial over F is negligible at x.
Choose one of smallest degree; IVT gives a nearby true root, algebraic
so can be adjoined to F within moderates.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Analysis.Langlands

variable {I : Type*} {U : UFrame I} {s : U.H ℝ}

open Polynomial IntermediateField

private lemma continuous_poly {F : Type*} [Field F] [Algebra F (U.H ℝ)] (p : F[X]) :
    ∃ f : I → ℝ → ℝ, (∀ i, Continuous (f i)) ∧
      ∀ x : U.H ℝ, U.map f x = aeval x p := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨fun i _ => (algebraMap F (U.H ℝ) a).rep i, fun _ => continuous_const, fun x => ?_⟩
    rw [aeval_C]
    ultra with i; rfl
  | add p q pih qih =>
    obtain ⟨f, cf, hf⟩ := pih
    obtain ⟨g, cg, hg⟩ := qih
    refine ⟨fun i x => f i x + g i x, fun i => (cf i).add (cg i), fun x => ?_⟩
    rw [map_add, ← hf, ← hg]
    ultra with i; rfl
  | monomial n a h =>
    obtain ⟨f, cf, hf⟩ := h
    refine ⟨fun i x => f i x * x, fun i => (cf i).mul continuous_id, fun x => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, ← hf, aeval_X]
    ultra with i; rfl

private lemma poly_ivt {F : Type*} [Field F] [Algebra F (U.H ℝ)]
    (p : F[X]) (x y : U.H ℝ) (h : aeval x p * aeval y p ≤ 0) :
    ∃ z : U.H ℝ, |z - x| ≤ |y - x| ∧ aeval z p = 0 := by
  obtain ⟨f, c, hf⟩ := continuous_poly (U:=U) p
  simp only [← hf] at h ⊢
  ultra [h] with i g
  replace g := mul_nonpos_iff.mp g
  obtain ⟨z, hz, e⟩ := intermediate_value_uIcc (a := x.rep i) (b := y.rep i)
    (c i).continuousOn (show 0 ∈ _ by rw [Set.mem_uIcc]; tauto)
  refine ⟨z, ?_, e⟩
  rcases Set.mem_uIcc.mp hz with hz|hz
  · exact abs_le.mpr ⟨by linarith [abs_nonneg (y.rep i - x.rep i)], by
      linarith [le_abs_self (y.rep i - x.rep i)]⟩
  · exact abs_le.mpr ⟨by linarith [neg_le_abs (y.rep i - x.rep i)], by
      linarith [abs_nonneg (y.rep i - x.rep i)]⟩

private def Mod (s : U.H ℝ) (F : IntermediateField ℝ (U.H ℝ)) :=
  ∀ x ∈ F, Moderate s x

section

variable {F : IntermediateField ℝ (U.H ℝ)} {x y : U.H ℝ}

private lemma mod_poly (h : Mod s F) (x' : Moderate s x) (p : F[X]) :
    Moderate s (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact h a a.property
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact ih.mul x'

private lemma poly_step (h : Mod s F) (x' : Moderate s x) (y' : Moderate s y) (p : F[X]) :
    ∃ r : U.H ℝ, Moderate s r ∧
      aeval (x+y) p = aeval x p + aeval x (derivative p)*y + r*y^2 := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, moderate_zero, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, mr, er⟩ := hp
    obtain ⟨t, mt, et⟩ := hq
    refine ⟨r+t, mr.add mt, ?_⟩
    rw [map_add, er, et, map_add, map_add, map_add]
    ring
  | monomial n a ih =>
    obtain ⟨r, mr, er⟩ := ih
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = p at er ⊢
    refine ⟨_, (mod_poly h x' (derivative p)).add (mr.mul (x'.add y')), ?_⟩
    rw [map_mul, er]
    simp only [map_mul, aeval_X, derivative_mul, derivative_X, mul_one, map_add]
    ring

private lemma approx_root (h : Mod s F) (x' : Moderate s x) (p : F[X])
    (zero : Negligible s (aeval x p))
    (simple : ¬ Negligible s (aeval x (derivative p))) :
    ∃ z : U.H ℝ, Negligible s (z - x) ∧ aeval z p = 0 := by
  let c := -(1+1) / aeval x (derivative p)
  have c' : Moderate s c := (moderate_one.add moderate_one).neg.div simple
  have step := c'.mul_negligible zero
  obtain ⟨r, mr, e⟩ := poly_step h x' step.moderate p
  have g : aeval x p * aeval (x + c * aeval x p) p ≤ 0 := by
    have err := ((mr.mul (c'.pow 2)).mul_negligible zero).infinitesimal
    have cancel : aeval x (derivative p) * c = -(1+1) :=
      mul_div_cancel₀ _ (fun hh => simple (hh ▸ negligible_zero))
    rw [e, ← mul_assoc, cancel]
    linear_combination mul_nonneg (sq_nonneg (aeval x p))
      (sub_nonneg.mpr (LtO.lt err zero_le_one).le)
  obtain ⟨z, d, ez⟩ := poly_ivt _ _ _ g
  rw [add_sub_cancel_left] at d
  exact ⟨_, step.mono (leO_of_abs_le d), ez⟩


private lemma trivial_negligible (h : Mod s F) (m : x ∈ F) (n : Negligible s x) : x = 0 := by
  by_contra x'
  exact (negligible_iff x').mp n (h _ (F.inv_mem m))

private lemma adjoin_test (h : Maximal (Mod s) F)
    (H : ∀ y ∈ F⟮x⟯, Moderate s y) :
    x ∈ F :=
  h.2 (show Mod s ((F⟮x⟯).restrictScalars ℝ) from H)
    (fun y my => (F⟮x⟯).algebraMap_mem (⟨y, my⟩ : F))
    (mem_adjoin_simple_self F x)

private lemma approximate (h : Maximal (Mod s) F) (x' : Moderate s x) :
    ∃ z ∈ F, Negligible s (z - x) := by
  by_contra! fail
  have nroot (p : F[X]) : Negligible s (aeval x p) → p = 0 := by
    induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
    | h n ih =>
      intro negligible
      by_cases base : p.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero base] at negligible ⊢
        rw [aeval_C] at negligible
        rw [show p.coeff 0 = 0 from Subtype.ext
          (trivial_negligible h.1 (p.coeff 0).property negligible), map_zero]
      by_contra nonzero
      obtain ⟨z, gap, root⟩ := approx_root h.1 x' p negligible (fun t =>
        (derivative_ne_zero.mpr base)
          (ih _ (hn ▸ natDegree_derivative_lt base) (derivative p) rfl t))
      refine fail z (adjoin_test h ?_) gap
      intro y hy
      have z' : Moderate s z := (sub_add_cancel z x) ▸ gap.moderate.add x'
      change y ∈ F⟮z⟯.toSubalgebra at hy
      rw [adjoin_simple_toSubalgebra_of_isAlgebraic ⟨p,nonzero,root⟩,
        Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      exact mod_poly h.1 z' q
  refine fail x (adjoin_test h ?_) (by simp)
  intro y hy
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff F _).mp hy
  by_cases q0 : q = 0
  · simp [q0]
  exact (mod_poly h.1 x' p).div (mt (nroot q) q0)

end

private lemma max_exists (s : U.H ℝ) : ∃ F, Maximal (Mod s) F := by
  refine (zorn_le_nonempty₀ {F | Mod s F} ?_ ⊥ ?_).imp fun _ h => h.2
  · intro c sub chain y my
    have : Nonempty c := ⟨⟨y, my⟩⟩
    refine ⟨⨆ F : c, F.1, ?_, fun z mz => le_iSup (fun F:c => F.1) ⟨z,mz⟩⟩
    intro x hx
    rw [← SetLike.mem_coe, coe_iSup_of_directed chain.directedOn.directed_val, Set.mem_iUnion] at hx
    obtain ⟨F, hx⟩ := hx
    exact sub F.property x hx
  · intro x hx
    obtain ⟨a,rfl⟩ := mem_bot.mp hx
    obtain ⟨n,hn⟩ := exists_nat_gt |a|
    change Moderate s (U.std a)
    refine Limited.moderate (limited_iff.mpr ⟨n,?_⟩)
    ultra with i; exact hn.le

private structure Spec (s : U.H ℝ) (P : U.H ℝ →+ U.H ℝ) : Prop where
  gap (x) : Negligible s (x - P x)
  kernel {x} : Negligible s x → P x = 0
  mul {x} (y) : Moderate s x → P (P x * y) = P x * P y
  std (x) : P (U.std x) = U.std x

private lemma exists_snap (s : U.H ℝ) : ∃ P, Spec s P := by
  obtain ⟨F,h⟩ := max_exists s
  let N : Submodule F (U.H ℝ) :=
    { carrier := {x | Negligible s x}
      add_mem' := fun a b => Negligible.add a b
      zero_mem' := negligible_zero
      smul_mem' := fun a _ x => (h.1 _ a.property).mul_negligible x }
  obtain ⟨g, eqN, eq1⟩ := LinearMap.exists_extend_of_notMem
    (LinearMap.id : N →ₗ[F] N) (show 1 ∉ N from not_negligible_one) 0
  let p := (LinearMap.id - N.subtype.comp g)
  have ker {x} (hx : Negligible s x) : p x = 0 := by
    change x - (g x : U.H ℝ) = 0
    exact sub_eq_zero.mpr
      (congrArg Subtype.val (LinearMap.congr_fun eqN ⟨x,hx⟩)).symm
  have fix {x} (hx : x ∈ F) : p x = x := by
    have : p 1 = 1 := by simp [p, eq1]
    simpa [Algebra.smul_def, this] using p.map_smul (⟨x,hx⟩ : F) 1
  refine ⟨p.toAddMonoidHom, ?_, ker, ?_, fun x => fix (F.algebraMap_mem x)⟩
  · intro x
    change x - (x - (g x : U.H ℝ)) ∈ N
    rw [sub_sub_cancel]
    exact (g x).2
  · intro x y mx
    obtain ⟨z,hz,nz⟩ := approximate h mx
    have : p x = z := by symm; simpa only [map_sub, fix hz, sub_eq_zero] using ker nz
    change p (p x * y) = p x * p y
    rw [this]
    exact p.map_smul (⟨z,hz⟩ : F) y

/-- Additive projection modulo negligible errors at scale s.
Commutes with multiplication by any fixed moderate element. -/
public def trim (s : U.H ℝ) : U.H ℝ →+ U.H ℝ := (exists_snap s).choose

private lemma trim_spec : Spec s (trim s) := (exists_snap s).choose_spec

public section

variable {x y : U.H ℝ}

lemma trim_gap (s x : U.H ℝ) : Negligible s (x - trim s x) := trim_spec.gap x

@[simp]
lemma trim_std (s : U.H ℝ) (x : ℝ) : trim s (U.std x) = U.std x := trim_spec.std x

@[simp]
lemma trim_one : trim s 1 = 1 := trim_std s 1

lemma trim_eq_zero : trim s x = 0 ↔ Negligible s x :=
  ⟨fun h => by simpa only [h, sub_zero] using trim_gap s x, trim_spec.kernel⟩

lemma trim_eq : trim s x = trim s y ↔ Negligible s (x - y) := by
  rw [← trim_eq_zero, map_sub, sub_eq_zero]

@[simp]
lemma trim_trim (s x : U.H ℝ) : trim s (trim s x) = trim s x :=
  (trim_eq.mpr (trim_gap s x)).symm

lemma trim_nonneg (h : 0 ≤ x) : 0 ≤ trim s x := by
  by_contra! h'
  have := (trim_gap s x).mono (leO_of_le h (by linarith only [h']))
  exact h'.ne (trim_eq_zero.mpr this)

lemma trim_mono (s : U.H ℝ) : Monotone (trim s) :=
  fun _ _ h => sub_nonneg.mp (map_sub (trim s) _ _ ▸ trim_nonneg (sub_nonneg.mpr h))

lemma trim_mul_trim_left (hx : Moderate s x) :
    trim s (trim s x * y) = trim s x * trim s y := trim_spec.mul _ hx

lemma trim_mul (hx : Moderate s x) (hy : Moderate s y) :
    trim s (x * y) = trim s x * trim s y := by
  rw [← trim_mul_trim_left hx, trim_eq, ← sub_mul]
  exact (trim_gap s x).mul_moderate hy

lemma trim_pow (hx : Moderate s x) (n : ℕ) :
    trim s (x ^ n) = trim s x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, trim_mul (hx.pow n) hx, ih]

lemma trim_le : trim s x ≤ trim s y ↔ Negligible s (max (x - y) 0) := by
  rw [← trim_eq_zero, (trim_mono s).map_max, map_sub, map_zero, max_eq_right_iff, sub_nonpos]

lemma trim_abs (s x : U.H ℝ) : trim s |x| = |trim s x| := by
  rw [abs_eq_max_neg, abs_eq_max_neg, (trim_mono s).map_max, map_neg]

@[simp]
lemma moderate_trim : Moderate s (trim s x) ↔ Moderate s x :=
  ⟨fun h => sub_add_cancel x (trim s x) ▸ (trim_gap s x).moderate.add h,
    fun h => sub_sub_cancel x (trim s x) ▸ h.sub (trim_gap s x).moderate⟩

end

end OAI.NumberTheory.Langlands.UFrame
