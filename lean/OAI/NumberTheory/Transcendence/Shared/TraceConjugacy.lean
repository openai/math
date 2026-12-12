module

public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Trace conjugacy over local rings in the spanning case

Elementary lemma used over ℂ for cor:C-forms (paper 1);
potentially reusable for other groups. See also Mathlib's
`AlgEquiv.eq_linearEquivConjAlgEquiv` for inner over fields;
here we give a direct proof working with matrices over local rings.
-/

public section

namespace OAI.NumberTheory.Transcendence

open Matrix

variable {R n M : Type*} [CommRing R] [DecidableEq n] [Fintype n] [Monoid M]
  (A B : M →* Matrix n n R)

theorem trace_match_aut (span : Submodule.span R (Set.range A) = ⊤)
    (h : ∀ x, (A x).trace = (B x).trace) :
    ∃ T : Matrix n n R ≃ₐ[R] Matrix n n R, ∀ x, T (A x) = B x := by
  have aux (a : Matrix n n R) : ∃ b, ∀ x, (a * A x).trace = (b * B x).trace := by
    induction (span.ge (show a ∈ ⊤ by trivial)) using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨y,rfl⟩ := ha
      exact ⟨B y,fun _ => by rw [← map_mul,← map_mul,h]⟩
    | zero => exact ⟨0,by simp⟩
    | add _ _ _ _ ih ik =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨c,hc⟩ := ik
      exact ⟨b + c, by simp [add_mul,hb,hc]⟩
    | smul r _ _ ih =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨r • b, by simp [hb]⟩
  choose g hg using aux
  let f : Matrix n n R →ₗ[R] Matrix n n R :=
    { toFun := fun b => .of fun i j => (g (single j i 1) * b).trace
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp }
  have hf (x) : f (B x) = A x := by ext; simp [f,← hg,trace_single_mul]
  have surj : Function.Surjective f := LinearMap.range_eq_top.mp <|
    top_unique (span.ge.trans (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x => ⟨_, hf x⟩)))
  let e := (LinearEquiv.ofBijective f
    ⟨Module.End.injective_of_surjective R _ surj, surj⟩).symm
  have he (x) : e (A x) = B x := (e.symm.eq_symm_apply.mpr (hf x)).symm
  refine ⟨.ofLinearEquiv e (by simpa using he 1) ?_, he⟩
  intro a b
  have s (a) : a ∈ Submodule.span R (Set.range A) := span.ge trivial
  induction s a, s b using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    rw [← map_mul,he,he,he,map_mul]
  | zero_left => simp
  | zero_right => simp
  | add_left => rename_i h k; rw [add_mul,map_add,map_add,h,k,add_mul]
  | add_right => rename_i h k; rw [mul_add,map_add,map_add,h,k,mul_add]
  | smul_left => rename_i h; simp [h]
  | smul_right => rename_i h; simp [h]

theorem inner_matrix_local [IsLocalRing R] (T : Matrix n n R →ₐ[R] Matrix n n R) :
    ∃ U : GL n R, ∀ x, x * U.val = U.val * T x := by
  cases isEmpty_or_nonempty n
  · exact ⟨1,fun _ => Subsingleton.elim ..⟩
  obtain ⟨o⟩ := ‹Nonempty n›
  have h : IsUnit (∑ i, T (single i i 1) o o) := by
    rw [← Matrix.sum_apply,← map_sum,sum_single_eq_diagonal]
    simp
  obtain ⟨t,_,u⟩ := IsLocalRing.exists_of_isUnit_sum h
  let C := Matrix.of fun i k => T (single t i 1) o k
  let D := Matrix.of fun k j => T (single j t 1) k o
  let D' := (u.unit⁻¹.val) • D
  have sandwich (x) : C * T x * D' = x := by
    unfold D'
    rw [Matrix.mul_smul]
    ext i j
    rw [Matrix.smul_apply]
    change _ • (T (single t i 1) * T x * T (single j t 1)) o o = _
    rw [← map_mul,← map_mul,single_mul_mul_single,one_mul,mul_one,
      show single t t (x i j) = x i j • single t t 1 by simp [smul_single],
      map_smul,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm]
    change _ * (_ * u.unit.val) = _
    rw [Units.inv_mul,mul_one]
  have cd : C * D' = 1 := by simpa using sandwich 1
  refine ⟨Units.mkOfMulEqOne _ _ cd, fun x => ?_⟩
  exact ((congrArg (· * C) (sandwich x)).symm.trans (by
    rw [mul_assoc,mul_eq_one_comm.mp cd,mul_one]; rfl))

theorem trace_conjugacy [IsLocalRing R]
    (span : Submodule.span R (Set.range A) = ⊤)
    (h : ∀ x, (A x).trace = (B x).trace) :
    ∃ U : GL n R, ∀ x, A x * U.val = U.val * B x := by
  obtain ⟨T,k⟩ := trace_match_aut A B span h
  obtain ⟨U,e⟩ := inner_matrix_local T.toAlgHom
  exact ⟨U, fun x => by rw [← k]; exact e _⟩

end OAI.NumberTheory.Transcendence
