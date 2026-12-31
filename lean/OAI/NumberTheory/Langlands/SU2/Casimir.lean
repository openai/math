module

public import OAI.NumberTheory.Langlands.SU2.Lie
public import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.SU2.Classification
import OAI.Analysis.Langlands.Frobenius
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.MatLie.Banach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Tracing the Casimir
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace SU2
open LieAlg
open scoped Quaternion
attribute [local instance 100] LieRing.ofAssociativeRing

private def Bend (f : ℝ → ℂ) (a : ℂ) : Prop :=
  ∃ d, (∀ t, HasDerivAt f (d t) t) ∧ HasDerivAt d a 0

private theorem Bend.unique {f : ℝ → ℂ} {a b : ℂ} : Bend f a → Bend f b → a = b := by
  rintro ⟨d,h,ha⟩ ⟨d',h',hb⟩
  cases funext (fun t => (h t).unique (h' t))
  exact ha.unique hb

private theorem Bend.sub {f g : ℝ → ℂ} {a b : ℂ} : Bend f a → Bend g b →
    Bend (fun t => f t - g t) (a - b) := by
  rintro ⟨d,h,ha⟩ ⟨d',h',hb⟩
  exact ⟨_,fun t => (h t).sub (h' t), ha.sub hb⟩

private theorem Bend.cos {f : ℝ → ℂ} {a : ℂ} : Bend f a →
    Bend (fun t => 2 * Real.cos t * f t) (2 * a - 2 * f 0) := by
  rintro ⟨d,h,ha⟩
  have c t := (Real.hasDerivAt_cos t).ofReal_comp.const_mul (2 : ℂ)
  refine ⟨_, fun t => (c t).mul (h t), ?_⟩
  convert (((Real.hasDerivAt_sin 0).neg.ofReal_comp.const_mul (2 : ℂ)).mul (h 0)).add
    ((c 0).mul ha) using 1
  simp; ring


private theorem bend_sym {u : SU2} (hu : u.re = 0) (n : ℕ) :
    Bend (fun t => (sym n).char (exp (t • axis u))) (-((n+1)*n*(n+2)) / 3) := by
  have h t : (exp (t • axis u)).re = Real.cos t := by
    unfold re
    rw [coe_exp_axis hu, Quaternion.re_add, Quaternion.re_smul]
    unfold re at hu
    simp [hu]
  have one : Bend (fun _ => 1) 0 :=
    ⟨_, fun t => hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  induction n using Nat.twoStepInduction with
  | zero => simpa
  | one =>
    simp only [char_sym_one,h]
    convert one.cos using 1
    · simp
    · norm_num
  | more n hn hn' =>
    convert hn'.cos.sub hn using 1
    · ext t : 1
      rw [← h, char_sym_step]; ring
    · simp; ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

open scoped Analysis.Langlands.Frobenius in
private theorem bend_char (X : URep G) (x : LieAlg G) :
    Bend (fun t => X.char (exp (t • x))) (X.diff x * X.diff x).trace := by
  have d (t : ℝ) : HasDerivAt (fun s => X.ρ (exp (s • x))) (X.ρ (exp (t • x)) * X.diff x) t := by
    have e : HasDerivAt (fun s : ℝ => X.ρ (exp (s • x))) (X.diff x) (t - t) := by
      simp only [sub_self, URep.ρ_exp, map_smul]
      exact MatLie.hasDerivAt_curve _
    have h := (e.comp_sub_const t t).const_mul (X.ρ (exp (t • x)))
    simpa only [← map_mul, ← exp_add_smul, add_sub_cancel] using h
  let T := (Matrix.traceLinearMap (Fin X.dim) ℝ ℂ).toContinuousLinearMap
  refine ⟨_, fun t => T.hasFDerivAt.comp_hasDerivAt t (d t), ?_⟩
  simpa using! T.hasFDerivAt.comp_hasDerivAt 0 ((d 0).mul_const (X.diff x))

/-- Axis generators have bracket-scale 2. The trace of their derivative
square on each type is determined by the dimension. -/
theorem trace_axis {u : SU2} (hu : u.re = 0) (q : SU2 →ₜ* G)
    (hq : Function.Surjective q) (X : UDual G) :
    let d := X.diff (LieAlg.map q (axis u))
    (d * d).trace = -(X.dim * (X.dim ^ 2 - 1 : ℂ)) / 3 := by
  obtain ⟨n,hn,_⟩ := exists_sym _ (X.urep.isContinuous_rep.comp q.toMonoidHom q.continuous)
    ((X.rep.simple_comp_iff hq).mpr X.simple)
  refine (bend_char X.urep _).unique ?_
  have hd : X.dim = n + 1 := by simpa using hn.dim
  rw [hd]
  convert bend_sym hu n using 1
  · funext t
    rw [← map_smul, exp_map, ← hn.char, FRep.char_comp, X.urep.char_rep]
    rfl
  · push_cast; ring

end OAI.NumberTheory.Langlands.SU2
