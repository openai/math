module

public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.NN.Assembly
import OAI.NumberTheory.ShaAV.NN.Select
import OAI.NumberTheory.ShaAV.NN.Detect
import OAI.NumberTheory.ShaAV.AG.CI.BaseFree
import OAI.NumberTheory.ShaAV.Inf.Fraction


set_option autoImplicit false

namespace SAV.NN

open MvPolynomial

private lemma rec_of_baseFree {X : PV} {σ : Type} (ξ : X.Arc σ)
    (f : Option σ → X → ℂ) (hf : ∀ i, f i ∈ X.forms 1) (hz : ∀ x, ∃ i, f i x ≠ 0)
    (hax : ∀ i, ξ.form 1 (f i) = axial σ ℂ i) :
    ∃ c : ℕ, Rec (axes σ ℂ) (space ξ.coord) c := by
  obtain ⟨c, _, h⟩ := X.exists_baseFree
  have mem {d} {g} (hg : g ∈ X.forms d) : ξ.form d g ∈ space ξ.coord ^ d := by
    obtain ⟨P, hP, rfl⟩ := X.mem_forms.mp hg
    rw [ξ.form_ev hP, space_pow]
    exact ⟨P, hP, rfl⟩
  refine ⟨c, one_mem_axes, ?_, inferInstance, ?_⟩
  · rw [axes, space_le]
    intro i
    simpa only [pow_one, hax] using mem (hf i)
  · have H := h Nat.zero_lt_one (show c * 1 ≤ c + 1 by simp) hf hz
    rw [Nat.add_sub_cancel] at H
    let S := space ξ.coord ^ c * axes σ ℂ
    rw [space_pow, mul_comm]
    rintro _ ⟨P, hP, rfl⟩
    rw [AlgHom.toLinearMap_apply, ← ξ.form_ev hP]
    have hh := H (X.ev_mem hP)
    generalize X.ev P = g at *
    suffices g ∈ X.forms (c + 1) ∧ ξ.form (c + 1) g ∈ S from this.2
    induction hh using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, q, hq, rfl⟩ := he
      rw [ξ.form_mul hq (hf i), hax]
      exact ⟨X.mul_mem hq (hf i), Submodule.mul_mem_mul (mem hq) (mem_space _ _)⟩
    | zero => exact ⟨zero_mem _, by rw [PV.Inf.form_zero]; exact zero_mem _⟩
    | add _ _ _ _ a b =>
      rw [ξ.form_add a.1 b.1]
      exact ⟨add_mem a.1 b.1, S.add_mem a.2 b.2⟩
    | smul _ _ _ a =>
      rw [ξ.form_smul _ a.1]
      exact ⟨Submodule.smul_mem _ _ a.1, S.smul_mem _ a.2⟩

variable [SmoothKit]

open Cone in
local instance : Normalization where
  detect := detect
  exists_rec X := by
    obtain ⟨p, hp, hz⟩ := select X
    suffices ∃ c, Rec (axes _ ℂ) (space (p.arc 0).coord) c by
      obtain ⟨c, h⟩ := this
      exact ⟨p, c, hp, h⟩
    let f : Option (Fin X.g) → X → ℂ := fun o =>
      Option.elim o (X.var X.den) (fun i => X.ev (lin X (p.mat i)))
    apply rec_of_baseFree _ f
    · rintro (_|i)
      · exact X.var_mem _
      · exact X.ev_mem (lin_hom ..)
    · intro x
      by_cases h : X.coord x X.den = 0
      · obtain ⟨i, hi⟩ := hz x h
        refine ⟨some i, ?_⟩
        change X.ev _ x ≠ 0
        rwa [X.ev_apply, lin_eval]
      · exact ⟨none, h⟩
    · have hn : (p.arc 0).coord X.den = 1 := by
        simpa only [AV.den, AV.Params.arc_base] using (p.arc 0).norm
      rintro (_|i)
      · exact ((p.arc 0).form_var _).trans hn
      · change (p.arc 0).form 1 (X.ev _) = MvPowerSeries.X i
        rw [(p.arc 0).form_ev (lin_hom ..), ← p.evalInf_arc_zero]
        simp [lin, AV.Params.evalInf, PV.Inf.aff, hn]

public theorem exists_nnTheory : ∃ D : NNData, @NNTheory D := exists_theory

public noncomputable instance nnData : NNData := exists_nnTheory.choose

public instance nnTheory : NNTheory := exists_nnTheory.choose_spec

end SAV.NN
