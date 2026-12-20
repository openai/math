module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Load
public import OAI.NumberTheory.RankCircuits.XL.Seed.Torsion
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import OAI.NumberTheory.RankCircuits.XL.Seed.Gale
import Mathlib.NumberTheory.LSeries.Positivity

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open DirSeries
open scoped ComplexOrder

/-! Simultaneous nonvanishing at 1. -/

private def Clears (E : Echo) (P : Prop) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f (-1) = 0 ∧
    ∀ s : ℂ, 1 < s.re → f s = E.L s * (if P then s-1 else 1)

private lemma shines (E : Echo) (hn : ∀ q, 0 ≤ E q)
    {f : ℂ → ℂ} (d : Differentiable ℂ f) (z : f (-1) = 0)
    (h : ∀ s : ℂ, 1 < s.re → f s = E.L s * (s-1)) : f 1 ≠ 0 := by
  intro ne
  have dd : Differentiable ℂ (dslope f 1) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      d.differentiableOn)
  have p : 0 < dslope f 1 ((-1:ℝ):ℂ) := LSeries.positive_of_differentiable_of_eqOn
    (a := E.coeff) (E.coeff_nn hn) (by simp) dd (x := 1)
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun _ hs ↦ (E.lSeries hs).summable))
    (fun s (hs : 1 < s.re) ↦ by
      have ns : s ≠ 1 := by rintro rfl; simp at hs
      rw [dslope_of_ne _ ns, slope_def_field, h s hs, ne, sub_zero,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr ns)]
      exact (E.lSeries hs).tsum_eq.symm)
    (-1)
  push_cast at p
  rw [dslope_of_ne _ (by norm_num),slope_def_field,z,ne] at p
  simp at p

private lemma bright_load {I : Type*} [Fintype I] [Zero I]
    (F : I → Echo) (pos : ∀ q, 0 ≤ (∑ i, F i) q)
    (h : ∀ i, Clears (F i) (i = 0)) (i : I) :
    (F i).Load (if i = 0 then 1 else 0) := by
  choose g d z e using h
  have n : (∏ j, g j 1) ≠ 0 := shines _ pos (f := fun s ↦ ∏ j, g j s) (by fun_prop)
    (Finset.prod_eq_zero (Finset.mem_univ 0) (z 0)) (fun s hs ↦ by
      simp_rw [fun j ↦ e j s hs]
      rw [Echo.L_sum _ _ hs, Finset.prod_mul_distrib]; simp)
  exact load_entire _ _ (d i)
    (fun eq ↦ n (Finset.prod_eq_zero (Finset.mem_univ _) eq)) (e i)

private lemma Clears.erase {E : Echo} {P : Prop} (h : Clears E P) (a : Leaf) :
    Clears (E - a.echo) P :=
  let ⟨f,d,z,e⟩ := h
  ⟨_,d.mul a.diff_pol,by simp [z],fun s hs ↦ by
    simp only [Pi.mul_apply, e s hs, Echo.L_sub _ _ hs, a.L_eq (one_pos.trans hs),
      div_inv_eq_mul, mul_right_comm (E.L _) _ (a.pol _)]⟩

open Paint

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {t : Finset (V K)}

private lemma hecke_clears (H : Hecke K) (s : H.F.bad ⊆ t) :
    Clears (echo t H.χ) (H = 0) := by
  rw [← Finset.union_eq_left.mpr s]
  clear s
  induction t using Finset.induction with
  | empty => rw [Finset.empty_union]; exact H.entire
  | insert _ _ _ ih => rw [Finset.insert_union,echo_insert]; exact ih.erase _

variable {A : Type*} [AddCommGroup A] {q : D K →+ A}

private lemma clears_tone (h : IsSmoothQuot t q) (χ : A →+ Phase) :
    Clears (echo t (χ.comp q)) (χ = 0) := by
  by_cases n : χ = 0
  · subst χ
    simpa using hecke_clears (0 : Hecke K) (t := t) (by simp)
  obtain ⟨F,s,r,p,c⟩ := (h.smooth.post χ).primary
  let H : Hecke K := ⟨F,r,p⟩
  have nh : H ≠ 0 := by
    intro e
    refine n (AddMonoidHom.ext fun a ↦ ?_)
    obtain ⟨J,away,rfl⟩ := h.onto a
    change χ.comp q J = 0
    rw [← c J away, show r = H.χ from rfl, e]
    rfl
  rw [← echo_congr t H.χ _ (fun v hv ↦ c _ (Away.atom hv))]
  simpa [n,nh] using hecke_clears H s

theorem IsSmoothQuot.tone_load (h : IsSmoothQuot t q) (χ : A →+ Phase) :
    (echo t (χ.comp q)).Load (if χ = 0 then 1 else 0) := by
  have := h.finite
  let := Fintype.ofFinite (A →+ Phase)
  refine bright_load _ ?_ (clears_tone h) χ
  intro pp
  simp_rw [Echo.sum_apply,echo_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  by_cases hv : v ∈ t
  · simp [leaf_zero _ _ hv]
  simp_rw [leaf_apply, val_atom, ite_eq_right hv, AddMonoidHom.comp_apply,
    ← glow_nsmul, ← map_nsmul]
  split
  · rw [← Finset.mul_sum, tone_sum]
    split <;> positivity
  · simp
