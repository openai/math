module

public import OAI.Analysis.TaylorSeparation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FilteredOperatorTests
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Arcs

/-!
# Dual filtrations on rescaled analytic arcs

Coefficient extraction from the Taylor frames for all natural rescalings
recovers eventual vanishing in the original analytic filtration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis Schanuel.Flags Schanuel.Specialization
open PowerSeries Matrix Filter
open scoped Topology Matrix.Norms.Operator

variable {e : Type} [Fintype e] [DecidableEq e]

local notation "B" => PowerSeries ℂ

def rescaleArc (F : Arc e) (b : ℕ) : Arc e :=
  ⟨F.degree, fun z => F.basis (b * z)⟩

lemma analyticAt_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (h : AnalyticAt ℂ f 0) (b : ℂ) :
    AnalyticAt ℂ (fun z => f (b*z)) 0 :=
  AnalyticAt.comp (g := f) (by simpa) (analyticAt_const.mul analyticAt_id)

lemma rescaleArc_hol {F : Arc e} (h : F.Hol) (b) : (rescaleArc F b).Hol :=
  analyticAt_rescale (arc_mat h) _

def rescaledTaylorFrame {F : Arc e} (h : F.Hol) (b : ℕ) : Frame e B := taylorFrame (rescaleArc_hol h b)

lemma rescaledTaylorFrame_mem_dualFiltration_iff {F : Arc e} (h : F.Hol) (x : e → B) (p : ℕ) :
    (∀ b, x ∈ dualFiltration (rescaledTaylorFrame h b) p) ↔
      ∀ d, ∀ᶠ z in 𝓝 0, coeff d ∘ x ∈ dualFiltration (F.atPt z) p := by
  have sep (j) :
      (∀ b, (x ᵥ* (rescaledTaylorFrame h b).mat) j = 0) ↔
        ∀ d, ∀ᶠ z in 𝓝 0, ((coeff d ∘ x) ᵥ* F.mat z) j = 0 :=
    taylorSeries_rescale_linearCombination_eq_zero_iff (fun i => (arc_mat h).op_apply i j) x
  constructor
  · intro hx d
    show ∀ᶠ z in 𝓝 0, ∀ j, F.degree j < p → _
    exact eventually_all.mpr fun j => eventually_all.mpr fun l =>
      (sep j).mp (fun b => hx b j l) d
  · intro hx b j l
    exact (sep j).mpr (fun d => (hx d).mono fun _ hv => hv j l) b

lemma dualFiltration_le_of_coor_mem {R : Type*} [CommRing R] (F : Frame e R) (p) (D : Submodule R (e → R))
    (h : ∀ i, p ≤ F.degree i → F.coor i ∈ D) :
    dualFiltration F p ≤ D := by
  intro v hv
  have : v = ∑ i, (v ᵥ* F.mat) i • F.coor i := by
    nth_rw 1 [← vecMul_one v, ← F.mat_mul_coor, ← vecMul_vecMul]
    funext i; rw [Finset.sum_apply]; rfl
  rw [this]
  refine D.sum_mem fun i _ => ?_
  obtain hi | hi := lt_or_ge (F.degree i) p
  · simp [hv i hi]
  exact D.smul_mem _ (h i hi)

/-- Matrix test on coor rows. -/
lemma eventually_vecMul_mem_dualFiltration_of_coeff_test {F : Arc e} (h : F.Hol) (M : Matrix e e B) (p q)
    (test : ∀ b i, p ≤ F.degree i →
      (rescaledTaylorFrame h b).coor i ᵥ* M ∈ dualFiltration (rescaledTaylorFrame h b) q)
    (d) :
    ∀ᶠ z in 𝓝 0, ∀ v ∈ dualFiltration (F.atPt z) p,
      v ᵥ* M.map (coeff d) ∈ dualFiltration (F.atPt z) q := by
  suffices ev : ∀ᶠ z in 𝓝 0, ∀ i, p ≤ F.degree i →
      F.coor z i ᵥ* M.map (coeff d) ∈ dualFiltration (F.atPt z) q by
    refine ev.mono fun z ez v hv =>
      dualFiltration_le_of_coor_mem _ _ ((dualFiltration (F.atPt z) q).comap (vecMulLinear (M.map (coeff d)))) ez hv
  refine eventually_all.mpr fun i => eventually_all.mpr fun hi => ?_
  show ∀ᶠ z in 𝓝 0, ∀ j, F.degree j < q →
    ((F.coor z i ᵥ* M.map (coeff d)) ᵥ* F.mat z) j = 0
  refine eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
  have c := fun k => (arc_coor h).op_apply i k
  have t := fun l => (arc_mat h).op_apply l j
  have f (lk : e × e) := (c lk.2).fun_mul (t lk.1)
  have sep := taylorSeries_rescale_linearCombination_eq_zero_iff f (fun lk => M lk.2 lk.1)
  have ts (b : ℕ) (k l) :
      taylorSeries 0 (fun z => F.coor (b*z) i k * F.mat (b*z) l j) =
        (rescaledTaylorFrame h b).coor i k * (rescaledTaylorFrame h b).mat l j :=
    taylorSeries_mul (analyticAt_rescale (c k) b) (analyticAt_rescale (t l) b)
  simp only [Fintype.sum_prod_type, ts] at sep
  refine (sep.mp (fun b => ?_) d).mono fun z hz => ?_
  · have := test b i hi j hj
    simpa [vecMul, dotProduct, Finset.sum_mul, mul_assoc, mul_left_comm] using this
  · simpa [vecMul, dotProduct, Finset.sum_mul, mul_assoc, mul_left_comm] using hz

end OAI.NumberTheory.Transcendence.IteratedPeriods
