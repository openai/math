module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.DirLocal
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import OAI.NumberTheory.Langlands.GRH
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth
import OAI.NumberTheory.Langlands.LFunctionContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Classical Dirichlet L-functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open _root_.NumberField
open scoped Classical

variable (v : FinPlace ℚ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

open EulerData Filter Topology
variable {s : ℂ}

omit [NeZero N] in
private theorem bad (hd : v.p.val ∣ N) : χ v.p.val = 0 := by
  rw [← Int.cast_natCast, DirichletCharacter.apply_eq_zero_iff]
  simpa [Int.isCoprime_iff_gcd_eq_one, Nat.gcd_eq_left hd] using v.p.prop.ne_one

theorem right (hp : χ.IsPrimitive) (h : (eta χ).euler.HasContinuation) (hs : 1 < s.re) :
    (eta χ).euler.L s = χ.LFunction s := by
  apply (h.hasProd ((eta χ).tempered (unitary χ)).growth (by simpa using hs)).unique
  rw [χ.LFunction_eq_LSeries hs]
  convert FinPlace.ratEquiv.hasProd_iff.mpr (χ.LSeries_eulerProduct_hasProd hs) using 1
  funext w
  rw [Function.comp_apply, FinPlace.ratEquiv_apply, localFinite_apply, roots w _ hp,
    FinPlace.q_rat]
  split_ifs with hd
  · simp [bad w χ hd]
  · simp

/-- Off the possible pole, the analytic continuations agree (as germs). -/
theorem germ (hp : χ.IsPrimitive) (h : (eta χ).euler.HasContinuation) (hs : s ≠ 1 ∨ χ ≠ 1) :
    (eta χ).euler.L =ᶠ[𝓝 s] χ.LFunction ∧ AnalyticAt ℂ χ.LFunction s := by
  let U := {z : ℂ | z ≠ 1 ∨ χ ≠ 1}
  have hu : IsOpen U ∧ IsPreconnected U := by
    by_cases e : χ = 1
    · have : U = ({1} : Set ℂ)ᶜ := by ext; simp [U,e]
      rw [this]
      exact ⟨isClosed_singleton.isOpen_compl,
        (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected⟩
    · simp [U,e,isPreconnected_univ]
  have d : DifferentiableOn ℂ χ.LFunction U :=
    fun z hz => (χ.differentiableAt_LFunction _ hz).differentiableWithinAt
  have a := d.analyticAt (hu.1.mem_nhds hs)
  refine ⟨?_,a⟩
  apply (((eta χ).euler.L.nf s).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds a.meromorphicNFAt).mp
  let g := fun z => (eta χ).euler.L z - χ.LFunction z
  have m : MeromorphicOn g U :=
    fun z hz => ((eta χ).euler.L.meromorphic z).sub (d.analyticAt (hu.1.mem_nhds hz)).meromorphicAt
  have hs' : meromorphicOrderAt g s = ⊤ := by
    by_contra ne
    apply m.meromorphicOrderAt_ne_top_of_isPreconnected hu.2 hs
      (show 2 ∈ U from .inl (by norm_num)) ne
    rw [meromorphicOrderAt_eq_top_iff]
    have hr : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr (right χ hp h hz)
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hs'] with z hz
  exact sub_eq_zero.mp hz

theorem zeros (hp : χ.IsPrimitive) (h : (eta χ).euler.GRH)
    (hs : s ≠ 1 ∨ χ ≠ 1) (hz : χ.LFunction s = 0) :
    s.re = 1/2 ∨ ∃ n : ℕ, s = -n ∧ χ (-1) = (-1)^n := by
  obtain ⟨e,a⟩ := germ χ hp h.continuation hs
  have hl : 0 < (eta χ).euler.L.ord s := by
    refine lt_of_le_of_ne ((MerUnits.ord_nonneg_iff _ _).mpr (a.congr e.symm)) ?_
    exact fun g => (MerUnits.ord_eq_zero_iff _ _).mp g.symm (e.eq_of_nhds.trans hz)
  by_cases hc : 0 < (eta χ).euler.completed.ord s
  · exact .inl (h.zeros _ hc)
  right
  rw [ord_completed, archFactor, shifts, MerUnits.ofShifts_singleton,
      MerUnits.ord_translate, MerUnits.ord_Gammaℝ] at hc
  by_cases hx : ∃ n : ℕ, s + (if χ.Even then 0 else 1) = -(2 * n)
  swap
  · rw [ite_eq_right hx] at hc
    omega
  · obtain ⟨n,hn⟩ := hx
    split_ifs at hn with he
    · refine ⟨2*n, by simpa using hn, ?_⟩
      simpa [pow_mul] using (show χ (-1) = 1 from he)
    · refine ⟨2*n+1, by push_cast; linear_combination hn, ?_⟩
      have hm : χ.Odd := χ.even_or_odd.resolve_left he
      simpa [pow_add, pow_mul] using (show χ (-1) = -1 from hm)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
