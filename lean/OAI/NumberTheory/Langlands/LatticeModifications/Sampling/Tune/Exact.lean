module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune.Generate
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Exact rescaling on generating parameters
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

open Polynomial IntermediateField

universe u

variable {k : Type*} [Field k] {K L : Type u} [NormedField K] [Algebra k K]
  [NormedField L] [Algebra k L]
  [IsUltrametricDist K] [IsUltrametricDist L]

/-- Trivial norm on constants. -/
def Flat (k K : Type*) [Field k] [NormedField K] [Algebra k K] : Prop :=
  ∀ a : k, a ≠ 0 → ‖algebraMap k K a‖ = 1

variable {s : K} {t : L} {r : ℝ}
  (fl : Flat k K) (hs : ‖s‖ ∈ Set.Ioo 0 1)
include fl hs

private lemma size_eval {p : k[X]} (hp : p ≠ 0) :
    ‖aeval s p‖ = ‖s‖ ^ (p.support.min' (support_nonempty.mpr hp)) := by
  rw [aeval_def, eval₂_eq_sum]
  change ‖∑ i ∈ p.support, algebraMap k K (p.coeff i) * s ^ i‖ = _
  have e i (h : i ∈ p.support) : ‖algebraMap k K (p.coeff i) * s ^ i‖ = ‖s‖ ^ i := by
    rw [norm_mul, fl _ (mem_support_iff.mp h), one_mul, norm_pow]
  have m := pow_right_strictAnti₀ hs.1 hs.2
  have n := support_nonempty.mpr hp
  rw [IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne n]
  · refine le_antisymm (Finset.sup'_le _ _ fun i hi => (e i hi).trans_le
      (m.antitone (Finset.min'_le _ _ hi))) ?_
    exact (e _ (p.support.min'_mem n)).symm.trans_le (Finset.le_sup'
      (fun i => ‖algebraMap k K (p.coeff i) * s ^ i‖) (p.support.min'_mem n))
  · intro i hi j hj h
    rw [e i hi, e j hj]
    exact m.injective.ne h

lemma Flat.transcendental : Transcendental k s := by
  rintro ⟨p,h,e⟩
  exact (pow_pos hs.1 _).ne'
    ((size_eval fl hs h).symm.trans (by rw [e, norm_zero]))

variable (gl : Flat k L) (ht : ‖t‖ ∈ Set.Ioo 0 1)
  (hr : 0 < r) (eq : ‖t‖ = ‖s‖ ^ r)
include gl ht hr eq

private lemma start :
    ∃ f : k⟮s⟯ →ₐ[k] L, Scales r f.toRingHom ∧ f (AdjoinSimple.gen k s) = t := by
  let a := RatFunc.algEquivOfTranscendental s (fl.transcendental hs)
  let b := RatFunc.algEquivOfTranscendental t (gl.transcendental ht)
  refine ⟨k⟮t⟯.val.comp (a.symm.trans b).toAlgHom, ?_, ?_⟩
  · have p (q : k[X]) : ‖aeval t q‖ = ‖aeval s q‖ ^ r := by
      by_cases h : q = 0
      · simp [h, Real.zero_rpow hr.ne']
      · rw [size_eval gl ht h, size_eval fl hs h, eq, Real.rpow_pow_comm (norm_nonneg _)]
    intro x
    obtain ⟨y,rfl⟩ := a.surjective x
    change ‖(b (a.symm (a y)) : L)‖ = ‖(a y : K)‖ ^ r
    rw [a.symm_apply_apply, RatFunc.algEquivOfTranscendental_apply,
      RatFunc.algEquivOfTranscendental_apply, norm_div, norm_div, p, p,
      Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  · change (b (a.symm _) : L) = _
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]

/-- Topological-algebraic generation over constants by one element. -/
def Generates (k : Type*) [Field k] [Algebra k K] (s : K) : Prop :=
  Dense {x : K | IsAlgebraic k⟮s⟯ x}

theorem exact_change [CompleteSpace K] [IsAlgClosed K] [CompleteSpace L] [IsAlgClosed L]
    (gs : Generates k s) (gt : Generates k t) :
    ∃ e : K ≃ₐ[k] L, (∀ x, ‖e x‖ = ‖x‖ ^ r) ∧ e s = t := by
  obtain ⟨f,h,a⟩ := start fl hs gl ht hr eq
  let x := AdjoinSimple.gen k s
  have b : 1 < ‖x⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hs.1).mpr hs.2
  obtain ⟨g,hg,i⟩ := h.extend (F := k⟮s⟯.toSubfield) hr gs ⟨_, b⟩
  have e : g s = t := (i x).trans a
  let z : K →ₐ[k] L :=
    { g with commutes' := fun c => (i (algebraMap k k⟮s⟯ c)).trans (f.commutes _) }
  have incl : k⟮t⟯ ≤ z.fieldRange := adjoin_simple_le_iff.mpr ⟨s,e⟩
  have gen : Full g.fieldRange := Full.mono (F := k⟮t⟯.toSubfield) gt incl
  exact ⟨.ofBijective z ⟨g.injective, hg.surjective hr gen⟩, hg, e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune
