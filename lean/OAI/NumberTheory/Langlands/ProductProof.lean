module

public import OAI.NumberTheory.Langlands.ProductAPI
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.Flath
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.ConductorBasic

/-! Completion normalization for Rankin–Selberg. -/

public section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]

namespace EulerData

theorem HasContinuation.productLaw {D : EulerData F}
    (h : D.HasContinuation) (ht : D.Tempered) : D.ProductLaw where
  finite s hs := by
    simp only [← D.localFinite_apply]
    exact h.hasProd ht.growth (by simpa)
  completed s hs := by
    have hc : (D.conductor : ℂ) ≠ 0 := by exact_mod_cast D.conductor_pos.ne'
    rw [D.completedCentered_apply, D.completed_apply_left (ht.archFactor_ne_zero (by linarith)),
      D.conductorFactor_apply, D.conductorFactor_apply, D.archFactor_apply,
      sub_eq_add_neg, add_div, Complex.cpow_add _ _ hc]
    ring
  ne_zero s hs := by
    rw [← MerUnits.ord_eq_zero_iff, ord_completedCentered]
    exact h.ord_completed_tempered ht hs

end EulerData

namespace MerUnits

open Filter

lemma finprod_apply {ι : Type*} {f : ι → MerUnits} {s : ℂ}
    (h : ∀ᶠ i in cofinite, f i = 1) (hs : ∀ i, f i s ≠ 0) :
    (∏ᶠ i, f i) s = ∏ᶠ i, f i s := by
  let S := (eventually_cofinite.mp h).toFinset
  have hS : ∀ i ∉ S, f i = 1 := by simp [S]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S),
    finprod_eq_prod_of_mulSupport_subset _ (s := S)]
  · exact prod_apply fun i _ => ((ord_eq_zero_iff ..).mpr (hs i)).ge
  · intro i hi
    contrapose! hi
    simp [hS i hi]
  · exact fun i hi => not_not.mp fun hi' => hi (hS i hi')

lemma HasDegree.center {ε : MerUnits} {q : ℕ} {a : ℤ} (h : ε.HasDegree q a)
    (hq : 0 < q) (s : ℂ) :
    ε s = ε (1/2) * (q : ℂ) ^ (-(a : ℂ) * (s - 1/2)) := by
  have ht := h.apply_add (1/2) (s - 1/2)
  rw [add_sub_cancel] at ht
  rw [ht, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hq.ne'), Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
  ring_nf

end MerUnits

namespace RS

variable {n m : ℕ}

lemma PairLaw.epsilon {π : AutoFamily F n} {τ : AutoFamily F m}
    (h : PairLaw π τ) (s : ℂ) :
    (∏ᶠ v, pairEpsilon (π v) (τ v) s) =
      (π.pairRootNumber τ : ℂ) * ((π.pair τ).conductor : ℂ) ^ (-(s - 1/2)) := by
  rw [← MerUnits.finprod_apply h.cofinite]
  · rw [h.product, MerUnits.const_mul_apply,
      MerUnits.div_apply _ ((π.pair τ).conductorFactor_ne_zero s),
      MerUnits.reflect_apply, EulerData.conductorFactor_apply, EulerData.conductorFactor_apply,
      ← Complex.cpow_sub]
    · ring_nf
    · exact_mod_cast (π.pair τ).conductor_pos.ne'
  · intro v
    obtain ⟨C, hC, hs⟩ := h.norm v
    rw [← norm_ne_zero_iff, hs]
    positivity

theorem productLaw [NeZero n] [NeZero m] [HasFlath] [PairTheory F] [FiniteRS.PairTheory]
    (π : UCusp F n) (τ : UCusp F m) (hπ : π.loc.Tempered) (hτ : τ.loc.Tempered)
    (c : CompletionLaw π τ) : ProductLaw π τ := by
  have hp : PairLaw π.loc τ.loc :=
    PairTheory.law _ _ hπ hτ
      (Place.eventually_iff_finite.mp π.base.eventually_loc_spherical)
      (Place.eventually_iff_finite.mp τ.base.eventually_loc_spherical)
  refine ⟨hp, c.continuation.productLaw hp.tempered, hp.epsilon, ?_⟩
  intro v ψ hψ h0 ε
  have hd : ε.HasDegree v.q (π.loc.pairConductor τ.loc v) := by
    rw [← v.resCard_comp]
    simpa [h0, AutoFamily.pairConductor] using
      FiniteRS.PairFactors.degree hψ (π.loc _).toIrr (τ.loc _).toIrr
  exact ⟨hd.ne_zero _, hd.center v.q_pos⟩

theorem char_zero_conductor (v : FinPlace F) :
    ∃ ψ : AddCharacter (Place.finite v).Comp, ψ ≠ 1 ∧ ψ.conductor = 0 :=
  AddCharacter.exists_conductor_eq (stdCharacter_ne_one _) 0

theorem productTheorem [HasFlath] [PairTheory F] [FiniteRS.PairTheory] [BZ.AllClassification]
    (hrs : Theorem F) (hr : ∀ n [NeZero n] (π : UCusp F n), π.loc.Tempered) :
    ProductTheorem F where
  main := hrs
  product π τ :=
    productLaw π τ (hr _ π) (hr _ τ) (Theorem.completion π τ)
  std _ := stdCharacter_ne_one _
  exists_zero_conductor _ := char_zero_conductor _
  generic π _ := ((HilbDual.tempered_nonarch _).mp (hr _ π _)).generic

end RS
end OAI.NumberTheory.Langlands
