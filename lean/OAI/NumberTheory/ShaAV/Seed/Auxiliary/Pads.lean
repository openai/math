module
public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Pad.Contact

/-!
# Local different bounds for auxiliary points
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real

namespace SAV.Auxiliary

/-- The local different depends only on the absolute value. -/
theorem localDiff_congr (K : Amb) [NumberField K] {p : Nat.Primes} (e d : Pad p)
    (h : ∀ x, ‖e x‖ = ‖d x‖) :
    localDiff K e = localDiff K d := by
  let σ := e.symm.trans d
  have hσ (x) : ‖σ x‖ = ‖x‖ := by
    rw [RingEquiv.trans_apply, ← h, RingEquiv.apply_symm_apply]
  let τ : FinEmb K p ≃ FinEmb K p :=
    { toFun := fun v => σ.toRingHom.comp v
      invFun := fun v => σ.symm.toRingHom.comp v
      left_inv := fun _ => RingHom.ext fun _ => σ.symm_apply_apply _
      right_inv := fun _ => RingHom.ext fun _ => σ.apply_symm_apply _ }
  have hd : padRes K d = τ (padRes K e) :=
    RingHom.ext fun x => congrArg d (e.symm_apply_apply (x : ℂ)).symm
  unfold localDiff localDiffAt
  simp only [finsum_eq_sum_of_fintype, hd]
  refine Fintype.sum_equiv τ _ _ fun v => ?_
  unfold padContact
  congr 2
  apply iSup_congr
  intro x
  change ‖padRes K e x - v x‖ = ‖σ _ - σ _‖
  rw [← map_sub, hσ]


theorem fixed_localDiff_bound [Pads] (K : Amb) [NumberField K] :
    ∃ C : ℝ, ∀ (p : Nat.Primes) (e : Pad p), localDiff K e ≤ C := by
  haveI : Finite {p // ¬ Unram K p} := (show Set.Finite {p | ¬ Unram K p} from cofinite_unram K).to_subtype
  obtain ⟨C,hC⟩ := Finite.exists_le (fun p : {p // ¬ Unram K p} =>
      log p.val.val + log (Module.finrank ℚ K))
  refine ⟨max C 0, fun p e => ?_⟩
  by_cases h : Unram K p
  · rw [Pads.unram_iff.mp h e]
    exact le_max_right _ _
  · exact (Pads.localDiff_bound _ _).trans ((hC ⟨p,h⟩).trans (le_max_left _ _))


/-- Transport under change of conjugate point or pad representative. -/
theorem localDiff_transport [Pads] (K : Amb) [NumberField K] {p : Nat.Primes}
    {g : AutC} {e d : Pad p} (h : ∀ x, ‖d (g x)‖ = ‖e x‖) :
    localDiff (K.map g.toRingHom.toRatAlgHom) d = localDiff K e :=
  (Pads.localDiff_map _ _ _).trans (localDiff_congr _ _ _ h)

/-- Discreteness gap used to get unramifiedness over a growing prime.
(Cf. `ShaFiniteness.Spec.Light`.) -/
theorem unram_of_small [Pads] (K : Amb) [NumberField K] (p : Nat.Primes)
    (h : ∀ e : Pad p, localDiff K e < log p.val / 2) :
    Unram K p := by
  refine Pads.unram_iff_inertia.mpr fun e g hg => ?_
  by_contra h'
  exact (h e).not_ge (Ram.diff_lb ⟨Ram.mk K ⟨g,hg⟩,
    fun he => h' (Ram.mk_eq_one.mp he)⟩)

end SAV.Auxiliary
