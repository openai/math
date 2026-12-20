module

public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.ShaFiniteness.Green.Asum
import OAI.NumberTheory.ShaFiniteness.Adelic.Discriminant
import OAI.NumberTheory.ShaFiniteness.Adelic.Round

/-!
# Absolute versions of scaling and discriminant bounds
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC Divisor
namespace OAI.NumberTheory.ShaFiniteness

variable (K : Amb) [NumberField K]

theorem discr_bound (f : World → ℝ) (hf : WFinite f)
    (h : Submodule.span ℚ {x : K | ∀ w : World, w.v x ≤ exp (f w)} = ⊤) :
    rdLog K ≤ 2*(asum f + log (finrank ℚ K)) := by
  obtain ⟨b, hb⟩ := exists_basis_subset (finBasis ℚ K) h
  have : NeZero (finrank ℚ K) := ⟨finrank_pos.ne'⟩
  let D := Finset.univ.sup' Finset.univ_nonempty (fun i => prin (b i))
  have hD : Submodule.span ℚ {x | D.Cost x} = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact (cost_prin _).mono (Finset.le_sup' (fun i => prin (b i)) (Finset.mem_univ i))
  apply (discr_tuple D hD).trans
  gcongr
  rw [deg_def, ← asum_spec K _ D.cofinite]
  apply asum_mono (WFinite.place D.cofinite) hf
  intro w
  change (Divisor.eval (place K w)) D ≤ f w
  dsimp only [D]
  rw [Finset.apply_sup'_eq_sup'_comp _ (Divisor.eval (place K w)) (fun _ _ => rfl), Finset.sup'_le_iff]
  intro i _
  apply (log_le_iff_le_exp ((place K w).abs.pos (b.ne_zero i))).mpr
  rw [place_abs]
  exact hb i w

theorem exists_scaling (f : World → ℝ) (hf : WFinite f)
    (hc : ∀ w w', (place K w).abs = (place K w').abs → f w = f w')
    (S : Finset Nat.Primes)
    (hr : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, ∃ x : K, ‖e x‖ = exp (f (.fin e))) :
    ∃ x : K, x ≠ 0 ∧ ∀ w : World, w.v x ≤
      exp (winf (adelicCost K + asum f + ∑ p ∈ S, log p.val) w - f w) := by
  have hK : Over K f := fun _ _ h => hc _ _ (congrArg _ h)
  let g (v : Place K) := f (liftWorld v)
  have hgc : ∀ v w : Place K, v.abs = w.abs → g v = g w :=
    fun v w h => hc _ _ (by simpa only [place_liftWorld])
  have hgr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖ = exp (g (.fin ⟨p,e⟩)) := by
    intro p hp e
    have : Countable K := (finBasis ℚ K).equivFun.injective.countable
    obtain ⟨d,hd⟩ := extend_pair_Cp K.val.toRingHom e
    have he : d.toRingHom.comp K.val.toRingHom = e := RingHom.ext hd
    subst e
    change ∃ x : K, ‖d x‖ = exp (f (liftWorld (place K (.fin d))))
    rw [hK.lift_place]
    exact hr _ hp d
  obtain ⟨x,hx,hfin,hinf⟩ := exists_budget_scaling g (hf.lift_cofinite hK) hgc S hgr
  refine ⟨x,hx,fun w => ?_⟩
  rw [asum_lift hf hK, ← hK.lift_place w, exp_sub, le_div_iff₀ (exp_pos _)]
  cases w with
  | inf e => exact hinf (e.toRingHom.comp K.val.toRingHom)
  | fin e =>
    rw [winf,wbase,exp_zero]
    exact hfin _ (e.toRingHom.comp K.val.toRingHom)

end OAI.NumberTheory.ShaFiniteness
