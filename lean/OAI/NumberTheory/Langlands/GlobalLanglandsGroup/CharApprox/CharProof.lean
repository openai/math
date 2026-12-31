module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox.DenseChars

/-!
# Character extension via density on duals
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox

open Langlands

open Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]

section

variable
  (hd : ∀ w : Place F, DenseRange (PontryaginDual.map (awayMap w)))
  (hop : ∀ (v : Place F) (ε : ℝ), 0 < ε →
    ∀ᶠ ξ : PontryaginDual v.Compˣ in 𝓝 1, ∃ t : ℝ, |t| < ε ∧
      ξ.toUnits = LocalChar.normPow v.Comp (t * Complex.I))
  (hn : ∀ t : ℝ, ∃ ω : HeckeChar F, ω.IsUnitary ∧
    ∀ v, ω.localComponent v = LocalChar.normPow v.Comp (t * Complex.I))

include hd hop hn

lemma simultaneous (S : Finset (Place F)) (w) (hw : w ∉ S)
    (χ : ∀ v : Place F, LocalChar v.Comp) (hχ : ∀ v, (χ v).IsUnitary)
    (u) (hu : u ∈ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : HeckeChar F, ψ.IsUnitary ∧ ψ.localComponent u = χ u ∧
      (∀ v ∈ S, ∃ t : ℝ, |t| < ε ∧
        ψ.localComponent v = χ v * LocalChar.normPow v.Comp (t * Complex.I)) ∧
      (∀ v ∉ S, v ≠ w → (ψ.localComponent v).Unramified) := by
  let c (v) := (hχ v).toDual
  let P (v : Place F) (ξ : PontryaginDual v.Compˣ) := ∃ t : ℝ, |t| < ε / 2 ∧
    ξ.toUnits = χ v * LocalChar.normPow v.Comp (t * Complex.I)
  have hP : ∀ v ∈ S, ∀ᶠ ξ in 𝓝 (c v), P v ξ := by
    intro v _
    have h : Tendsto (fun ξ ↦ (c v)⁻¹ * ξ) (𝓝 (c v)) (𝓝 1) := by
      rw [← inv_mul_cancel (c v)]
      exact tendsto_const_nhds.mul tendsto_id
    filter_upwards [h.eventually (hop v (ε / 2) (half_pos hε))] with ξ hξ
    obtain ⟨t, ht, hξ⟩ := hξ
    refine ⟨t, ht, ?_⟩
    have : (c v).toUnits = χ v := PontryaginDual.toDual_toUnits _
    rw [← hξ, ← this, ← PontryaginDual.toUnits_mul, mul_inv_cancel_left]
  obtain ⟨Ψ, ha, hb⟩ := exists_local_approx w (hd w) S hw c P hP
  let ψ : HeckeChar F := Ψ.toUnits
  have ha' (v) (hv : v ∈ S) : ∃ t : ℝ, |t| < ε / 2 ∧
      ψ.localComponent v = χ v * LocalChar.normPow v.Comp (t * Complex.I) := ha v hv
  -- Correct at one place by a common small norm twist.
  obtain ⟨t, ht, he⟩ := ha' u hu
  obtain ⟨ω, ho, hw⟩ := hn t
  refine ⟨ψ / ω, Ψ.isUnitary_toUnits.div ho, ?_, ?_, ?_⟩
  · rw [HeckeChar.localComponent_div, he, hw, mul_div_cancel_right]
  · intro v hv
    obtain ⟨s, hs, hs'⟩ := ha' v hv
    refine ⟨s - t, ?_, ?_⟩
    · exact lt_of_le_of_lt (abs_sub _ _) (by simpa only [add_halves] using add_lt_add hs ht)
    · rw [HeckeChar.localComponent_div, hs', hw, Complex.ofReal_sub, sub_mul,
        sub_eq_add_neg, LocalChar.normPow_add, LocalChar.normPow_neg, div_eq_mul_inv, mul_assoc]
  · intro v hv hne
    rw [HeckeChar.localComponent_div, hw]
    refine LocalChar.Unramified.div (fun x hx ↦ ?_) (LocalChar.unramified_normPow _)
    exact (congrArg Circle.toUnits (hb v hv hne x hx)).trans (map_one _)

theorem extension [Infinite (Place F)] : CharacterExtension F where
  single v χ hχ := by
    classical
    let w := (Classical.arbitrary (NumberField.InfinitePlace F)).toPlace
    let c : ∀ v : Place F, LocalChar v.Comp := Function.update (fun _ ↦ 1) v.toPlace χ
    have h : c v.toPlace = χ := Function.update_self ..
    have hc (u) : (c u).IsUnitary := by
      by_cases e : u = v.toPlace
      · subst u; rwa [h]
      · rw [show c u = 1 from Function.update_of_ne e _ _]
        exact .one
    obtain ⟨ψ, hψ, he, _, hr⟩ := simultaneous hd hop hn {v.toPlace} w
      (by rw [Finset.mem_singleton]; exact nofun) c hc v.toPlace (Finset.mem_singleton_self _)
      1 zero_lt_one
    refine ⟨ψ, hψ, he.trans h, fun u hu ↦ hr _ ?_ nofun⟩
    rw [Finset.mem_singleton]
    exact fun e ↦ hu (Place.finite.inj e)
  approx S χ hχ u hu ε hε := by
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset S
    obtain ⟨ψ, h, e, a, _⟩ := simultaneous hd hop hn S w hw χ hχ u hu ε hε
    exact ⟨ψ, h, e, a⟩

end
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox
