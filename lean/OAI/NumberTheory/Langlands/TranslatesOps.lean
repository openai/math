module

public import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
import OAI.NumberTheory.Langlands.TranslatesCoefficient

/-!
# Operations on finite-translate functions
-/

public section

namespace OAI.NumberTheory.Langlands

variable {k G : Type} [Field k] [Group G] {f g : G → k}

theorem translateSpan_zero : translateSpan (0 : G → k) = ⊥ := by
  exact le_bot_iff.mp (translateSpan_le.mpr fun x => by rw [map_zero]; exact Submodule.zero_mem _)

theorem translateSpan_add (f g : G → k) :
    translateSpan (f + g) ≤ translateSpan f ⊔ translateSpan g :=
  translateSpan_le.mpr fun x => by
    rw [map_add]
    exact Submodule.add_mem_sup (rightTranslate_mem _ _) (rightTranslate_mem _ _)

theorem translateSpan_smul {c : k} (hc : c ≠ 0) (f : G → k) :
    translateSpan (c • f) = translateSpan f := by
  have H (f : G → k) (c : k) : translateSpan (c • f) ≤ translateSpan f :=
    translateSpan_le.mpr fun x => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (rightTranslate_mem _ _)
  refine le_antisymm (H _ _) ?_
  simpa only [inv_smul_smul₀ hc] using H (c • f) c⁻¹

namespace FiniteTranslates

theorem zero : FiniteTranslates (0 : G → k) := by
  rw [FiniteTranslates, translateSpan_zero]
  infer_instance

theorem add (hf : FiniteTranslates f) (hg : FiniteTranslates g) :
    FiniteTranslates (f + g) := by
  unfold FiniteTranslates at *
  exact FiniteDimensional.of_injective _
    (Submodule.inclusion_injective (translateSpan_add f g))

theorem smul (hf : FiniteTranslates f) (c : k) :
    FiniteTranslates (c • f) := by
  obtain rfl | h := eq_or_ne c 0
  · rw [zero_smul]
    exact zero
  rw [FiniteTranslates, translateSpan_smul h]
  exact hf

theorem sum {ι : Type*} {s : Finset ι} {F : ι → G → k}
    (h : ∀ i ∈ s, FiniteTranslates (F i)) : FiniteTranslates (∑ i ∈ s, F i) := by
  exact Finset.sum_induction F FiniteTranslates (fun _ _ => add) zero h

private theorem coeff_twist (hf : FiniteTranslates f) (χ : G →* k) (x : G) :
    hf.ev 1 (((translateRep hf).twist χ).ρ x hf.vec) = χ x * f x := by
  change hf.ev 1 (χ x • ((translateRep hf).ρ x hf.vec)) = _
  rw [map_smul, ev_one_ρ_vec, smul_eq_mul]

theorem twist (hf : FiniteTranslates f) (χ : G →* k) :
    FiniteTranslates (fun x => χ x * f x) :=
  .of_coeff ((translateRep hf).twist χ) hf.vec _ (hf.coeff_twist χ)

end FiniteTranslates

theorem translateRep_twist (hf : FiniteTranslates f) (χ : G →* k) :
    ((translateRep hf).twist χ).Iso (translateRep (hf.twist χ)) := by
  refine translateRep_iso ((translateRep hf).twist χ) hf.vec (hf.ev 1)
    (hf.coeff_twist χ) ?_ ?_ _
  · change Submodule.span k
      (Set.range fun g => χ g • ((translateRep hf).ρ g hf.vec)) = ⊤
    apply top_le_iff.mp
    rw [← hf.span_vec, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    beta_reduce
    rw [SetLike.mem_coe, ← inv_smul_smul₀ ((Group.isUnit g).map χ).ne_zero
      ((translateRep hf).ρ g hf.vec)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  · intro x hx
    refine Subtype.ext (funext fun g => ?_)
    specialize hx g
    change hf.ev 1 (χ g • ((translateRep hf).ρ g x)) = 0 at hx
    rw [map_smul, FiniteTranslates.ev_ρ, one_mul, smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left ((Group.isUnit g).map χ).ne_zero

theorem line_embeds_translateRep (hf : FiniteTranslates f) (χ : G →* k) :
    (FRep.line χ).Embeds (translateRep hf) ↔ ⇑χ ∈ translateSpan f := by
  constructor
  · rintro ⟨i, hi⟩
    let u : translateSpan f := i (1 : k)
    have ee (g : G) : u.val g = χ g * u.val 1 := by
      have eq : (translateRep hf).ρ g u = χ g • u := by
        dsimp only [u]
        rw [← map_smul i]
        exact (i.isIntertwining _ _ g _).symm
      have h := congrArg (fun v => v.val 1) eq
      change u.val (1 * g) = _ at h
      rw [one_mul] at h
      exact h
    have h : u.val 1 ≠ 0 := by
      intro e
      apply one_ne_zero (α := k)
      refine hi ?_
      rw [map_zero]
      refine Subtype.ext (funext fun g => ?_)
      change u.val g = 0
      rw [ee g, e, mul_zero]
    rw [show ⇑χ = (u.val 1)⁻¹ • u.val from funext fun g => by
      rw [Pi.smul_apply, smul_eq_mul, ee g, mul_comm (χ g), inv_mul_cancel_left₀ h]]
    exact Submodule.smul_mem _ _ u.property
  · intro hχ
    let u : translateSpan f := ⟨χ, hχ⟩
    let i : k →ₗ[k] translateSpan f := LinearMap.toSpanSingleton _ _ u
    have ei (x : k) (g : G) : (i x).val g = x * χ g := rfl
    refine ⟨⟨i, fun g => LinearMap.ext (fun x => Subtype.ext (funext fun y => ?_))⟩, ?_⟩
    · change (i (χ g * x)).val y = (i x).val (y * g)
      rw [ei, ei, map_mul]
      ac_rfl
    · change Function.Injective i
      intro x y e
      have := congrArg (fun v => v.val 1) e
      simpa only [ei, map_one, mul_one] using this

end OAI.NumberTheory.Langlands
