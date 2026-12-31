module

public import OAI.NumberTheory.Langlands.Reel.Water
import OAI.NumberTheory.Langlands.GeoDescent
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Coefficient hubs
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands
open _root_.Filter Set

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ)


private lemma at_field (σ : AlgClosure ℚ →+* QpBar ℓ)
    (E : LField) (h : ι.symm Complex.I ∈ range (σ.comp E.emb)) :
    ∃ u : Site ι, range (σ.comp E.emb) ⊆ range u.2.num ∧
      ∃ (v : FinPlace E) (τ : PEmbedding ℓ v.Comp),
        pEmbeddingRes ⟨v,τ⟩ = σ.comp E.emb ∧ range τ.1 ⊆ range u.2.loc := by
  obtain ⟨i,r⟩ := h
  obtain ⟨⟨v,τ⟩,e⟩ := pEmbeddingRes_surjective (σ.comp E.emb)
  let D : Hub := {
    K := v.Comp
    E := E
    ι := algebraMap _ _
    dense := v.toPlace.denseRange
    σ := ι.toRingHom.comp (σ.comp E.emb)
    i := i
    sigma_i := by rw [RingHom.comp_apply,r]; exact ι.apply_symm_apply _
  }
  have num : τ.1.comp D.ι = σ.comp E.emb := e
  let j : Port D ι := ⟨τ.1,τ.2,fun x => congrArg ι (DFunLike.congr_fun num x),
    PEmbedding.resChar_eq τ⟩
  refine ⟨⟨D,j⟩,?_,v,τ,e,Subset.rfl⟩
  rw [← num]
  exact Subset.rfl

set_option backward.isDefEq.respectTransparency false in
theorem water : Nonempty (Water ι) := by
  let B := algebraicClosure ℚ (QpBar ℓ)
  let g := IsAlgClosure.equiv ℚ (AlgClosure ℚ) B
  let σ := (B.val.comp g.toAlgHom).toRingHom
  have alg x (hx : IsAlgebraic ℚ x) :
      ∀ᶠ E : LField in atTop, x ∈ range (σ.comp E.emb) := by
    obtain ⟨a,ha⟩ := g.surjective (⟨x, mem_algebraicClosure_iff.mpr hx⟩ : B)
    have m : σ a = x := congrArg Subtype.val ha
    filter_upwards [LField.eventually_mem_subfield a] with E he
    obtain ⟨y,e⟩ := LField.mem_subfield.mp he
    exact ⟨y,by rw [RingHom.comp_apply,e,m]⟩
  have ai : IsAlgebraic ℚ (ι.symm Complex.I) := by
    refine IsAlgebraic.of_pow (by decide : 0 < 2) ?_
    rw [← map_pow,Complex.I_sq,map_neg,map_one]
    exact isAlgebraic_one.neg
  obtain ⟨F,p⟩ := eventually_atTop.mp (alg _ ai)
  choose u num loc using fun E : LField => at_field ι σ (E ⊔ F) (p _ le_sup_right)
  have t : Tendsto (fun E : LField => E ⊔ F) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_sup_left) tendsto_id
  exact ⟨{
    flow := atTop.map u
    loc := fun x => eventually_map.mpr ((t.eventually (QpBar.eventually_mem_range σ x)).mono
      (fun E h => by obtain ⟨v,τ,e,s⟩ := loc E; exact s (h v τ e)))
    num := fun {x} h => eventually_map.mpr ((t.eventually (alg x h)).mono
      (fun E m => num E m))
  }⟩

end OAI.NumberTheory.Langlands.Reel
