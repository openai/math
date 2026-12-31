module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Towers
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
import OAI.NumberTheory.Langlands.ClosureHom.Factor
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.GlobalOps

/-! Base change after automorphic induction in Galois extensions. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open Isobar Param

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

@[expose] def act (e : F ≃+* E) (A : Isobar F) : Isobar E :=
  A.bc e

variable (F E) [Algebra F E] [IsGalois F E]

structure Galois : Prop where
  formula (D : Isobar E) :
    (D.ai (algebraMap F E)).bc (algebraMap F E) =
      ∑ σ : Gal(E/F), act σ.toRingEquiv D
  square (D : Isobar E) : D.Cuspidal →
    (D.ai (algebraMap F E)).pairing (D.ai (algebraMap F E)) =
      Nat.card {σ : Gal(E/F) // act σ.toRingEquiv D = D}

variable {F E}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {ι : ClosureHom ℚ F} {κ : ClosureHom ℚ E}

private theorem split (a : MotionArc K ι κ) (ha : a.f.base = algebraMap F E)
    (b : Gal(E/F) → MotionArc K κ κ) (hb : ∀ σ, (b σ).f.base = σ)
    (P : Param (ZF K κ)) :
    (P.ind a.map).comp a.map = ∑ σ, P.comp (b σ).map := by
  have e (σ) : ((b σ).comp a).f.base = a.f.base := by
    rw [MotionArc.comp_f, ClosureHom.comp_base, hb, ha]
    exact RingHom.ext (fun x ↦ σ.commutes x)
  let r σ : ZF K ι := (1, ((b σ).comp a).ratio a (e σ))
  refine P.ind_split ⟨a.map_isOpenEmbedding, inferInstance⟩ _ r ?_ ?_
  · have ec : Nat.card (Gal(E/F)) = Nat.card (ZF K ι ⧸ a.map.toMonoidHom.range) := by
      change _ = a.map.toMonoidHom.range.index
      rw [a.index_map, ha, RingHom.degree_algebraMap, IsGalois.card_aut_eq_finrank]
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,ec⟩
    intro σ τ h
    obtain ⟨z,hz⟩ := QuotientGroup.eq.mp h
    change a.map z = (r σ)⁻¹ * r τ at hz
    have he : r τ = r σ * a.map z := by rw [hz,mul_inv_cancel_left]
    have rel (σ) : a.f.comp (.auto (ZF.gal K ι (r σ))) = (b σ).f.comp a.f :=
      ((b σ).comp a).ratio_auto a (e σ)
    have eq : (b σ).f.comp (.auto (ZF.gal K κ z)) = (b τ).f := by
      apply a.f.comp_right_cancel a.f.finite
      rw [ClosureHom.comp_assoc, ClosureHom.auto_comp, ← ClosureHom.comp_assoc, ← rel,
        ClosureHom.comp_assoc, ← ClosureHom.auto_mul, ← a.gal_map, ← map_mul, ← he, rel]
    have hh := congrArg ClosureHom.base eq
    rw [ClosureHom.comp_base, ClosureHom.auto_base, RingHom.comp_id, hb, hb] at hh
    exact AlgEquiv.ext fun x ↦ congrArg (fun f : E →+* E ↦ f x) hh
  · intro σ x
    symm
    have t := ((b σ).comp a).ratio_map a (e σ) x
    rw [MotionArc.comp_map] at t
    exact (mul_inv_eq_iff_eq_mul.mp t)

variable (F E) [HasCoeff K]

theorem galoisFormula (h : TransferCoeff K) (D : Isobar E) :
    (D.ai (algebraMap F E)).bc (algebraMap F E) =
      ∑ σ : Gal(E/F), act σ.toRingEquiv D := by
  let ι := ClosureHom.of (algebraMap ℚ F)
  let κ := ClosureHom.of (algebraMap ℚ E)
  obtain ⟨a,ea⟩ := MotionArc.exists_arc K ι κ (.of (algebraMap F E))
  choose b eb using fun σ : Gal(E/F) ↦ MotionArc.exists_arc K κ κ (.of σ)
  have ha : a.f.base = algebraMap F E := congrArg ClosureHom.base ea
  have hb (σ) : (b σ).f.base = σ := congrArg ClosureHom.base (eb σ)
  let gp : Isobar E →+ Param (ZF K κ) :=
    ⟨⟨globalParam K κ,globalParam_zero ..⟩,globalParam_add K κ⟩
  apply h.injective κ
  rw [← ha, ((h.base a).bc _).eq, ((h.base a).ai _).eq, split a ha b hb]
  change _ = gp _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change _ = globalParam K κ (D.bc σ)
  rw [← hb, ((h.base (b σ)).bc _).eq]

theorem galois (h : TransferCoeff K) (t : Transfer)
    (hc : ∀ (σ : E ≃+* E) (D : Isobar E), D.Cuspidal → (act σ D).Cuspidal) :
    Galois F E where
  formula := galoisFormula F E h
  square D hd := by
    classical
    rw [← (t.base _).adj, galoisFormula F E h]
    let p : Isobar E →+ ℕ := ⟨⟨fun I ↦ I.pairing D,pairing_zero D⟩,fun _ _ ↦ pairing_add ..⟩
    change p _ = _
    rw [map_sum, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (act _ D).pairing D = _
    obtain ⟨q,e⟩ := hc σ.toRingEquiv D hd
    rw [e,pairing_singleton]
    obtain ⟨r,rfl⟩ := hd
    simp [mult_singleton,eq_comm]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
