module

public import OAI.NumberTheory.Langlands.SpectralConvention.Dictionary
public import OAI.NumberTheory.Langlands.RegularProof.RegularProof
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.AutTwist
import OAI.NumberTheory.Langlands.FastGL

/-!
# Comparing spectral occurrence and membership
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.SpectralConvention

open Langlands

open _root_.MeasureTheory Filter Topology
open Langlands.MGL Langlands.HilbRep Langlands.RegularData Langlands.RegularProof
open scoped Langlands.FastGL InnerProductSpace ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "μ" => spaceMeasure n F

lemma Occurs.of_iso {π σ : HilbRep G} (h : π.IsIso σ) (ho : Occurs σ) :
    Occurs π := by
  obtain ⟨e, he⟩ := h
  obtain ⟨T, hT, hm⟩ := ho
  refine ⟨T.comp e.toLinearIsometry, fun g v => ?_, fun v => hm _⟩
  change T (e _) =ᵐ[μ] _
  rw [he]
  exact hT _ _

variable {D : RegularData n F} {C : HilbRep.Subrep D.rep}
  {E : D.rep ≃ₗᵢ[ℂ] Lp ℂ 2 (spaceMeasure n F)}
  (hC : D.IsCuspSpace C)
  (hc : Concrete toAuto (spaceMeasure n F) D C E)

include hc

lemma mem (v) : v ∈ C.S ↔ CuspidalAE (E v ∘ toAuto) :=
  hc.mem _ _ (Lp.stronglyMeasurable _).measurable .rfl

lemma lift (π : HilbRep G) (T : π →ₗᵢ[ℂ] Lp ℂ 2 μ) (hT : Embedding π T) :
    ∃ L : π →ₗᵢ[ℂ] D.rep,
      π.Intertwines D.rep L ∧ (∀ v, L v ∈ C.S) ∧ ∀ v, E (L v) = T v := by
  let L := E.symm.toLinearIsometry.comp T
  have he (v) : E (L v) = T v := E.apply_symm_apply _
  refine ⟨L, fun g v => E.injective (Lp.ext ?_), fun v => (mem hc _).mpr ?_, he⟩
  · rw [he]
    exact (hT.1 g v).trans ((he v) ▸ (hc.act g (L v)).symm)
  · rw [he]
    exact hT.2 v

include hC

lemma smooth (π : HilbRep G) (T : π →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hT : Embedding π T) (v : π.ASmooth) :
    ∃ f : AutoSpace n F → ℂ, Continuous f ∧ T (π.aVal v) =ᵐ[μ] f ∧ IsCuspidal (f ∘ toAuto) ∧
      ∀ g, l2Corr (f ∘ toAuto) g = ⟪π.aVal v, π.ρ g (π.aVal v)⟫_ℂ := by
  obtain ⟨L, hL, hm, he⟩ := lift hc π T hT
  obtain ⟨h, h'⟩ := D.ofFn_realize L hL hC hm v
  obtain ⟨f, hf, r, e⟩ := hc.fn h
  rw [h', he] at r
  use f, hf, r
  rw [← e]
  exact ⟨(D.realize ..).cusp _, fun g => by
    rw [← aVal_aρ, (D.realize L hL hC hm).inner]
    simp only [l2Corr, AutoRealization.form_mul]⟩

variable [HaveAutoApprox]

lemma witness_of_occurs (τ : HilbDual G) (ho : Occurs τ.rep) :
    (∃ f, Witness τ f) ∧ τ.rep.Split := by
  obtain ⟨_, hT⟩ := ho
  obtain ⟨L, hL, hm, -⟩ := lift hc _ _ hT
  refine ⟨?_, D.split_of_embedding L hL⟩
  rw [← τ.mkDual_rep]
  exact D.occurs_of_embedding L hL hC hm τ.unitary τ.irred

lemma untwist_of_occurs (τ : HilbDual G) {χ : HeckeChar F} (hχ : χ.IsUnitary)
    (ho : Occurs (τ.rep.twist (χ.comp (classDet n F)))) :
    ∃ f, Witness τ f := by
  let ω := χ.comp (classDet n F)
  have hu : ω.IsUnitary := fun _ => hχ _
  obtain ⟨f, hf⟩ := (witness_of_occurs hC hc _ (.of_iso (τ.rep_twist ω hu) ho)).1
  have he : (τ.twist ω hu).twist ω⁻¹ hu.inv = τ := by
    rw [HilbDual.twist_twist]
    have z {η} (he : η = 1) (hη) : τ.twist η hη = τ := by cases he; exact τ.twist_one
    exact z (mul_inv_cancel _) _
  rw [← he]
  exact ⟨_, hf.twist χ⁻¹ hχ.inv⟩

omit [HaveAutoApprox] in
lemma occurs_of_centered [NeZero n]
    (right : ∀ {f : MGL n (Adele F) → ℂ}, IsAutoL2 f →
      ∀ g, IsAutoL2 (fun x => f (x * g)))
    (τ : UCusp F n) (hz : τ.Centered) :
    Occurs τ.rep := by
  obtain ⟨L, hL⟩ := embeds_of_centered right hC τ hz
  let T := C.emb.comp L
  have hT : τ.rep.Intertwines D.rep T := C.intertwines_emb.comp hL
  refine ⟨E.toLinearIsometry.comp T, fun g v => ?_, fun v => (mem hc (T v)).mp (C.emb_mem _)⟩
  change E (T _) =ᵐ[μ] _
  rw [hT]
  exact hc.act _ _

omit hC hc

public theorem spec [NeZero n] [HaveUnipotentDHaar F]
    (h : Result toAuto (spaceMeasure n F))
    (cen : ∀ τ : UCusp F n, ∃ t, (τ.shift t).Centered) :
    Specification F n := by
  obtain ⟨r, D, -, -, hp⟩ := h
  obtain ⟨C, hC, E, hc⟩ := hp (periodOK n F)
  refine ⟨fun τ => ?_, fun τ => ?_, smooth hC hc, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨π, rfl⟩
      obtain ⟨t, ht⟩ := cen π
      exact ⟨t, .of_iso (π.rep_twist _ _).symm (occurs_of_centered hC hc (r _) _ ht)⟩
    · rintro ⟨_, ho⟩
      exact ⟨⟨τ, untwist_of_occurs hC hc τ (fun x => by rw [HeckeChar.norm_normPow]; simp) ho⟩, rfl⟩
  · constructor
    · rintro ⟨π, hz, rfl⟩
      exact occurs_of_centered hC hc (r _) π hz
    · intro ho
      obtain ⟨hw, hs⟩ := witness_of_occurs hC hc τ ho
      exact ⟨⟨τ, hw⟩, hs, rfl⟩
  · intro v f hf he
    refine ⟨?_, hc.integ _ _ hf he⟩
    obtain ⟨v, rfl⟩ := E.surjective v
    exact (hc.mem _ _ hf he).symm.trans (mem hc _)
  · intro f hf hr a b h g
    refine ((Blocks.bin a b h).isPeriod_unipotent F).integrable
      (hf.comp (continuous_subtype_val.mul continuous_const)) ?_
    rintro _ ⟨γ, rfl⟩ u
    change f ((rat γ.val * u.val) * g) = _
    rw [mul_assoc, hr]
  · intro f hf hr hs hm g
    refine hm.star.integrable_mul (show MemLp (fun x => f (x * g)) 2 _ from ?_)
    refine (memLp_two_iff_integrable_sq_norm
      (hf.comp (continuous_id'.mul continuous_const)).aestronglyMeasurable).mpr ?_
    exact (autoMeasure_right (f := fun x => ‖f x‖ ^ 2) (hf.norm.pow 2).stronglyMeasurable
      (fun γ x => by rw [hr]) (fun t x => by rw [hs]) g).integrable_iff.mpr
        ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)

end OAI.NumberTheory.Langlands.SpectralConvention
