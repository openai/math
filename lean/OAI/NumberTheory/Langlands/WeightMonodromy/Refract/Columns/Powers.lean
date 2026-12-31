module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Defs

/-!
# Embeddings and powers of Frobenius
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

variable [PeriodRings] [PeriodRingFacts]
variable {i : G →* Gp p} (hi : IsOpen (Set.range i)) (Y : FRep E G) (σ : Emb i E)

local notation "k" => ℚ_[p]
local notation "K" => fixedUnram i

omit [PeriodRings] [PeriodRingFacts] in
lemma interpolate {ι V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {v : ι → Dual E V} (h : LinearIndependent E v) (f : ι → E) :
    ∃ x, ∀ a, v a x = f a := by
  obtain ⟨g, hg⟩ := ((Basis.span h).constr E f).exists_extend
  obtain ⟨x, rfl⟩ := (evalEquiv E V).surjective g
  refine ⟨x, fun a => ?_⟩
  have H := DFunLike.congr_fun hg (Basis.span h a)
  rw [Basis.constr_basis, Basis.span_apply] at H
  exact H

open TensorBase

include hi

private lemma cyclic :
    ∃ φ : K ≃ₐ[k] K,
      (∀ x, BCris.base i (φ x) = BCris.phi p (BCris.base i x)) ∧
      Nat.card (Subgroup.zpowers φ) = finrank k K := by
  have := fixedUnram.finite hi
  let b := BCris.base i
  let e := AlgEquiv.ofInjective b b.injective
  let g := (BCris.phi p).toAlgHom.comp b
  have hg x : g x ∈ b.range := (BCris.regular hi).const fun a =>
    (BCris.smul_phi (i a) _).trans (congrArg _ ((BCris.regular hi).fixed x a))
  let f := e.symm.toAlgHom.comp (g.codRestrict b.range hg)
  let φ := AlgEquiv.ofBijective f ⟨f.injective,
    LinearMap.injective_iff_surjective (f := f.toLinearMap) |>.mp f.injective⟩
  have h x : b (φ x) = g x := congrArg Subtype.val (e.apply_symm_apply ⟨_, hg x⟩)
  refine ⟨φ, h, ?_⟩
  have hf : IntermediateField.fixedField (Subgroup.zpowers φ) = ⊥ := by
    refine bot_unique fun x hx => ?_
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hφ := hx φ (Subgroup.mem_zpowers _)
    obtain ⟨y, hy⟩ := BCris.constants (BCris.base i x) ((h x).symm.trans (congrArg _ hφ)) (by
      rw [BCris.map_base, IsScalarTower.algebraMap_apply _ (BdRPlus p) _]
      exact ⟨_, rfl⟩)
    exact ⟨y, b.injective ((b.commutes y).trans hy)⟩
  rw [← IntermediateField.finrank_fixedField_eq_card, hf, IntermediateField.finrank_bot']

local notation "Evals" => LinearMap.pi fun τ : Emb i E => AlgHom.toLinearMap (evalAlg τ)

omit [PeriodRings] [PeriodRingFacts] in
private lemma eval_surj : Function.Surjective Evals := by
  have := fixedUnram.finite hi
  intro f
  suffices h : LinearIndependent E (fun τ : Emb i E =>
      ((evalAlg τ).toLinearMap : Dual E (E ⊗[k] K))) by
    obtain ⟨x, hx⟩ := interpolate h f
    exact ⟨x, funext hx⟩
  -- As in TensorBase.evalAlg_ext:
  have hi' : Function.Injective (evalAlg : Emb i E → _) := by
    intro σ τ h
    ext a
    simpa using DFunLike.congr_fun h (1 ⊗ₜ[k] a)
  exact (linearIndependent_algHom_toLinearMap ..).comp _ hi'

omit [PeriodRings] [PeriodRingFacts] in
private lemma orbit (τ : Emb i E) (φ : K ≃ₐ[k] K)
    (hc : Nat.card (Subgroup.zpowers φ) = finrank k K) :
    Function.Bijective Evals ∧ ∀ σ : Emb i E, ∃ n : ℕ, σ = τ.comp (φ ^ n).toAlgHom := by
  have := fixedUnram.finite hi
  let j (f : Subgroup.zpowers φ) := τ.comp f.val.toAlgHom
  have hj : Function.Injective j := by
    intro f g h
    exact Subtype.ext (AlgEquiv.ext fun x => τ.injective (DFunLike.congr_fun h x))
  have hs := eval_surj (E := E) hi
  have h : Nat.card (Emb i E) = Nat.card (Subgroup.zpowers φ) := by
    refine le_antisymm ?_ (Nat.card_le_card_of_injective j hj)
    rw [hc]
    simpa [Nat.card_eq_fintype_card] using LinearMap.finrank_le_finrank_of_surjective hs
  constructor
  · refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs, hs⟩
    simpa [Nat.card_eq_fintype_card] using (h.trans hc).symm
  · intro σ'
    obtain ⟨e⟩ := Finite.card_eq.mp h.symm
    obtain ⟨⟨f, hf⟩, rfl⟩ := (Finite.injective_iff_surjective_of_equiv e).mp hj σ'
    obtain ⟨n, rfl : φ ^ n = f⟩ := mem_powers_iff_mem_zpowers.mpr hf
    exact ⟨n, rfl⟩

include σ in
lemma factors : Function.Bijective Evals := by
  obtain ⟨φ, _, hc⟩ := cyclic hi
  exact (orbit hi σ φ hc).1

omit hi in
private lemma move (τ : Emb i E) (φ : K ≃ₐ[k] K)
    (h : ∀ x, BCris.base i (φ x) = BCris.phi p (BCris.base i x))
    (x : Y.dual.DCris i) :
    x ∈ D i Y (τ.comp φ.toAlgHom) ↔ F i Y x ∈ D i Y τ := by
  change (∀ a, PT.rmul k E Y.dual (BCris.base i a) x.val = τ (φ a) • x.val) ↔
    ∀ b, PT.rmul k E Y.dual (BCris.base i b) (PT.crisPhi p E Y.dual x.val) =
      τ b • PT.crisPhi p E Y.dual x.val
  conv_rhs => rw [φ.surjective.forall]
  refine forall_congr' fun a => ?_
  rw [h, ← (PT.crisPhi_bijective p E Y.dual).1.eq_iff, map_smul]
  exact eq_iff_iff.mp (congrArg (· = _) (PT.map_rmul LinearMap.id (BCris.phi p).toAlgHom _ _))

lemma powers : CanChoose i Y σ := by
  obtain ⟨φ, h, hc⟩ := cyclic hi
  have (τ : Emb i E) : ∃ n : ℕ, σ = τ.comp (φ ^ n).toAlgHom ∧ (τ = σ → n = 0) := by
    by_cases hτ : τ = σ
    · exact ⟨0, by rw [pow_zero, hτ]; ext; rfl, fun _ => rfl⟩
    · obtain ⟨n, hn⟩ := (orbit hi τ φ hc).2 σ
      exact ⟨n, hn, fun h => (hτ h).elim⟩
  choose n hn hn0 using this
  refine ⟨n, hn0 _ rfl, fun τ x => ?_, fun τ a => ⟨(φ ^ n τ) a, ?_, by rw [hn τ]; rfl⟩⟩
  · rw [hn τ, zpow_natCast]
    generalize n τ = m
    induction m generalizing x with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (move Y (τ.comp (φ ^ m).toAlgHom) φ h x).trans (ih _)
  · generalize n τ = m
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, ih]

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
