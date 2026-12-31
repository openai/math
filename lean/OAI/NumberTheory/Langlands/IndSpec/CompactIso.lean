module

public import OAI.NumberTheory.Langlands.IndSpec.CompactAPI

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Isometries of compact models

An isometric (possibly conjugate-linear, possibly twisted) intertwiner
of inducing data yields such an intertwiner in any compact models.
-/

open MeasureTheory

public section

namespace OAI.NumberTheory.Langlands.IndSpec

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] {s : IndSpec G P M}
  {τ τ' : HilbRep M} {π π' : HilbRep G}
  {j : s.sections τ →ₗ[ℂ] π} {j' : s.sections τ' →ₗ[ℂ] π'}

namespace CompactModel

variable (h : s.CompactModel τ π j)

include h

lemma shift [ContinuousMul G] (g : G) (f : s.sections τ) :
    j (s.shift τ g f) = π.ρ g (j f) :=
  (h.action g f _ fun _ => rfl).symm

lemma norm_eq (f : s.sections τ) :
    ‖j f‖ = √(s.kMean (fun x => (‖f.val x‖ : ℂ) ^ 2)).re := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h.inner_eq]
  simp_rw [inner_self_eq_norm_sq_to_K]
  rfl

variable [IsTopologicalGroup G] [CompactSpace s.K]

lemma norm_eq_of_pointwise (h' : s.CompactModel τ' π' j')
    (f f') (hn : ∀ k : s.K, ‖f.val k‖ = ‖f'.val k‖) : ‖j f‖ = ‖j' f'‖ := by
  let := borel s.K
  let : BorelSpace s.K := ⟨rfl⟩
  rw [h.norm_eq, h'.norm_eq, kMean_eq, kMean_eq]
  simp_rw [hn]

end CompactModel

lemma norm_char_eq_one (χ : G →ₜ* ℂˣ) (K : Subgroup G) [CompactSpace K] (k : K) :
    ‖(χ k : ℂ)‖ = 1 := by
  have hc : Continuous (fun k : K => ‖(χ k : ℂ)‖) :=
    (Units.continuous_val.comp (χ.continuous.comp continuous_subtype_val)).norm
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have le (y : K) : ‖(χ y : ℂ)‖ ≤ 1 := by
    have h := hx (Set.mem_univ (x * y))
    change ‖(χ ↑(x * y) : ℂ)‖ ≤ _ at h
    rw [Subgroup.coe_mul, map_mul, Units.val_mul, norm_mul] at h
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (norm_pos_iff.2 (χ x).ne_zero)
  refine (le k).antisymm ?_
  simpa [← norm_mul] using (mul_le_mul_of_nonneg_left (le k⁻¹) (norm_nonneg (χ k : ℂ)))

section Semilinear

variable {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  (χ : G →ₜ* ℂˣ) (e : τ ≃ₛₗᵢ[σ] τ')
  (hσ : ∀ x : ℝ, σ x = x)
  (he : ∀ p v, (χ (s.emb p) : ℂ) • e (τ.ρ (s.proj p) v) =
    τ'.ρ (s.proj p) (e v))

include hσ he

private lemma section_equiv :
    ∃ S : s.sections τ ≃ₛₗ[σ] s.sections τ',
      ∀ f x, (S f).val x = (χ x : ℂ) • e (f.val x) := by
  let T (x : G) (v : τ) : τ' := (χ x : ℂ) • e v
  have hi (x : G) : Function.Injective (T x) := fun _ _ h =>
    e.injective (smul_right_injective _ (χ x).ne_zero h)
  have hT (p : P) (x : G) (v : τ) :
      T (s.emb p * x) ((s.half p : ℂ) • τ.ρ (s.proj p) v) =
        (s.half p : ℂ) • τ'.ρ (s.proj p) (T x v) := by
    unfold T
    rw [map_mul, Units.val_mul, map_smulₛₗ, hσ, map_smul, smul_comm,
      mul_comm, mul_smul, he]
  let Ti (x : G) (w : τ') : τ := e.symm ((χ x : ℂ)⁻¹ • w)
  have hTi x w : T x (Ti x w) = w := by
    unfold T Ti
    rw [e.apply_symm_apply, smul_inv_smul₀ (χ x).ne_zero]
  have cχ := Units.continuous_val.comp χ.continuous
  refine ⟨{
    toFun := fun f => ⟨fun x => T x (f.val x),
      cχ.smul (e.continuous.comp f.property.1), fun p x => by
        dsimp only
        rw [f.property.2, hT]⟩
    invFun := fun g => ⟨fun x => Ti x (g.val x),
      e.symm.continuous.comp ((cχ.inv₀ (fun x => (χ x).ne_zero)).smul g.property.1),
      fun p x => hi _ (by dsimp only; rw [hT, hTi, hTi, g.property.2])⟩
    map_add' := ?_
    map_smul' := ?_
    left_inv := fun f => Subtype.ext (funext (fun x => hi x (hTi _ _)))
    right_inv := fun g => Subtype.ext (funext (fun x => hTi x _))
  }, fun _ _ => rfl⟩
  · intro f g
    exact Subtype.ext (funext fun x => by
      change T x (f.val x + g.val x) = _
      unfold T
      rw [map_add, smul_add]
      rfl)
  · intro z f
    exact Subtype.ext (funext fun x => by
      change T x (z • f.val x) = σ z • T x (f.val x)
      unfold T
      rw [map_smulₛₗ, smul_comm])

/-- Extend a twisted semilinear isometry to the induced representations. -/
theorem CompactModel.extend [IsTopologicalGroup G] [CompactSpace s.K]
    (h : s.CompactModel τ π j) (h' : s.CompactModel τ' π' j') :
    ∃ E : π ≃ₛₗᵢ[σ] π',
      (∀ g v, (χ g : ℂ) • E (π.ρ g v) = π'.ρ g (E v)) ∧
      ∀ f, ∃ f', E (j f) = j' f' ∧ ∀ x, f'.val x = (χ x : ℂ) • e (f.val x) := by
  obtain ⟨S, hS⟩ := section_equiv χ e hσ he
  have hn f : ‖j' (S f)‖ = ‖j f‖ := h'.norm_eq_of_pointwise h _ _ fun k => by
    rw [hS, norm_smul, e.norm_map, norm_char_eq_one χ _ k, one_mul]
  let E := S.extendOfIsometry j j' h.dense h'.dense hn
  have hE f : E (j f) = j' (S f) := S.extendOfIsometry_eq ..
  refine ⟨E, fun g v => ?_, fun f => ⟨_, hE f, hS f⟩⟩
  refine h.dense.induction_on v (isClosed_eq
    (continuous_const.smul (E.continuous.comp (π.ρ g).continuous))
    ((π'.ρ g).continuous.comp E.continuous)) fun f => ?_
  rw [← h.shift, hE, hE, ← h'.shift, ← map_smul]
  exact congrArg j' (Subtype.ext (funext fun x => by
    change (χ g : ℂ) • (S _).val x = _
    rw [shift_apply, hS, hS, shift_apply, map_mul, Units.val_mul, mul_comm, mul_smul]))

end Semilinear

/-- Isometric equivalence descends to any compact models. -/
lemma CompactModel.isIso [IsTopologicalGroup G] [CompactSpace s.K]
    (h : s.CompactModel τ π j) (h' : s.CompactModel τ' π' j')
    (hτ : τ.IsIso τ') : π.IsIso π' := by
  obtain ⟨e, he⟩ := hτ
  obtain ⟨E, hE, -⟩ := h.extend 1 e (fun _ => rfl) (fun p v => by simpa using he _ _) h'
  exact ⟨E, fun g v => by simpa using hE g v⟩

end OAI.NumberTheory.Langlands.IndSpec
