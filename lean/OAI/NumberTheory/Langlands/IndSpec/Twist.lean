module

public import OAI.NumberTheory.Langlands.IndSpec.CompactAPI
public import OAI.NumberTheory.Langlands.HilbRepOps

import OAI.NumberTheory.Langlands.IndSpec.CompactIso

/-! # Twisting and conjugating induced representations -/

public section

namespace OAI.NumberTheory.Langlands.IndSpec

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalGroup G]
  (s : IndSpec G P M) [s.CompactSound] (τ : HilbRep M)

/-- Twisting commutes with induction, up to isometric equivalence. -/
lemma ind_twist (χ : G →ₜ* ℂˣ) (η : M →ₜ* ℂˣ) (h : ∀ p, χ (s.emb p) = η (s.proj p)) :
    ((s.ind τ).twist χ).IsIso (s.ind (τ.twist η)) := by
  let := s.compact
  let e : τ ≃ₗᵢ[ℂ] τ.twist η := LinearIsometryEquiv.refl _ _
  obtain ⟨E, hE, -⟩ := (s.compactModel τ).extend χ e (fun _ => rfl)
    (fun p v => by rw [h]; rfl) (s.compactModel (τ.twist η))
  exact ⟨E, fun g v => (map_smul E _ _).trans (hE g v)⟩

open InnerProductSpace
open scoped HilbRep

/-- Complex conjugation commutes with induction. -/
lemma ind_conj : (s.ind τ).conj.IsIso (s.ind τ.conj) := by
  let := s.compact
  let e := toDual ℂ τ
  obtain ⟨E, hE, -⟩ := (s.compactModel τ).extend 1 e Complex.conj_ofReal
    (fun p v => (one_smul ℂ _).trans (τ.conj_ρ (s.proj p) v).symm) (s.compactModel τ.conj)
  let e' := toDual ℂ (s.ind τ)
  refine ⟨e'.symm.trans E, fun g v => ?_⟩
  obtain ⟨w, rfl⟩ := e'.surjective v
  rw [HilbRep.conj_ρ]
  change E (e'.symm (e' _)) = (s.ind τ.conj).ρ g (E (e'.symm (e' w)))
  rw [e'.symm_apply_apply, e'.symm_apply_apply]
  simpa using hE g w

end OAI.NumberTheory.Langlands.IndSpec
