module

public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.Solder.VaryMetric
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.Solder.Orientation

namespace OAI

/-!
Pointwise orientation lemmas for isometries and variations.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open Fredholm
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma IsGram.pos_transport {g h : Gram E} (hg : IsGram g) (hh : IsGram h) (o : LinearOrientation E) :
    LinearOrientation.Pos o o (g.transport h) :=
  LinearOrientation.pos_iff_det_pos.mpr (hg.det_transport_pos hh)

lemma Solder.orient_vary {X : Type*} [TopologicalSpace X] [Space X] [Model X E]
    {d : ℕ} (θ : Solder X (Rn d)) {g : Riemannian X} {x : X}
    (hθ : (θ x).IsInvertible) (hg : IsGram (g x)) :
    (θ.vary g).orient x = θ.orient x :=
  ((θ.vary g).orient_eq_iff ..).mpr
    ((θ.pos_orient hθ).comp (hg.pos_transport ((IsGram.std _).pull hθ.injective) _)).cmap_eq

lemma IsGram.exists_pos_iso_std [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] {g : Gram E} (hg : IsGram g)
    (o : LinearOrientation E) (p : LinearOrientation F) (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ A, IsGramIso g (Gram.std F) A ∧ LinearOrientation.Pos o p A := by
  obtain ⟨A, hA⟩ := hg.exists_iso (IsGram.std F) hd
  let p' := LinearOrientation.cmap A o
  have hA' : LinearOrientation.Pos o p' A := ⟨hA.isInvertible.bijective, rfl⟩
  by_cases he : p = p'
  · exact ⟨A, hA, he.symm ▸ hA'⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let B := (ℝ ∙ v)ᗮ.reflection
  let R := B.toContinuousLinearEquiv.toContinuousLinearMap
  have hdR : R.det = -1 := by
    refine ((ℝ ∙ v)ᗮ.det_reflection).trans ?_
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
  have hR : IsGramIso (Gram.std F) (Gram.std F) R :=
    ⟨ContinuousLinearMap.isInvertible_equiv, B.inner_map_map⟩
  refine ⟨_, hR.comp hA, LinearOrientation.Pos.comp ⟨hR.isInvertible.bijective, ?_⟩ hA'⟩
  have hneg : LinearOrientation.cmap R p' ≠ p' := by
    intro he
    have hp : LinearOrientation.Pos p' p' R := ⟨hR.isInvertible.bijective, he⟩
    rw [LinearOrientation.pos_iff_det_pos, hdR] at hp
    exact (neg_lt_zero.mpr zero_lt_one).not_gt hp
  have hflip (q : LinearOrientation F) (hq : q ≠ p') : (-1 : ℤˣ) • p' = q := by
    have h := sdiv_smul q p'
    rcases Int.units_eq_one_or (q /ₛ p') with hs | hs
    · rw [hs, one_smul] at h
      exact False.elim (hq h.symm)
    · rwa [hs] at h
  exact (hflip _ hneg).symm.trans (hflip _ he)

end Yamabe.Manifolds

end

end

end OAI
