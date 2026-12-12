module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Frames
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
import OAI.NumberTheory.Transcendence.MixedTate.AV.XCellBetti

/-! # Dimensions of H¹ and F¹ -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence

namespace Cell

open Geo

variable {k : Type} [Field k] [Mixed]
    (X : SchFT k) [Smooth X.π] [IsProjective X.π] (s : k →+* ℂ)

lemma compl_F_one : IsCompl ((single X).F s 1 1) ((single X).barF s 1 1) := by
  have h := (single X).isOpposed s 1
  have h₁ := h.disjoint 1 1 1 rfl
  have h₂ := h.spanning 1 1 1 rfl
  rw [projective_W_bot s ℂ X (i := 1) (w := 1-1) (by decide),
    projective_W_top s ℂ X (i := 1) le_rfl] at h₁ h₂
  simp only [top_inf_eq, bot_sup_eq] at h₁ h₂
  exact ⟨disjoint_iff_inf_le.mpr h₁, codisjoint_iff_le_sup.mpr h₂⟩

omit [Mixed] in
lemma finrank_barF (Y : Cell (SchFT k)) (i p) :
    finrank ℂ (Y.barF s i p) = finrank ℂ (Y.F s i p) := by
  let f : Y.F s i p →ₗ⋆[ℂ] Y.barF s i p := (Y.barB s i).restrict (by
    intro x hx; rwa [mem_barF, barB_barB])
  refine (IsBC.of_bijective f (fun x => ⟨star x,star_star x⟩) ⟨?_,?_⟩).finrank_eq
  · intro x y e
    exact Subtype.ext ((Y.barB_barB s i x.val).symm.trans
      ((congrArg (fun z => Y.barB s i z.val) e).trans (Y.barB_barB ..)))
  · intro y
    exact ⟨⟨_,y.prop⟩, Subtype.ext (Y.barB_barB ..)⟩

lemma twice_finrank_F_one :
    2 * finrank ℂ ((single X).F s 1 1) = finrank ℂ ((single X).HB (Sp.pt s) ℂ 1) := by
  have h := compl_F_one X s
  have e := ((single X).F s 1 1).finrank_sup_add_finrank_inf_eq ((single X).barF s 1 1)
  rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    finrank_barF, ← two_mul] at e
  exact e.symm

end Cell

namespace AGp.AbVar
open Cell

variable [ExpTheory] {k : Type} [Field k] {A : AGp (Sp k)} (h : A.AbVar)
    (s : k →+* ℂ)

include h

lemma finrank_HB_one :
    finrank ℚ ((single A.alg).HB (Sp.pt s) ℚ 1) = 2 * A.dim := by
  obtain ⟨m,-⟩ := h.exists_mark_dim (Sp.pt s)
  have := h.connected (Sp.pt s)
  rw [finrank_eq_card_basis m.betti, Fintype.card_fin]

lemma card_cohFrames {n : Type} [Fintype n] (r : (single A.alg).Frames s 1 n) :
    Fintype.card n = 2 * A.dim := by
  rw [← finrank_eq_card_basis r.b, h.finrank_HB_one]

lemma finrank_F_one [Geo.Mixed] : finrank ℂ ((single A.alg).F s 1 1) = A.dim := by
  obtain ⟨m,-⟩ := h.exists_mark_dim (Sp.pt s)
  have := h.connected (Sp.pt s)
  have := h.smooth
  have := h.projective
  refine mul_left_cancel₀ (a := (2:ℕ)) (by decide) ?_
  rw [twice_finrank_F_one, finrank_eq_card_basis
    ((single A.alg).castBasis (Sp.pt s) 1 ℚ ℂ m.betti), Fintype.card_fin]

end AGp.AbVar
end OAI.NumberTheory.Transcendence
