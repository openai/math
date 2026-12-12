module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Reindexing flags

RealizedByMono (with minor edits) from FlagInterpolation.Motor; same credits,
manuscripts and comparisons as there.
Compare also the earlier special case LocalEstimates.BlockMatrices.Spines
`push_reindex`, now invoking this.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {R : Type*} [Field R] {F : Tape R I} {G : Tape R J} {e : I ≃ J}

def ReindexesFlags (e : I ≃ J) (F : Tape R I) (G : Tape R J) :=
  ∀ p v, v ∈ F p ↔ v ∘ e.symm ∈ G p

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma spells_std (e : I ≃ J) (d : I → ℤ) :
    ReindexesFlags e (std (R := R) d) (std (d ∘ e.symm)) :=
  fun _ _ => by rw [mem_std, mem_std, e.forall_congr_left]; rfl

omit [DecidableEq I] [DecidableEq J] in
lemma ReindexesFlags.push (h : ReindexesFlags e F G) (A : Matrix I I R) :
    ReindexesFlags e (push A F) (push (Matrix.reindex e e A) G) := by
  intro p v
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_, (h _ x).mp hx, ?_⟩
    rw [mulVecLin_apply, reindex_apply, submatrix_mulVec_equiv]
    simp [Function.comp_assoc]
  · rintro ⟨x,hx,hv⟩
    rw [mulVecLin_apply, reindex_apply, submatrix_mulVec_equiv] at hv
    refine ⟨x ∘ e, (h _ _).mpr ?_, ?_⟩
    · rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]; exact hx
    exact Function.Surjective.injective_comp_right e.symm.surjective hv

lemma ReindexesFlags.shows (h : ReindexesFlags e F G) {A d} (a : Shows F d A) :
    Shows G (d ∘ e.symm) (Matrix.reindex e e A) := by
  refine ⟨a.unit.map (Matrix.reindexAlgEquiv R R e), ?_⟩
  have u := (spells_std e d).push A
  rw [a.eq] at u
  ext p v
  simpa [Function.comp_assoc] using (u p (v ∘ e)).symm.trans (h p _)

omit [DecidableEq I] [DecidableEq J] in
lemma ReindexesFlags.fits (h : ReindexesFlags e F G) {N} (f : Fits N F) : Fits N G := by
  classical
  obtain ⟨d,A,a⟩ := exists_shows f.finite
  exact (h.shows a).fits_iff.mpr fun i => a.fits_iff.mp f (e.symm i)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
