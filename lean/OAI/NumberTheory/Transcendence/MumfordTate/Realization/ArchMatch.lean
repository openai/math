module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HConjugate
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory

/-! # Matched conjugation on cells -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell.Frames

open Groups MumfordTate

/-- With common de Rham frame and conjugate embeddings of the
field of geometry, the systems are matched conjugates. -/
theorem hsys_conjugate [ArchTheory] {k : Type} [Field k] {s t : k →+* ℂ}
    {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : X.Frames s i n) (r' : X.Frames t i n)
    (hs : LandsIn s qbar)
    {σ : GalC} (h : σ.toRingHom.comp s = t) (hd : r.d = r'.d) :
    HConjugate σ r.hsys r'.hsys := by
  have : CharZero k := s.charZero
  have : Algebra.IsAlgebraic ℚ k := hs.isAlgebraic
  have ht : LandsIn t qbar := .qbar_of_alg
  obtain ⟨Y,f,hf⟩ := ForgetToQ.exists_surj X
  obtain ⟨m,⟨a⟩⟩ := Y.exists_frames (algebraMap ℚ ℂ) i
  have ha : HConjugate σ ((archRule qbar).obj a) ((archRule qbar).obj a) :=
    .base _ ((archRule ⊥).geometric_rat a)
  let H := archRule_natural qbar
  refine ha.epi (H.along hs f (Subsingleton.elim ..) a r)
    (H.along ht f (Subsingleton.elim ..) a r') ?_ ?_
  · rw [FrameRule.dR_along, FrameRule.dR_along, ← hd, ← h]
    rfl
  · exact (LinearMap.surjective_toMatrixOver_mulVec ..).mpr (hf _ _ _ _)

end OAI.NumberTheory.Transcendence.Cell.Frames
