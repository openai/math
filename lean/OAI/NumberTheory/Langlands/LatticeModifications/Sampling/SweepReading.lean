module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audible
public import OAI.NumberTheory.Langlands.Hasse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Element
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Occlude

/-! # Reading the sampler hypothesis on sweeps -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O} {D : Setting R}
    {K : CFF.FunctionField R.k} {T : Finset K.Places}
    (b : BG X K T) (s : X.gd.Pixel) (sel : point b.gen.pt ⊥ ∈ s.set)

include sel

/-- Even after shifting to the actual label, the marked curve data
are all on a single bounded marker piece. -/
theorem sweep_piece (r : Reading D O) (j : R.JAll) (d : D.Stone)
    (he : MulOpposite.op j • d ∈ b.event r) :
    ∃ a, (r.piece s a d).Mem (j • b.main) ∧ ∀ w, (r.piece s a d).Mem (j • b.sat w) := by
  obtain ⟨a, pb⟩ := S.exists_poleBound (j • b.gen).badge.pole
  exact ⟨a, b.occlusion r s pb sel d he⟩

/-- Price is q times total order of any nonzero generic section of cut line. -/
theorem sweep_price {d : ℕ} (H : Hasse s d) :
    let x := b.song.pixel s sel
    ∀ v : H.L.sheaf.val.obj x.gen, v ≠ 0 →
      {w | x.order H.L w v ≠ 0}.Finite ∧
      price H.line b = H.q * (∑ᶠ w, x.order H.L w v : ℚ) := by
  intro x v hv
  refine ⟨x.order_finite H.L v, ?_⟩
  rw [price_eq _ _ sel, Hasse.line, map_smul, x.degreeR_of, x.deg_cls H.L hv, smul_eq_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
