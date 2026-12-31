module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren

/-!
# Branch key at the gauge that names a selected piece
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

theorem Eon.Valid.Named.key {R : Roster} {S : Shape R}
    {A : R.Alg} [PerfectRing A R.p]
    {q : Eon} {a : ℕ} {h : q.Valid S a} {i : R.I}
    {b : Badge S A} {z : h.piece i A} (named : h.Named i b z) :
    z.1.1.1.1.1.2.2 =
      isoJet.ofGauge q.t (latSpace.std R.p R.n R.E A) (ghostGauge.rat (b.g i))⁻¹ := by
  have full := (uBranch.full_witness (b.mark i).ticket).key
  rw [Shape.Mark.marker_ticket] at full
  rw [← named.slot]
  exact (congrArg (isoJet.lower (show (q.t : ℕ∞) ≤ ⊤ from le_top)).app full).trans
    (isoJet.lower_ofGauge ..)

/-- A branch over a given atlas point is determined by marked result and key. -/
theorem Eon.Valid.piece_key_ext {R : Roster} {S : Shape R}
    {q : Eon} {a : ℕ} {h : q.Valid S a} {i : R.I} {A : R.Alg}
    {z w : h.piece i A} (low : z.1.2 = w.1.2)
    (pole : z.1.1.1.2.1 = w.1.1.1.2.1)
    (key : z.1.1.1.1.1.2.2 = w.1.1.1.1.1.2.2) : z = w := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ key))) (Subtype.ext pole))) low)
  · exact z.2.trans ((congrArg (h.path i).app low).trans w.2.symm)
  · exact z.1.1.2.trans (pole.trans w.1.1.2.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
