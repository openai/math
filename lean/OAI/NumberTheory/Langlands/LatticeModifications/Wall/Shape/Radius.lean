module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MarkerPiece.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.Distance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


namespace Shape

/-- Alternative radius convention (all vertices, not just endpoints). -/
def VertexBound (S : Shape R) (x : S.poles A) (a : ℕ) : Prop :=
  ∀ i (j : ℕ), j ≤ (S.profile i).word.length →
    Within a ((x.1 i).val.v j) (latSpace.std R.p R.n R.E A)

set_option backward.isDefEq.respectTransparency.types false in
lemma radius (S : Shape R) (a : ℕ) :
    ∃ b, ∀ {A} (x : S.poles A),
      (S.VertexBound x a → S.PoleBound x a) ∧
      (S.PoleBound x a → S.VertexBound x b) := by
  obtain ⟨n,hn⟩ := (Set.finite_range (fun i => (S.profile i).word.length)).bddAbove
  refine ⟨n+(n+a),fun x => ⟨fun h i => ?_,fun h i j hj => ?_⟩⟩
  · change Within a (x.1 i).val.tgt _
    simpa using h i _ le_rfl
  · have e := hn (Set.mem_range_self i)
    exact (((x.1 i).val.within_v (fun _ _ _ => latSpace.Edge.near) j).symm.mono
      (le_trans hj e)).trans (((chain.near _).mono e).trans (h i))

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
