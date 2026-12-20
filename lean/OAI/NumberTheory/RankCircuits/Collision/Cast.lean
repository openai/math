/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Quiet
public import OAI.NumberTheory.RankCircuits.Collision.Dark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


variable {G g f : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

/-- X is a small nudge of T', where T' agrees with T.
Quantize to obtain cutwise stability and literal proximity to T. -/
lemma castVote (fg : f < g) (gg : g ≤ G) (dim : f.Mod V.dim)
    {T T' X : V.Flag} {r : ℝˢ} (n : X.Nudged T' r) (d : Dark g T' T)
    (p : 0 ≤ r) (m : G.Mod r) :
    ∃ Y : V.Flag, Y.Nudged T (g.v⁻¹ + r) ∧ Dark f Y X ∧
      ∀ i, Hears g X i X → ∀ t, f.Tiny ((i.image (Y.cut t)).leak (Y.cut t)) := by
  let B := (X ⊔ T.shift (-r)) ⊓ T.shift r
  have b : B.Nudged T r :=
    .of_bracket (mk := m) (le_inf le_sup_right (Flag.shift_mono le_rfl (by trop))) inf_le_right
  have w : Dark g B X := by
    have i := ((Dark.refl X).sup (d.symm.shift (-r) m.neg)).inf (d.symm.shift r m)
    rwa [sup_eq_left.mpr (n.symm.shift_le m), inf_eq_left.mpr (n.le_shift m)] at i
  obtain ⟨Y,y,h⟩ := exists_quiet fg gg dim B
  refine ⟨Y, y.trans b, (Dark.nudged y (by trop) dim).trans (w.weak fg.le),
    fun i e => h i (w.left (w.right e))⟩

end OAI.NumberTheory.RankCircuits.Collision
