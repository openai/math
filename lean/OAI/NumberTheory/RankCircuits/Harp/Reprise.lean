/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open EC Igneous

namespace Igneous.Rack

variable {E : Env} {r : Rack} {j : Job E}

/-- Frequency push. -/
def fetch (m : r.Paint) (p : r.Registry j) : r.Registry j :=
  fun a => ∑ k, m.mat.val a.2 k • p (a.1, k)

theorem fetch_pitch (m : r.Paint) (p z : r.Registry j) :
    r.pitch j (fetch m p) z = r.pitch j p (tug m z) := by
  simp only [pitch,Bichar.pi_apply]
  conv_lhs => rw [Fintype.prod_prod_type]
  conv_rhs => rw [Fintype.prod_prod_type]
  simp only [fetch,tug_apply,
    Bichar.sum_left,Bichar.sum_right,Bichar.zsmul_left,Bichar.zsmul_right]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_comm

def moveTone (s : r.Move) (p : r.ToneSpace j) : r.ToneSpace j :=
  (s.perm p.1, fetch (s.paint p.1) p.2)

def pullCols (s : r.Move) (v : r.Cols) : r.Cols :=
  fun b => (s.paint b).mat.val.transpose.mulVec (v (s.perm b))

theorem oneRow_moveTone (s : r.Move) (a : r.Row) (v : r.Cols) (p : r.ToneSpace j) :
    oneRow a v (moveTone s p) = oneRow a (pullCols s v) p := by
  simp only [oneRow_apply,moveTone,fetch,pullCols,Matrix.mulVec,dotProduct,
    Matrix.transpose_apply,Finset.sum_smul,Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem play_reprise (s : r.Move) (u : r.Line j) (a b : r.Actor j) :
    play (u ∘ moveTone s) a b = play u (moveActor j s a) (moveActor j s b) := by
  classical
  let := Classical.typeDecidableEq (r.Actor j)
  rw [play_eq,play_eq]
  refine Spectral.Shift.compare (r.pitch_perfect j) (r.pitch_perfect j)
    (fetch (s.paint a.1)) (tug (s.paint a.1)) (fetch_pitch _) (fun _ => rfl) ?_
  intro z
  refine (strum_eq a b (moveStroke s (fun _ => z))).trans ?_
  change _ ↔ moveActor j s a = (actorShift (fun _ => z) * moveActor j s) b
  rw [← moveActor_shift,Equiv.Perm.mul_apply,EmbeddingLike.apply_eq_iff_eq]

end Igneous.Rack

open NSA Square

theorem Square.NF.pm_transport {k : NF} {I : Obj.{0}} [HFinite I]
    (f : HPerm I) (A B : k.mat I I) (h : ∀ i j, A i j = B (f i) (f j)) :
    k.pm f * A = B * k.pm f := by
  have e (i j) : (k.pm f * A) (f i) j = (B * k.pm f) (f i) j := by
    rw [NF.pm_mul_apply,NF.mul_pm_apply,h]
  standardize with e
  ext i j
  obtain ⟨_,rfl⟩ := f.surjective i
  exact e ..

namespace Harp

variable {E : Env}

@[internal] def moveTone (s : Move) (p : ToneSpace E) : ToneSpace E := ★(Rack.moveTone s p)

@[internal] def pullCols (s : Move) (v : Cols) : Cols := ★(Rack.pullCols s v)

theorem moveTone_tile (s : Move) (p : ToneSpace E) :
    ifst (moveTone s p) = moveTile s (ifst p) := by standardize; rfl

theorem pullCols_apply (s : Move) (v : Cols) (b : Tile) :
    pullCols s v b = hmvec (htrans (hm (moveMat s b))) (v (moveTile s b)) := by
  standardize; rfl

theorem oneRow_moveTone (s : Move) (a : Row) (v : Cols) (p : ToneSpace E) :
    oneRow E a v (moveTone s p) = oneRow E a (pullCols s v) p := by
  standardize; exact Rack.oneRow_moveTone ..

@[internal] def reprise (s : Move) (u : Line E) : Line E :=
  opack fun p => u (moveTone s p)

theorem reprise_apply (s : Move) (u : Line E) (p) :
    reprise s u p = u (moveTone s p) := by standardize; rfl

theorem Ringing.reprise {u : Line E} (h : Ringing u) (s : Move) : Ringing (reprise s u) :=
  fun _ => by rw [reprise_apply]; exact h _

theorem play_reprise (s : Move) (u : Line E) :
    (field E).pm (moveActor E s) * play (reprise s u) =
      play u * (field E).pm (moveActor E s) := by
  apply NF.pm_transport
  intro i j; standardize; exact Rack.play_reprise ..

end Harp
end OAI.NumberTheory.RankCircuits
