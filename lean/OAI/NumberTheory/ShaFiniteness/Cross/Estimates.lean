module

public import OAI.NumberTheory.ShaFiniteness.Cross.Reference
public import OAI.NumberTheory.ShaFiniteness.Cross.Readout
import OAI.NumberTheory.ShaFiniteness.Cross.Signal

/-!
# Estimates in the generic sweep
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Run
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

variable [BasicPriceTheory] (M : (S.slot s).obj.Cut)

theorem near : dist (r.flag M) (pushF (S.readout q d) R.price) ≤
    √d * (s.val.width + d) := by
  have hc : InCap (-r.T) 0 R.price := ⟨(anchor_mono (by linarith only [s.val.width_pos])).trans
    r.cap_price.1, r.cap_price.2⟩
  have cut_eq (a) :
      cut (pushF (S.readout q d) R.price) a = S.tape.read q d (S.tape.hn R.hist (-a)) := by
    rw [S.cut_push_readout q r.pos.le, FS.readout, R.cut_price]
  conv_rhs => enter [1,1]; rw [← r.tape_rate]
  refine (r.data M).dist_le (push_cap (S.grade_readout q r.pos.le).toPush hc)
    s.val.width_pos.le (fun i => ?_) (fun i => ?_)
  · rw [cut_eq, neg_sub]
    exact r.lower_output M i
  · rw [cut_eq, neg_neg]
    exact r.upper_output M i

theorem signal (hm : r.Ok M) {A : S.State} (hA : Lives S.cheapLattice A) (ha : len A = 0) :
    d * ((∑ v, v.weight * pair (R.Q v) A) + pair (indic M) (pushF (S.realize s) A)) ≤
      pair (r.flag M) (pushF (S.readout q d) A) := by
  refine R.signal_of_indic s r.pos.le M _ (r.mean M hm) (fun Z hZ => ?_) hA ha
  have hM : r.path.Stable M := hm.last ▸ hm.stable (.last _)
  have h := r.path.test M hM (r.output M)
    (fun i => r.path.out_mono i (r.le_slide M i.succ))
    (r.piece Z) (fun i => (r.comap_piece Z i).le)
    (S.readout q d Z) (r.digit_piece_le hZ.nice.small)
    (S.realize s Z) (r.ev_piece_le hZ.nice.toFine 0)
  rw [r.len_piece, r.toMesh.time_zero] at h
  have k := (sub_le_sub (S.tape.le_len_sec R.hist hZ.nice.small r.T) le_rfl).trans h
  rw [indic, (r.data M).pair_eq, (S.grade_readout q r.pos.le).len_eq]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left k r.pos.le))
  rw [show len Z = len (Z : S.tape.Cut) from rfl]
  exact le_of_eq (by ring)

end OAI.NumberTheory.ShaFiniteness.Cross.Run
