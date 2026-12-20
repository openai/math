module

public import OAI.NumberTheory.ShaAV.SF.Activation.Railing
public import OAI.NumberTheory.ShaFiniteness.Activation.Path

/- Modified from ShaFiniteness.Activation.Path; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Pas ParamV Stage Obj OAI.NumberTheory.HeckeWeil.AR Jets

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)

variable [t.Register] {f g : D.R}

variable {t}

variable [FlagTheory.{1}]

lemma Turn.nearV (h : t.Turn f) (k : t.Turn g) {u : ParamV}
    (e : Low D.n (tinyV u) (f-g)) {x : F t.Cut} (c : InCap (-C0 + -r0) C0 x) :
    dist (warp (t.act f) x) (warp (t.act g) x) ≤ 1 / u.P ^ (8*A) := by
  exact h.near k (u := u.big) e c

end Tape

namespace Arch.PreparedV

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitV D.arena}
    {W : WorkshopV D s} {M : Type} {l : LayoutV u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : PreparedV t m J W l N y z) {R R' : D.script.R}

variable (fine : u.P ^ (100*A) ≤ N) {swt : SwitchV D.arena M}

include fine

lemma step (h : Eligible D.n l.safe R) (h' : Eligible D.n l.safe R')
    (tx : TriV W R) (k : StepV W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (7*A) := by
  rcases k with ⟨i,axis,P,Q,a,b,e⟩ | ⟨Q,a,b,c,d,e,f⟩
  · rw [← gap_warp (t.act R'), warp_unwarp]
    refine (gap_le_d1 ..).trans ((d1_le ..).trans ?_)
    rw [t.rate_cut, Real.sqrt_one, one_mul]
    have s := t.turn_plain a.toPlain
    have q := t.turn_plain b.toPlain
    have j := t.turn_eligible (W.testO_eligible J l i (swt.β (some i)) axis)
    have r := t.turn_eligible h
    have near := (t.turn_eligible h').nearV (((s.mul j).mul q).mul r)
      e (p.padOffset_cap.unwarp (t.act R))
    rw [((s.mul j).mul q).warp_mul r, warp_unwarp, (s.mul j).warp_mul q, p.warp_side b,
      s.warp_mul j] at near
    have le := (dist_warp (t.act P) _ _).trans_le
      (p.test_pad i _ (swt.β_bound (some i)) axis)
    rw [p.warp_side a] at le
    exact (dist_triangle ..).trans ((add_le_add near le).trans (by money))
  · exact (p.step_overflow h h' tx a b c d e f).trans (by money only [fine])

/-- Path estimate on tape: one-way gap for the prepared flag plus
floor correction (max with the floor) plus probe offset. -/
lemma path (h : CloseV W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (2*A) := by
  obtain ⟨X,rfl,rfl,a,b⟩ := h.via
  let g (i) := unwarp (t.act (X i)) p.padOffset
  have k i (hi : i ≤ 2*u.dim*(u.cap+1)) : gap (g 0) (g i) ≤ i * (1 / u.P ^ (7*A)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (gap_triangle ..).trans (add_le_add (ih (by omega))
        (p.step fine (a _).1 (a _).1 (a _).2 (b _ (by omega))))
  exact (k _ le_rfl).trans (by money)

end Arch.PreparedV
end OAI.NumberTheory.ShaFiniteness
