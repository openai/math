module

public import OAI.NumberTheory.ShaFiniteness.Activation.Railing
import OAI.NumberTheory.ShaFiniteness.Activation.Perturb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Pas Param Stage Obj OAI.NumberTheory.HeckeWeil.AR Jets

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)

structure Turn (f : D.R) : Prop where
  rat : f.Rat D.n
  bij : Function.Bijective (t.act f)

variable [t.Register] {f g : D.R}

lemma turn_eligible {safe} (h : Eligible D.n safe f) : t.Turn f := ⟨h.rat, h.act t⟩

lemma turn_gate (a) : t.Turn (Op.gate a) := ⟨Op.rat_gate _, t.act_gate_bijective _⟩

lemma turn_plain {A : NSA.Obj.{0}} {p : HP D.S A} (h : Plain D.n p f) : t.Turn f :=
  ⟨h.rat, t.specRank.bijective h.rat h.pure h.unit⟩

lemma low {ε} (h : Low D.n ε f) : len (t.act f).range ≤ ε := by
  obtain ⟨L,F,R,a,b,c,d,k,rfl⟩ := h
  rw [t.act_mul (a.mul b) c, t.act_mul a b, ← Hom.map_top, Hom.mul_map, Hom.mul_map]
  refine (Hom.len_map_le ..).trans ((len_mono (Hom.map_le_range ..)).trans ?_)
  rwa [t.len_act_range b d]

variable {t}

lemma Turn.mul (h : t.Turn f) (k : t.Turn g) : t.Turn (f*g) :=
  ⟨h.rat.mul k.rat, by rw [t.act_mul h.rat k.rat]; exact h.bij.comp k.bij⟩

variable [FlagTheory.{1}]

lemma Turn.warp_mul (h : t.Turn f) (k : t.Turn g) (x : F t.Cut) :
    warp (t.act (f*g)) x = warp (t.act f) (warp (t.act g) x) := by
  rw [t.act_mul h.rat k.rat, OAI.NumberTheory.ShaFiniteness.warp_mul h.bij k.bij]

lemma Turn.near (h : t.Turn f) (k : t.Turn g) {u : Param}
    (e : Low D.n (tiny u) (f-g)) {x : F t.Cut} (c : InCap (-C0 + -r0) C0 x) :
    dist (warp (t.act f) x) (warp (t.act g) x) ≤ 1 / u.P ^ (8*A) := by
  apply le_of_sq_le_sq _ (by money)
  refine (dist_sq_warp_le_rank (by money) c h.bij k.bij).trans ?_
  rw [← t.act_sub h.rat k.rat]
  exact (mul_le_mul_of_nonneg_left (t.low e) (by positivity)).trans (by money)

end Tape


namespace Arch.Prepared

variable [FlagTheory.{1}] {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKit D.arena}
    {W : Workshop D s} {M : Type} {l : Layout u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : Prepared t m J W l N y z) {R R' : D.script.R}


variable (fine : u.P ^ (100*A) ≤ N) {swt : Switch D.arena M}

include fine

lemma step (h : Eligible D.n l.safe R) (h' : Eligible D.n l.safe R')
    (tx : Tri W R) (k : Step W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (7*A) := by
  rcases k with ⟨i,P,Q,a,b,e⟩ | ⟨Q,a,b,c,d,e,f⟩
  · rw [← gap_warp (t.act R'), warp_unwarp]
    refine (gap_le_d1 ..).trans ((d1_le ..).trans ?_)
    rw [t.rate_cut, Real.sqrt_one, one_mul]
    have s := t.turn_plain a.toPlain
    have q := t.turn_plain b.toPlain
    have j := t.turn_eligible (W.testO_eligible J l i (swt.β (some i)))
    have r := t.turn_eligible h
    have near := (t.turn_eligible h').near (((s.mul j).mul q).mul r)
      e (p.padOffset_cap.unwarp (t.act R))
    rw [((s.mul j).mul q).warp_mul r, warp_unwarp, (s.mul j).warp_mul q, p.warp_side b,
      s.warp_mul j] at near
    have le := (dist_warp (t.act P) _ _).trans_le
      (p.test_pad i _ (swt.β_bound (some i)))
    rw [p.warp_side a] at le
    exact (dist_triangle ..).trans ((add_le_add near le).trans (by money))
  · exact (p.step_overflow h h' tx a b c d e f).trans (by money only [fine])


lemma path (h : Close W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (2*A) := by
  obtain ⟨X,rfl,rfl,a,b⟩ := h.via
  let g (i) := unwarp (t.act (X i)) p.padOffset
  have k i (hi : i ≤ u.cap + 1) : gap (g 0) (g i) ≤ i * (1 / u.P ^ (7*A)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (gap_triangle ..).trans (add_le_add (ih (by omega))
        (p.step fine (a _).1 (a _).1 (a _).2 (b _ (by omega))))
  exact (k _ le_rfl).trans (by money)

end Arch.Prepared
end OAI.NumberTheory.ShaFiniteness
