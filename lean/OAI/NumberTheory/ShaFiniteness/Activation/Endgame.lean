module

public import OAI.NumberTheory.ShaFiniteness.Activation.Path

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch.Seed

open OAI.NumberTheory.RankCircuits EC Pas Param OAI.NumberTheory.HeckeWeil.AR Jets

variable [FlagTheory.{1}] {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKit D.arena}
    {W : Workshop D s} {M : Type} {l : Layout u M} {y : F t.Cut}

variable (p : Seed t m J W l y)

include p

omit [t.Valid] in
lemma warp_pool {P : D.script.R} (h : Plain D.n W.pool P) : warp (t.act P) y = y :=
  warp_eq fun r => ((p.fresh_Y r).sub hpFst) h.rat h.pure h.onPort

lemma endpoint (hm : t.Calibrated m) {swt : Switch D.arena M}
    {σ w} {X : D.script.R} (h : Endpoint W J l swt σ w X)
    {G} (hG : G = perm D l σ * l.shift (fun m => -(∑ i, swt.β i m • w i))) :
    dist (unwarp (t.act X) (clip y (-C0) C0)) (warp (t.act (Op.gate G)) (clip y (-C0) C0))
      ≤ fog u + 1 / u.P ^ (8*A) := by
  let T := W.testF J l (swt.β none) (w none)
  let g := l.shift (fun m => swt.β none m • w none)
  have tg := t.turn_gate g⁻¹
  have tt : t.Turn T := t.turn_eligible (W.testF_eligible ..)
  obtain ⟨P,Q,a,b,e⟩ := h.approx
  have gi : l.shift (fun m => -(swt.β none m • w none)) = g⁻¹ :=
    l.shift_neg (fun m => swt.β none m • w none)
  rw [gi, mul_assoc X, ← Op.gate_mul, ← hG] at e
  have tp := t.turn_plain a
  have tq := t.turn_plain b
  have tx := t.turn_eligible h.eligible
  have tk := tp.mul (tg.mul tt)
  rw [← dist_warp (t.act X), warp_unwarp, ← tx.warp_mul (t.turn_gate G)]
  have c : InCap (-C0 + -r0) C0 (clip y (-C0) C0) :=
    (inCap_clip y (by money : -C0 ≤ C0)).mono (by money) le_rfl
  refine (dist_triangle ..).trans (add_le_add ?_ ((dist_comm ..).trans_le
    ((tx.mul (t.turn_gate G)).near (tk.mul tq) e c)))
  rw [warp_clip, dist_comm]
  refine (dist_clip_le ..).trans ?_
  rw [tk.warp_mul tq, p.warp_pool b, tp.warp_mul (tg.mul tt)]
  have le : dist (warp (t.act T) y) (warp (t.act (Op.gate g)) y) ≤ fog u := by
    rw [← hm.act]
    exact p.testF _ (swt.β_bound none) _
  rw [← dist_warp (t.act (Op.gate g⁻¹)), ← tg.warp_mul (t.turn_gate g),
    ← tg.warp_mul tt, ← Op.gate_mul, inv_mul_cancel, Op.gate_one, t.act_one, warp_one,
    ← dist_warp (t.act P), p.warp_pool a] at le
  exact le

end OAI.NumberTheory.ShaFiniteness.Arch.Seed
