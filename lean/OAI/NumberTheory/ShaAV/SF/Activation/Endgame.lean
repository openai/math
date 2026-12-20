module

public import OAI.NumberTheory.ShaAV.SF.Activation.Path

/- Modified from ShaFiniteness.Activation.Endgame; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch.SeedV

open OAI.NumberTheory.RankCircuits EC Pas ParamV OAI.NumberTheory.HeckeWeil.AR Jets

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitV D.arena}
    {W : WorkshopV D s} {M : Type} {l : LayoutV u M} {y : F t.Cut}

variable (p : SeedV t m J W l y)

include p

omit [t.Valid] in
lemma warp_pool {P : D.script.R} (h : Plain D.n W.pool P) : warp (t.act P) y = y :=
  warp_eq fun r => ((p.fresh_Y r).sub hpFst) h.rat h.pure h.onPort

lemma endpoint (hm : t.Calibrated m) {swt : SwitchV D.arena M}
    {σ w} {X : D.script.R} (h : EndpointV W J l swt σ w X)
    {G} (hG : G = permV D l σ * l.shift (fun m => -(∑ i, swt.β i m • w i))) :
    dist (unwarp (t.act X) (clip y (-C0) C0)) (warp (t.act (Op.gate G)) (clip y (-C0) C0))
      ≤ fogV u + 1 / u.P ^ (8*A) := by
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
    ((tx.mul (t.turn_gate G)).nearV (tk.mul tq) e c)))
  rw [warp_clip, dist_comm]
  refine (dist_clip_le ..).trans ?_
  rw [tk.warp_mul tq, p.warp_pool b, tp.warp_mul (tg.mul tt)]
  have le : dist (warp (t.act T) y) (warp (t.act (Op.gate g)) y) ≤ fogV u := by
    rw [← hm.act]
    exact p.testF _ (swt.β_bound none) _
  rw [← dist_warp (t.act (Op.gate g⁻¹)), ← tg.warp_mul (t.turn_gate g),
    ← tg.warp_mul tt, ← Op.gate_mul, inv_mul_cancel, Op.gate_one, t.act_one, warp_one,
    ← dist_warp (t.act P), p.warp_pool a] at le
  exact le

/-- Dummy endpoint: after conjugating by the dummy gate, the shift
acts off the bits used by the recipe for y. -/
lemma endpoint_dummy (hm : t.Calibrated m) (f) :
    unwarp (t.act (Op.gate l.dummyGate)) (clip y (-C0) C0) =
    warp (t.act (Op.gate (l.shift f * l.dummyGate))) (clip y (-C0) C0) := by
  apply (isometry_warp (t.act (Op.gate l.dummyGate))).injective
  have e : l.dummyGate * (l.shift f * l.dummyGate) = l.spare.shift f := by
    rw [l.shift_dummyGate]
    nth_rw 1 [← l.inv_dummyGate]
    exact inv_mul_cancel_left ..
  rw [warp_unwarp, ← (t.turn_gate _).warp_mul (t.turn_gate _),
    ← Op.gate_mul, e, warp_clip]
  have h : warp (t.act (Op.gate (l.spare.shift f))) y = y :=
    warp_eq fun r => (p.recipe_Y r).stable_gate hm (l.spare.shift_on f)
      (Finset.disjoint_coe.mpr l.spare_disjoint_y.symm)
  rw [h]

end OAI.NumberTheory.ShaFiniteness.Arch.SeedV
