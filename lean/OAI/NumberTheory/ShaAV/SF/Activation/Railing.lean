module

public import OAI.NumberTheory.ShaAV.SF.Activation.Pad
public import OAI.NumberTheory.ShaAV.SF.Arch.TestOp
public import OAI.NumberTheory.ShaFiniteness.Activation.Railing

/- Modified from ShaFiniteness.Activation.Railing; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch.PreparedV

open OAI.NumberTheory.RankCircuits EC Pas ParamV Stage Obj OAI.NumberTheory.HeckeWeil.AR Jets

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitV D.arena}
    {W : WorkshopV D s} {M : Type} {l : LayoutV u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : PreparedV t m J W l N y z) {Q : D.script.R}

include p

lemma stable_cadd (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : TriV W Q)
    (a : ℝ) : t.Stable Q (cut (cadd z (W.offset t N)) a) := by
  have b : IsSublattice {X | t.Stable Q X} :=
    { supClosed := fun _ h _ k => Tape.Stable.sup h k
      infClosed := fun _ h _ k => Tape.Stable.inf h k }
  exact (SimpleOn.cadd ⟨p.simple, fun a => p.fresh_Z a hr hp hq⟩
    ⟨(t.blocks (W.label N)).simple_flag _,
      t.specAction.stable_flag hr fun _ _ _ => ht.tilt N⟩ b).mem a

lemma warp_side (h : SideV W Q) :
    warp (t.act Q) p.padOffset = p.padOffset := by
  rw [p.padOffset_eq, warp_sup, warp_eq (p.stable_cadd h.onPort h.pure h.rat h.tri),
    WorkshopV.warp_rail t N h.rat h.tri h.diag]

lemma test_pad (i : Fin u.cap) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (axis : Fin u.dim) :
    dist (warp (t.act (W.testO J l i β axis)) p.padOffset) p.padOffset ≤ 1 / u.P ^ (8*A) := by
  rw [p.padOffset_eq, warp_sup, WorkshopV.warp_rail t N
    (W.testO_eligible ..).rat (W.testO_tri J l i β axis) (W.testO_diag J l i β axis)]
  exact (dist_sup_right_le ..).trans (p.testO i β hβ axis)

lemma send_total (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : TriV W Q)
    (hh : TotalV W Q) (a : ℝ) :
    (t.act Q).map (cut p.padOffset a) ≤ cut p.padOffset (a - skid N) := by
  rw [p.padOffset_eq, cut_sup, cut_sup, Hom.map_sup]
  refine sup_le_sup ?_ (WorkshopV.send_rail t N hr ht hh a)
  exact le_trans (p.stable_cadd hq hp hr ht a) ((isFil_cut _).anti (sub_le_self _ (skid_nonneg _)))

variable {X X' : D.script.R}

lemma step_overflow (h : Eligible D.n l.safe X) (h' : Eligible D.n l.safe X')
    (tx : TriV W X) (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : TriV W Q)
    (hh : TotalV W Q) (he : OverflowV W (X'-Q*X)) :
    gap (unwarp (t.act X) p.padOffset) (unwarp (t.act X') p.padOffset) ≤ skid N := by
  let x := unwarp (t.act X) p.padOffset
  have le : x ≤ shift (W.offset t N) C0 := by
    have h0 := unwarp_mono (t.act X) p.padOffset_le
    rw [← tx.offset h.rat, ← warp_shift, unwarp_warp] at h0
    exact h0
  suffices g : warp (t.act X') x ≤ shift p.padOffset (skid N) by
    rw [← gap_warp (t.act X'), warp_unwarp, gap_eq_sup, sub_le_iff_le_add]
    exact (len_mono (sup_le g (le_shift _ (skid_nonneg _)))).trans
      (by rw [len_shift, t.rate_cut]; simp [add_comm])
  refine le_iff_cut.mpr (fun a => ?_)
  have e := h'.rat.sub (hr.mul h.rat)
  rw [cut_warp (h'.act t), cut_shift, ← sub_add_cancel X' (Q*X), t.act_add e (hr.mul h.rat)]
  apply Hom.add_map_le
  · refine ((Hom.map_mono _ (cut_mono le a)).trans (WorkshopV.send_overflow t N e he a)).trans
      (cut_mono ?_ _)
    rw [p.padOffset_eq]; exact le_sup_right
  · rw [t.act_mul hr h.rat, Hom.mul_map, ← cut_warp (h.act t)]
    rw [show warp (t.act X) x = p.padOffset from warp_unwarp ..]
    exact p.send_total hq hp hr ht hh a

end OAI.NumberTheory.ShaFiniteness.Arch.PreparedV
