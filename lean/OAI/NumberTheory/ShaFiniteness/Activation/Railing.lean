module

public import OAI.NumberTheory.ShaFiniteness.Activation.Pad
public import OAI.NumberTheory.ShaFiniteness.Arch.TestOp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch.Prepared

open OAI.NumberTheory.RankCircuits EC Pas Param Stage Obj OAI.NumberTheory.HeckeWeil.AR Jets

variable [FlagTheory.{1}] {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKit D.arena}
    {W : Workshop D s} {M : Type} {l : Layout u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : Prepared t m J W l N y z) {Q : D.script.R}

lemma _root_.OAI.NumberTheory.ShaFiniteness.warp_sup {C : Stage} [C.Full] {V : C.Obj} (f : V ⟶ₒ V) (x y : F V.Cut) :
    warp f (x ⊔ y) = warp f x ⊔ warp f y :=
  (warpIso f).embed.push_sup ..

include p

lemma stable_cadd (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : Tri W Q)
    (a : ℝ) : t.Stable Q (cut (cadd z (W.offset t N)) a) := by
  have b : IsSublattice {X | t.Stable Q X} :=
    { supClosed := fun _ h _ k => Tape.Stable.sup h k
      infClosed := fun _ h _ k => Tape.Stable.inf h k }
  exact (SimpleOn.cadd ⟨p.simple, fun a => p.fresh_Z a hr hp hq⟩
    ⟨(t.blocks (W.label N)).simple_flag _,
      t.specAction.stable_flag hr fun _ _ _ => ht.tilt N⟩ b).mem a


lemma warp_side (h : Side W Q) :
    warp (t.act Q) p.padOffset = p.padOffset := by
  rw [p.padOffset_eq, warp_sup, warp_eq (p.stable_cadd h.onPort h.pure h.rat h.tri),
    Workshop.warp_rail t N h.rat h.tri h.diag]

lemma test_pad (i : Fin u.cap) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) :
    dist (warp (t.act (W.testO J l i β)) p.padOffset) p.padOffset ≤ 1 / u.P ^ (8*A) := by
  rw [p.padOffset_eq, warp_sup, Workshop.warp_rail t N
    (W.testO_eligible ..).rat (W.testO_tri J l i β) (W.testO_diag J l i β)]
  exact (dist_sup_right_le ..).trans (p.testO i β hβ)

lemma send_total (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : Tri W Q)
    (hh : Total W Q) (a : ℝ) :
    (t.act Q).map (cut p.padOffset a) ≤ cut p.padOffset (a - skid N) := by
  rw [p.padOffset_eq, cut_sup, cut_sup, Hom.map_sup]
  refine sup_le_sup ?_ (Workshop.send_rail t N hr ht hh a)
  exact le_trans (p.stable_cadd hq hp hr ht a) ((isFil_cut _).anti (sub_le_self _ (skid_nonneg _)))


variable {X X' : D.script.R}

lemma step_overflow (h : Eligible D.n l.safe X) (h' : Eligible D.n l.safe X')
    (tx : Tri W X) (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : Tri W Q)
    (hh : Total W Q) (he : Overflow W (X'-Q*X)) :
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
  · refine ((Hom.map_mono _ (cut_mono le a)).trans (Workshop.send_overflow t N e he a)).trans
      (cut_mono ?_ _)
    rw [p.padOffset_eq]; exact le_sup_right
  · rw [t.act_mul hr h.rat, Hom.mul_map, ← cut_warp (h.act t)]
    rw [show warp (t.act X) x = p.padOffset from warp_unwarp ..]
    exact p.send_total hq hp hr ht hh a

end OAI.NumberTheory.ShaFiniteness.Arch.Prepared
