module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rig
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Product
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Generic balance estimate in the finite wiring

The intrinsic cuts F and "other" in jet pairings are reversals of the
pin's read and other cuts on pure glyphs. This uses the glyphs' stability
for the radix used in wiring. The jet pairing bound can thus be read
exactly as our complementary balance bound.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open FundamentalCurve

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

/-- Frame translated in frequency. -/
@[instance_reducible, expose] def slideFrame (X : t.Frame L) (z : ℝ) : t.Frame L :=
  ⟨X.val.shift z, by simpa [Box.shift] using X.property⟩

lemma slideMass (X : t.Frame L) (z : ℝ) : (slideFrame X z).val.mass = X.val.mass := by
  simp [slideFrame, Box.shift, Box.mass]

private lemma rad_glyph {A : ETape P L} (hA : A.Valid) {x : Glyph t A}
    (hx : x.Pure .full) (p : Nat.Primes) (X : t.Frame L) {u w} (h : u ≤ w) :
    (A.radSG p X u w).pull (x X u) = x X w := by
  rw [← hx.stable p (B := X) trivial trivial h, (hA.radSG_iso p X h).monic.pull_push]

namespace Rig

variable (r : Rig t P Q L) {A A' B B' : ETape P L} {D E X X' Y Y' Z : t.Frame L}

lemma fixed {w} (J : Box L) {x : (A.S J w).Cut} (hx : Fixed A J w x) :
    (r.dual A).Fixed J w (r.rev.cut x) := by
  intro p q _ _ u h
  rw [ETape.rev_radSG, ETape.rev_radSG, ← r.rev.cut_pull, ← r.rev.cut_pull, hx p q h]

variable {x : Glyph t A} {y : Glyph t B}

/-- The jet-side representative of a glyph cut. -/
abbrev reverse (x : Glyph t A) (X : t.Frame L) : ((r.dual A).S X r.u).Cut :=
  r.rev.cut (x X r.u)

private lemma reverse_fixed (hA : A.Valid) (hx : x.Pure .full) :
    (r.dual A).Fixed X r.u (r.reverse x X) :=
  r.fixed X fun p q _ h => (rad_glyph hA hx p X h).trans (rad_glyph hA hx q X h).symm

lemma cut_read (hA : A.Valid) (hx : x.Pure .full) :
    (r.src A B D X).cut ((r.wire.pin A B D X).read (x X 0)) =
      Fuse.F (r.dual A) (r.dual B) D X r.u r.u (r.reverse x X) := by
  rw [Pin.read, Pin.kG, Turn.cut_pull _ (r.dst A B X), turn_k, Turn.cut_pair_right]
  rw [raw, Bundle.map_seq _ (r.pad A B X r.u), Mor.seq_push, Bundle.map_tensor, Bundle.map_aid]
  have hh : ((r.dual A).radSG r.q X 0 r.u).push (r.rev.cut (x X 0)) = r.reverse x X := by
    rw [ETape.rev_radSG, ← r.rev.cut_pull, rad_glyph hA hx _ _ r.pos.le]
  rw [Fuse.F, ← hh, (S.exact_leftG _).sub_push]
  rfl

lemma cut_other (hB : B.Valid) (hy : y.Pure .full) :
    (r.src A B D X).cut ((r.wire.link A B D E X Y).other (y Y 0)) =
      Fuse.other (r.dual A) (r.dual B) D E X Y r.u r.u (r.reverse y Y) := by
  rw [Link.other, Turn.cut_pull _ (r.src B A E Y), turn_link, r.cut_read hB hy]
  rfl

private lemma reverse_rank (hA : A.Valid) {α} (hx : Uniform x α) (X : t.Frame L) :
    rk (r.reverse x X) = (1-α) * (A.mult * X.val.mass) := by
  rw [reverse, ← Turn.cut_straight, Turn.rk_cut, hA.rankS, hx.rank]
  ring

private lemma res_reverse (hy : y.Pure .full) (hle : X ≤ Y) :
    ((r.dual B).resG Y X r.u).push (r.reverse y Y) = r.reverse y X := by
  rw [reverse, ETape.rev_resG, ← r.rev.cut_pull, hy.restrict trivial trivial hle]

variable [Ambient S] [IsDense S] {r} (h : r.Setup A B D E X Y)

namespace Setup

include h

lemma tight_left [Fuse.StabilityAPI] (hx : x.Pure .full) :
    Fuse.Tight (r.dual A) (r.dual B) D X r.u (r.reverse x X) :=
  Fuse.StabilityAPI.tight h.ready_left h.ready_right D (r.reverse_fixed h.left hx)

lemma tight_right [Fuse.StabilityAPI] (hy : y.Pure .full) :
    Fuse.Tight (r.dual B) (r.dual A) E Y r.u (r.reverse y Y) :=
  Fuse.StabilityAPI.tight h.ready_right h.ready_left E (r.reverse_fixed h.right hy)

lemma pairing [Fuse.ProductAPI] :
    Fuse.PairingLaws (r.dual A) (r.dual B) D E X Y r.u r.u :=
  Fuse.ProductAPI.generic h.ready_left h.ready_right h.dual h.margin h.e h.d

lemma product [Fuse.BridgeAPI] [Fuse.StabilityAPI] [Fuse.ProductAPI]
    {α β} (hx : Uniform x α) (hy : Uniform y β) :
    let U := (r.wire.pin A B D X).read (x X 0)
    let W := (r.wire.link A B D E X Y).other (y Y 0)
    Balance ((1-α)*(1-β)) (1-β) (r.wire.pin A B D X).Q.rank (rk (U ⊔ W)) (rk W) := by
  have bound := h.pairing.bound (h.tight_left hx.toPure) (h.tight_right hy.toPure)
    ((1-β) * (B.mult * D.val.mass)) (by
      intro z hlo hhi
      have hle : slideFrame D z ≤ Y := h.margin.shift_le hlo hhi
      rw [show D.val.shift z = (slideFrame D z).val from rfl, r.res_reverse hy.toPure hle, r.reverse_rank h.right hy, slideMass])
  dsimp only at bound
  rw [← r.cut_other h.right hy.toPure, ← r.cut_read h.left hx.toPure, ← Turn.cut_sup,
    Turn.rk_cut, Turn.rk_cut, r.reverse_rank h.left hx, r.slot_rank, h.left.rankS] at bound
  intro U W
  have ht : (r.wire.pin A B D X).Q.rank = B.mult * D.val.mass * (A.mult * X.val.mass) :=
    (r.pin_good h.left h.right h.d X).rank
  unfold Balance
  rw [show (1-α)*(1-β) * (r.wire.pin A B D X).Q.rank =
    ((1-β)*(B.mult * D.val.mass))*((1-α)*(A.mult * X.val.mass)) by rw [ht]; ring,
    show (1-β) * (r.wire.pin A B D X).Q.rank =
    ((1-β)*(B.mult * D.val.mass))*(A.mult * X.val.mass) by rw [ht,← mul_assoc]]
  exact bound

lemma backed [Fuse.BridgeAPI] [Fuse.StabilityAPI] [Fuse.ProductAPI]
    (hy : y.Pure .full) {ρ c} (hc : y.Backing .full ρ c) :
    (r.wire.pin A B D X).kG.push ((r.wire.link A B D E X Y).other (y Y 0)) ≤
      (tRight (A.S X 0).gen).sub (c r.u) := by
  rw [← (r.dst A B X).cut_le, Pin.kG, Turn.cut_pair_left,
    Turn.cut_push (r.src A B D X), turn_k, r.cut_other h.right hy, ← Mor.push_le_iff,
    ← h.pairing.left (h.tight_right hy)]
  rw [raw, ← h.mix_laws.ev_mix h.margin _ h.d, ← Mor.seq_assoc, wl_seq_wr,
    Bundle.map_seq _ (((r.dual B).S Y r.u).tensor ((r.dual A).S X r.u)), Mor.seq_push,
    Bundle.map_tensor]
  apply Mor.push_mono
  simp only [← Sb.tensor_top]
  rw [Sb.push_tensor]
  refine Sb.tensor_mono ?_ le_top
  change ((r.dual B).evG Y r.u).push _ ≤ _
  rw [reverse, ETape.rev_evG, ← r.rev.cut_pull, r.rev.cut_le_cut, ← Mor.push_le_iff]
  exact hc.ev trivial r.pos.le

variable [Fuse.BridgeAPI] [Fuse.FaceAPI] [Fuse.StabilityAPI]

omit h [Fuse.BridgeAPI] [Fuse.FaceAPI] [Fuse.StabilityAPI] in
private lemma push_pull {C : Ac} [Abel C] {V W V' W' : C}
    {f : Mor V W} {g : Mor V' W'} {a : Mor V V'} {b : Mor W W'}
    (ha : a.Epic) (hb : b.Monic) (e : f ≫ₐ b = a ≫ₐ g) (x : Sb W) :
    a.push (f.pull x) = g.pull (b.push x) := by
  rw [← hb.pull_push x, ← Mor.seq_pull, e, Mor.seq_pull, ha.push_pull, hb.pull_push]

private lemma rad_other (hy : y.Pure .full) (p) {v} (hv : r.u ≤ v) :
    (Fuse.radAG (r.dual A) (r.dual B) D p X r.u v r.u).push
      (Fuse.other (r.dual A) (r.dual B) D E X Y r.u r.u (r.reverse y Y)) =
      Fuse.other (r.dual A) (r.dual B) D E X Y v r.u (r.reverse y Y) := by
  have law := Fuse.FaceAPI.generic h.ready_right h.ready_left E
  rw [Fuse.other, Fuse.other, ← law.external p (h.tight_right hy) h.e hv,
    ← Mor.seq_push, ← Mor.seq_push]
  unfold Fuse.radAG Fuse.radBG Fuse.trG
  rw [← Bundle.map_seq, ← Bundle.map_seq, h.tr_laws.tr_radA h.margin p h.e hv h.d]

lemma fixed_result (hy : y.Pure .full) :
    Fixed (A.amplify (B.T r.u)) X 0
      ((r.wire.pin A B D X).kG.push ((r.wire.link A B D E X Y).other (y Y 0))) := by
  intro p p' w hw
  have hu : r.u ≤ w + r.u := le_add_of_nonneg_left hw
  let turn : Turn r.rev ((B.T r.u).tensor (A.S X w)) (r.pad A B X w) := .pair ..
  let k := ((r.dual B).T r.u).obj ◁ₐ (r.dual A).radS r.q X w (w+r.u) ≫ₐ
    Fuse.q (r.dual A) (r.dual B) D X (w+r.u) r.u
  let cut := Fuse.other (r.dual A) (r.dual B) D E X Y (w+r.u) r.u (r.reverse y Y)
  have main (s : Nat.Primes) :
      turn.cut (((A.amplify (B.T r.u)).radSG s X 0 w).pull
        ((r.wire.pin A B D X).kG.push ((r.wire.link A B D E X Y).other (y Y 0)))) =
        ((r.pad A B X w).map (Fuse.Q (r.dual A) (r.dual B) D X (w+r.u) r.u) k).pull cut := by
    let f := ((r.dual B).T r.u).obj ◁ₐ (r.dual A).radS s X 0 w
    have heq : turn.mor (r.dst A B X) ((A.amplify (B.T r.u)).radS s X 0 w) = f :=
      Turn.mor_pair_snd ..
    refine (turn.cut_pull (r.dst A B X) ((A.amplify (B.T r.u)).radS s X 0 w)
      ((r.wire.pin A B D X).kG.push _)).trans ?_
    rw [heq, Pin.kG,
      Turn.cut_push (r.src A B D X), turn_k, r.cut_other h.right hy]
    unfold cut
    rw [← h.rad_other hy s hu]
    apply push_pull
    · unfold f
      rw [Bundle.map_tensor, Bundle.map_aid]
      exact (S.exact_leftG _).map_epic (h.ready_left.valid.radSG_iso (r.mem_uses ..) X hw).epic
    · exact ((r.sheet h.left h.right D).radA_iso s X hu h.d).monic
    unfold Fuse.radAG k f
    rw [← Bundle.map_seq, ← Bundle.map_seq, raw, Mor.seq_assoc,
      (r.sheet h.left h.right D).q_radA _ _ hu h.d, ← Mor.seq_assoc, ← wl_seq,
      h.ready_left.valid.radS_comm _ (r.mem_uses ..) (r.mem_uses ..) r.pos.le hw
        (w := w+r.u) (by ring),
      wl_seq, Mor.seq_assoc]
  exact turn.cut_injective ((main p).trans (main p').symm)

end Setup
end Rig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
