module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rig
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Map
import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle

/-!
# Integral squares and interleaving for pin links

Under reversal the k arrow consists of a radix followed by a quotient.
Both steps are compatible with rescaling slot domains and varying the tapes.
The bridge laws for jet fusion thus give all the non-window diagram identities.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open FundamentalCurve

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

namespace Rig

variable (r : Rig t P Q L) {A A' B B' : ETape P L} {D E X X' Y Y' Z : t.Frame L}

private lemma square
    {f : Mor ((B.T r.u).obj ⊗ₒ (A.S X 0).obj) ((B'.T r.u).obj ⊗ₒ (A'.S X' 0).obj)}
    {g : Mor ((A.T r.u).obj ⊗ₒ (B.S Y 0).obj) ((A'.T r.u).obj ⊗ₒ (B'.S Y' 0).obj)}
    (i : Mor (r.jet A' B' D X').obj (r.jet A B D X).obj)
    (j : Mor (r.jet B' A' E Y').obj (r.jet B A E Y).obj)
    (hi : r.raw A' B' D X' ≫ₐ i =
      (r.dst A B X).mor (r.dst A' B' X') f ≫ₐ r.raw A B D X)
    (hj : r.raw B' A' E Y' ≫ₐ j =
      (r.dst B A Y).mor (r.dst B' A' Y') g ≫ₐ r.raw B A E Y)
    (h : r.tr A' B' D E X' Y' ≫ₐ i = j ≫ₐ r.tr A B D E X Y) :
    (r.wire.link A B D E X Y).Square (r.wire.link A' B' D E X' Y') f g := by
  refine ⟨(r.src A B D X).lift (r.src A' B' D X') i,
    (r.src B A E Y).lift (r.src B' A' E Y') j, ?_, ?_, ?_⟩
  · apply (r.src A B D X).mor_injective (r.dst A' B' X')
    rw [Turn.mor_seq _ (r.src A' B' D X'), turn_k, Turn.mor_lift,
      Turn.mor_seq _ (r.dst A B X), turn_k]
    exact hi
  · apply (r.src B A E Y).mor_injective (r.dst B' A' Y')
    rw [Turn.mor_seq _ (r.src B' A' E Y'), turn_k, Turn.mor_lift,
      Turn.mor_seq _ (r.dst B A Y), turn_k]
    exact hj
  · apply (r.src A B D X).mor_injective (r.src B' A' E Y')
    rw [Turn.mor_seq _ (r.src B A E Y), turn_link, Turn.mor_lift,
      Turn.mor_seq _ (r.src A' B' D X'), turn_link, Turn.mor_lift]
    exact h.symm

private def dualHom (f : Hom A A') : Fuse.Map (r.dual A') (r.dual A) where
  tape u := r.rev.map _ _ (f.tape u)
  slot X u := r.rev.map _ _ (f.slot X u)
  ev X u hu := by
    simp only [dual]
    rw [ETape.rev_ev, ETape.rev_ev, ← r.rev.map_seq, ← r.rev.map_seq, f.ev X hu]
  radT p u w hu hw := by
    simp only [dual]
    rw [ETape.rev_radT, ETape.rev_radT, ← r.rev.map_seq, ← r.rev.map_seq,
      f.radT p hu hw]
  radS p X u w hw := by
    simp only [dual]
    rw [ETape.rev_radS, ETape.rev_radS, ← r.rev.map_seq, ← r.rev.map_seq,
      f.radS p X hw]

private lemma raw_res (hA : A.Valid) (hle : X ≤ X')
    {D' : t.Frame L} {i : Mor (r.jet A B D' X').obj (r.jet A B D X).obj}
    (hi : Fuse.q (r.dual A) (r.dual B) D' X' r.u r.u ≫ₐ i =
      ((r.dual B).T r.u).obj ◁ₐ (r.dual A).res X' X r.u ≫ₐ
      Fuse.q (r.dual A) (r.dual B) D X r.u r.u) :
    r.raw A B D' X' ≫ₐ i =
      (r.dst A B X).mor (r.dst A B X')
        ((B.T r.u).obj ◁ₐ A.res X' X 0) ≫ₐ r.raw A B D X := by
  unfold raw
  rw [Mor.seq_assoc, hi, ← Mor.seq_assoc, ← wl_seq,
    (r.valid hA).radS_res (r.mem_uses ..) hle r.pos.le, wl_seq, Mor.seq_assoc,
    Turn.mor_pair_snd]
  rfl

variable [Ambient S] [IsDense S] [Fuse.CompareAPI]

variable {r} (h : r.Setup A B D E X Y)

namespace Setup
include h

lemma res (hb : Buffer X' D Y') (hx : X ≤ X') (hy : Y ≤ Y') :
    (r.wire.link A B D E X Y).Square (r.wire.link A B D E X' Y')
      ((B.T r.u).obj ◁ₐ A.res X' X 0) ((A.T r.u).obj ◁ₐ B.res Y' Y 0) :=
  r.square _ _
    (r.raw_res h.left hx ((r.sheet h.left h.right D).q_res hx _ h.d))
    (r.raw_res h.right hy ((r.sheet h.right h.left E).q_res hy _ h.e))
    (h.tr_laws.tr_res hb.margin h.margin hx hy h.e h.d)

lemma interleave {F : t.Frame L} (hf : F.val.mass < r.u) (hef : Next E F)
    (hb : Buffer Y E Z) (hle : X ≤ Z) :
    r.wire.link A B D E X Y ≫ₐ r.wire.link B A E F Y Z ≫ₐ (r.wire.pin A B F Z).k =
      (r.wire.pin A B D X).k ≫ₐ (B.T r.u).obj ◁ₐ A.res Z X 0 := by
  apply (r.src A B D X).mor_injective (r.dst A B Z)
  rw [Turn.mor_seq _ (r.src B A E Y), Turn.mor_seq _ (r.src A B F Z),
    turn_link, turn_link, turn_k, Turn.mor_seq _ (r.dst A B X), turn_k, Mor.seq_assoc]
  exact r.raw_res h.left hle (Fuse.CompareAPI.comp h.ready_left h.ready_right h.dual
    hef.dual h.margin hb.margin hle h.e h.d hf)

lemma natural (hA' : A'.Valid) (f : Hom A A') :
    (r.wire.link A B D E X Y).Square (r.wire.link A' B D E X Y)
      ((B.T r.u).obj ◁ₐ f.slot X 0) (f.tape r.u ▷ₐ (B.S Y 0).obj) := by
  have hx := Fuse.CompareAPI.changeMap (r.ready hA') h.ready_right h.ready_left h.ready_right
    (r.dualHom f) (.id _)
  have hy := Fuse.CompareAPI.changeMap h.ready_right (r.ready hA') h.ready_right h.ready_left
    (.id _) (r.dualHom f)
  refine r.square _ _ ?_ ?_ (hx.ch_tr h.dual h.margin h.e h.d)
  · rw [Turn.mor_pair_snd]
    unfold raw
    rw [Mor.seq_assoc, hx.ch_q _ _ h.d, ← Mor.seq_assoc]
    simp only [Fuse.Map.id]
    rw [← wl_seq, ← (r.dualHom f).radS r.q X r.pos.le, wl_seq, Mor.seq_assoc]
    rfl
  · rw [Turn.mor_pair_fst]
    unfold raw
    rw [Mor.seq_assoc, hy.ch_q _ _ h.e, ← Mor.seq_assoc]
    simp only [Fuse.Map.id]
    rw [wl_seq_wr, ← wr_seq_wl, Mor.seq_assoc]
    rfl

end Setup
end Rig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
