module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Reserves
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Trials.CM
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Goodness and agreement of null categories.
-/

open cpx

variable [RoofLaw] {flat : Prop} {a : Crew M D} {c : Course e}
  (w : a.Sound e flat) (o : Reserves e)

include w o

theorem ranked (k : c.Basics flat) : c.test.Ranked where
  rank_nonneg p := (parcel p).nonneg
  realize z r v := by
    obtain ⟨s,d⟩ := o.word z
    obtain ⟨p,h,b⟩ := Slot.rank s r v
    exact ⟨p,(congrArg e.head.lab h.tag).trans d,b⟩
  zero := zero_rank k _
  split {p q r} u v := by
    obtain ⟨s,h,d⟩ := o.fresh (c.test.label p) _ ((own p).join ((own q).join (own r)))
    have h' := h.of (In.right ..)
    exact split_match k w.basic
      (matched k w.basic w.turns s (h.of (.left ..)) d)
      (matched k w.basic w.turns s (h'.of (.left ..)) (d.trans u))
      (matched k w.basic w.turns s (h'.of (.right ..)) (d.trans v))

open Trials

omit [RoofLaw] in
lemma rising_full : (Course.full e).Rising :=
  let ⟨_,h⟩ := o.normal
  ⟨_,_,full_route w.basic w.rise h⟩

variable (k : c.Basics flat) (u : c.Rising)

include k u


lemma vanish_at {Y n} (p : e.Packet) (s : Word e)
    (d : e.head.lab s.tag = e.head.lab p.val.tag)
    {X} (g : Y ≅ c.test.q.ob X) (x : Cert w s X (-n)) :
    Subsingleton (c.test.gen.obj p ⟶ c.test.T.triCat.shift Y n) := by
  have h := (ranked w o k).vanish_of_rank_pos _ (a := s.pkt) (b := p) d
    (show 0 < rk s.pkt by rw [show rk s.pkt = 1 from s.rank_eq]; exact zero_lt_one)
    (vanishes w s k u x)
  let i := (TriCat.shift_iso (C := c.test.T.triCat) g n).some
  exact ⟨fun _ _ => (cancel_mono i.hom).mp (h.allEq _ _)⟩

theorem good : c.test.Good where
  toRanked := ranked w o k
  resolves := resolves w.basic u
  concentrated p q g n nz := by
    obtain ⟨s,d⟩ := o.word (e.head.lab p.val.tag)
    have l : Beyond s q := by
      unfold Beyond positiveGap
      rw [d,map_sub]; exact g
    exact vanish_at w o k u p s d (.refl _) (cert_packet w s l (neg_ne_zero.mpr nz))


theorem share : e.program.test.null ≤ c.test.null := by
  intro X z
  refine c.test.null_of_orth (fun p n => ?_)
  obtain ⟨s,d⟩ := o.word (e.head.lab p.val.tag)
  obtain ⟨Y,g,f,j⟩ := serves s w.basic u X
  have := unit_full k.toStable f j
  have y := e.program.test.null_iff.mpr ((e.program.test.null_iff.mp z).of_iso
    (asIso (e.program.test.q.h.map f)).symm)
  exact vanish_at w o k u p s d (asIso (c.test.q.h.map f)) (cert_null w s y g _)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
