module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Park
import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag

/-! # Passage through tickets -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Cuisine
open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {h' : Perch y V t.fx t.fy n}
    {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
variable {H : h.Listed p s σ r} {H' : h'.Listed q s σ r'} {Ω : M}
variable {l : Aglet I} {l' : Aglet J}

structure Ride (H : h.Listed p s σ r) (H' : h'.Listed q s σ r')
    (Ω : M) (A : Arrows h h') (back : Prop) : Prop where
  tickets : Tickets H H' Ω A back
  X : Reach A.X
  Y : Reach A.Y
  Z : Reach A.Z
  commute : CommSq A.X (bridge h) (bridge h') A.Z

variable {A : Arrows h h'} {back : Prop}
variable [RoofLaw] [JourneyLaw] [StationLaw]
variable [MicLaw] [DaylightLaw] [TicketLaw]

namespace Ride

variable (b : Ride H H' Ω A back)
include b

omit [TicketLaw] in
theorem down {ν} (r : ready H' Ω ν) : ready H Ω ν := by
  intro l i w
  obtain ⟨l',i',e,t⟩ := b.tickets i
  obtain ⟨_,g,_⟩ := seekPens H Ω
  obtain ⟨_,_,j,_⟩ := t.S g
  exact (runS b.X b.Y i i' j g.white (r _ i' (e.symm.trans w))).1

theorem up [IsIso A.X] (k : back) {ν} (r : ready H Ω ν) : ready H' Ω ν := by
  intro l' i' w
  obtain ⟨l,i,wl⟩ := seek H.valid i'.width.supports
  obtain ⟨d,jd,wd,t⟩ := b.tickets i
  obtain ⟨_,g,_⟩ := seekPens H Ω
  obtain ⟨_,_,j,jb⟩ := t.S g
  have sd := runBack b.X b.Y i jd j (jb k) g.white (r l i (wl.trans w))
  exact secure jd sd l' i' (wl.symm.trans wd)

lemma pens (i : h.Moon l) (i' : h'.Moon l') (e : l.width = l'.width)
    (s' : safe H' Ω l')
    {L} (g : Ray t.fx s L) :
    ∃ (v : Pens h L) (v' : Pens h' L),
      ((rack H Ω l).SOn v.arm).Square ((rack H' Ω l').SOn v'.arm) A.X (A.Y.diag _) := by
  obtain ⟨d,jd,w,t⟩ := b.tickets i
  obtain ⟨v,v',j,_⟩ := t.S g
  have u := swap jd i' (w.symm.trans e) s' v' g.white
  refine ⟨v,v',?_⟩
  simpa only [Category.comp_id] using (runS b.X b.Y i jd j g.white u.1).2.comp u.2

variable [SaddleLaw]

lemma posted {v v'} (i : Load H Ω l v) (i' : Load H' Ω l' v')
    (e : total h l v = total h' l' v')
    (a : safe H Ω l) (a' : safe H' Ω l') :
    ((rack H Ω l).T v).Posted ((rack H' Ω l').T v') A.X (bridge h ≫ A.Z) (bridge h') := by
  -- Detour via a starting moon c that matches the destination.
  obtain ⟨c,hc,k⟩ := seek H.valid i'.moon.width.supports
  obtain ⟨d,hd,k',pass⟩ := b.tickets hc
  have kd := k'.symm.trans k
  have r := secure i'.moon a'
  have sc := b.down r c hc k
  have sd := r d hd kd
  have w : t.fy.supports (width h' v') := v'.ok.approaches.supports
  obtain ⟨p,q,hp,hq,kp,kq,j⟩ := pass.T w (by rw [k]; exact i'.hot)
  have p₁ := through_reach (plus_linked H.valid).reach b.Z
  have p₂ := (plus_linked H'.valid).reach
  have run := runT (u := A.X) (L := bridge h ≫ A.Z) (R := bridge h') b.X
    (pays H'.valid.gz p₁ p₂) hp hq j sc sd
  have before := ((park H Ω).T i hp (by rw [e,total,total,k,kp]) a sc).post A.Z
  have after := (park H' Ω).T hq i' (by rw [total,total,kd,kq]) sd a'
  simpa only [Category.comp_id,Category.id_comp] using before.trans (run.trans after)

theorem wayfare : Wayfare H H' Ω A where
  commute := b.commute
  secure := b.down
  S := b.pens
  T i i' e a a' := by
    rw [b.commute.w]
    exact b.posted i i' e a a'

variable [IsIso A.X] [IsIso A.Y] [IsIso A.Z]

theorem wayback (k : back) : Wayfare H' H Ω (reverse A) := by
  have c : CommSq (inv A.X) (bridge h') (bridge h) (inv A.Z) :=
    CommSq.horiz_inv (f := asIso A.X) (i := asIso A.Z) b.commute
  refine ⟨c,b.up k,?_,?_⟩
  · intro l' l i' i e a L g
    have a' := b.up k (secure i a) l' i' e
    obtain ⟨v,v',p⟩ := b.pens i i' e.symm a' g
    refine ⟨v',v,?_⟩
    show Nick.Square _ _ (inv A.X) ((inv A.Y).diag _)
    rw [DMap.diag_inv]
    exact p.symm
  · intro l' l v' v i' i e a' a
    have p := (b.posted i i' e.symm a a').symm.post (inv A.Z)
    rw [← c.w,Category.assoc,IsIso.hom_inv_id,Category.comp_id] at p
    exact p

theorem returnTrip (k : back) : Return H H' Ω A where
  isoX := inferInstance
  isoY := inferInstance
  isoZ := inferInstance
  pass := b.wayback k

end Ride

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
