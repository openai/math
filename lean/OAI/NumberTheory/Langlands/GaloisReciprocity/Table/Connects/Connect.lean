module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tally
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit

/-!
# Cross-pitch key connections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections.Packet

variable {t : Terrain} {d e : Desk t} {P Q P' Q' R : Biscore d.F.Single} {p : t.good} {i : ℤ}

lemma Connects.push (f : d.Push e) (h : Connects d p i P Q) :
    Connects e p i (P.push (f.f.hom _)) (Q.push (f.f.hom _)) := by
  intro _ hx l
  obtain ⟨_,hy,rfl⟩ := hx.push
  obtain ⟨u,v,hu,hv,s⟩ := h hy l
  exact ⟨_,_,by rw [← f.f_sf,hu]; rfl,by
    rw [← f.f_sf,hv,Biscore.push_neg,RankHom.gt_mapScore]; rfl,f.switch s⟩

namespace Connects

abbrev full (A : Biscore d.S.Single) := A.push (d.sf.hom _)
abbrev far (q : d.Pitch p) (i) (A : Biscore d.S.Single) :=
  A.push ((q.lift.comp (d.read p i)).hom _)
abbrev near (q : d.Pitch p) (Q : Biscore d.F.Single) := Q.push (q.focus.hom _)

variable {A : Biscore d.S.Single}

lemma play (h : Connects d p i (full A) Q) (q : d.Pitch p) :
    (far q i A).Comm (near q Q) := by
  suffices e : ∀ x, Face Q x → (far q i A).Splits (q.focus x) from
    ⟨fun _ => e _ (.inl ⟨_,rfl⟩), fun _ => e _ (.inr ⟨_,rfl⟩)⟩
  intro _ hx l
  obtain ⟨u,v,hu,hv,s⟩ := h hx l
  have : u = A.pos.ge l := d.sf.injective hu
  have : v = A.neg.gt (-l) :=
    d.sf.injective (hv.trans (RankHom.gt_mapScore ..))
  subst u v
  unfold far
  rw [Biscore.push_neg,RankHom.gt_mapScore]
  exact q.switch s

variable (r : d.Rich)
include r

lemma of_play (h : ∀ q : d.Pitch p, (far q i A).Comm (near q Q)) : Connects d p i (full A) Q := by
  intro x hx l
  refine ⟨_,_,show d.sf (A.pos.ge l) = _ from rfl,
    ((d.sf.hom _).gt_mapScore ..).symm,r.switch (A.isCompl l) (fun q => ?_)⟩
  have : (far q i A).Splits (q.focus x) := by
    rcases hx with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact (h q).1 t
    · exact (h q).2 t
  specialize this l
  unfold far at this
  rw [Biscore.push_neg, RankHom.gt_mapScore] at this
  exact this

lemma scale (hP : StrongKey d P) (h : Connects d p i P Q) (a) :
    Connects d p i (P.scale a) (Q.scale a) := by
  obtain ⟨_,rfl⟩ := hP.lift
  rw [← Biscore.push_scale]
  refine of_play r (fun q => ?_)
  unfold far near
  rw [Biscore.push_scale,Biscore.push_scale]
  exact ((h.play q).scale_left a).scale_right a

lemma add_left (hP : StrongKey d P) (h : Connects d p i P Q)
    (hP' : StrongKey d P') (h' : Connects d p i P' Q)
    (hp : R.pos = P.pos + P'.pos) (hn : R.neg = P.neg + P'.neg) :
    Connects d p i R Q := by
  obtain ⟨A,rfl⟩ := hP.lift
  obtain ⟨B,rfl⟩ := hP'.lift
  obtain ⟨W,u,v,rfl⟩ := Tallies.tally_add (f:=d.sf.hom _) zero_lt_one A B hp hn
  refine of_play r (fun q => Biscore.Comm.symm ⟨?_,?_⟩)
  · unfold far; rw [Biscore.push_pos,u, RankHom.mapScore_add]
    exact (h.play q).symm.1.add (h'.play q).symm.1
  · unfold far; rw [Biscore.push_neg,v, RankHom.mapScore_add]
    exact (h.play q).symm.2.add (h'.play q).symm.2

lemma add_right (hP : StrongKey d P) (h : Connects d p i P Q)
    (h' : Connects d p i P Q')
    (hp : R.pos = Q.pos + Q'.pos) (hn : R.neg = Q.neg + Q'.neg) :
    Connects d p i P R := by
  obtain ⟨_,rfl⟩ := hP.lift
  refine of_play r (fun q => ⟨?_,?_⟩)
  · unfold near; rw [Biscore.push_pos,hp,RankHom.mapScore_add]
    exact (h.play q).1.add (h'.play q).1
  · unfold near; rw [Biscore.push_neg,hn,RankHom.mapScore_add]
    exact (h.play q).2.add (h'.play q).2

end Connects

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
