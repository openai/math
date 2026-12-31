module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Snap
public import OAI.NumberTheory.Langlands.Biscore.BiscorePush
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Push
import OAI.NumberTheory.Langlands.RankHom.RankHomLiftScore

/-!
# Lifting score keys
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections.Packet

section
variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

lemma Face.push {f : RankHom L M} {P} {x} (h : Face (P.push f) x) :
    ∃ y, Face P y ∧ f y = x := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨_,.inl ⟨t,rfl⟩,rfl⟩
  · exact ⟨_,.inr ⟨t,rfl⟩,rfl⟩

def Tallies (f : RankHom L M) (P : Biscore M) : Prop :=
  ∀ ⦃x⦄, Face P x → ∃ y, f y = x

variable {f : RankHom L M}

namespace Tallies

lemma push (f : RankHom L M) (P : Biscore L) : Tallies f (P.push f) := by
  intro _ h
  obtain ⟨y,_,e⟩ := h.push
  exact ⟨y,e⟩

lemma zero : Tallies f 0 := by simpa using push f 0

variable (hf : 0 < f.scale) {P Q R : Biscore M}
include hf

lemma tally {A B} (ha : f.mapScore A = P.pos) (hb : f.mapScore B = P.neg) :
    ∃ W : Biscore L, W.pos = A ∧ W.neg = B ∧ W.push f = P :=
  ⟨⟨A,B,f.mapScore_injective hf (by rw [f.mapScore_add,ha,hb,f.mapScore_zero,P.opp])⟩,
    rfl,rfl,Biscore.ext ha hb⟩

lemma lift (h : Tallies f P) : ∃ Q : Biscore L, Q.push f = P := by
  obtain ⟨_,ha⟩ := (f.exists_mapScore_eq_iff P.pos hf).mpr (fun t => h (.inl ⟨t,rfl⟩))
  obtain ⟨_,hb⟩ := (f.exists_mapScore_eq_iff P.neg hf).mpr (fun t => h (.inr ⟨t,rfl⟩))
  obtain ⟨W,_,_,e⟩ := tally hf ha hb
  exact ⟨W,e⟩

lemma scale (h : Tallies f P) (t) : Tallies f (P.scale t) := by
  obtain ⟨_,rfl⟩ := h.lift hf
  rw [← Biscore.push_scale]
  exact push ..

lemma tally_add (P Q : Biscore L)
    (hp : R.pos = (P.push f).pos + (Q.push f).pos)
    (hn : R.neg = (P.push f).neg + (Q.push f).neg) :
    ∃ W : Biscore L, W.pos = P.pos + Q.pos ∧ W.neg = P.neg + Q.neg ∧ W.push f = R :=
  tally hf (by rw [f.mapScore_add,hp]; rfl) (by rw [f.mapScore_add,hn]; rfl)

lemma add (p : Tallies f P) (q : Tallies f Q)
    (hp : R.pos = P.pos + Q.pos) (hn : R.neg = P.neg + Q.neg) :
    Tallies f R := by
  obtain ⟨A,rfl⟩ := p.lift hf
  obtain ⟨B,rfl⟩ := q.lift hf
  obtain ⟨_,_,_,rfl⟩ := tally_add hf A B hp hn
  exact push ..

end Tallies
end

variable {t : Terrain} {d e : Desk t} {P Q R : Biscore d.F.Single}

lemma Strong.push (f : d.Push e) {x} (h : Strong d x) : Strong e (f.f x) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_, (f.f_sf _).symm⟩

namespace FlatKey

lemma lift (h : FlatKey d P) : ∃ B, Biscore.push B (d.hf.hom Mat.one) = P :=
  Tallies.lift zero_lt_one h

lemma zero : FlatKey d 0 := Tallies.zero (f:=d.hf.hom _)

lemma push (f : d.Push e) (h : FlatKey d P) : FlatKey e (P.push (f.f.hom _)) := by
  intro _ a
  obtain ⟨_,hx,rfl⟩ := a.push
  exact f.horiz (h hx)

lemma add (p : FlatKey d P) (q : FlatKey d Q)
    (hp : R.pos = P.pos + Q.pos) (hn : R.neg = P.neg + Q.neg) :
    FlatKey d R :=
  Tallies.add (f:=d.hf.hom _) zero_lt_one p q hp hn

lemma scale (h : FlatKey d P) (a) : FlatKey d (P.scale a) :=
  Tallies.scale (f:=d.hf.hom _) zero_lt_one h a

end FlatKey

namespace StrongKey

lemma lift (h : StrongKey d P) : ∃ B, Biscore.push B (d.sf.hom Mat.one) = P :=
  Tallies.lift zero_lt_one h

lemma zero : StrongKey d 0 := Tallies.zero (f:=d.sf.hom _)

lemma push (f : d.Push e) (h : StrongKey d P) : StrongKey e (P.push (f.f.hom _)) := by
  intro _ a
  obtain ⟨_,hx,rfl⟩ := a.push
  exact (h hx).push f

lemma add (p : StrongKey d P) (q : StrongKey d Q)
    (hp : R.pos = P.pos + Q.pos) (hn : R.neg = P.neg + Q.neg) :
    StrongKey d R :=
  Tallies.add (f:=d.sf.hom _) zero_lt_one p q hp hn

lemma scale (h : StrongKey d P) (a) : StrongKey d (P.scale a) :=
  Tallies.scale (f:=d.sf.hom _) zero_lt_one h a

end StrongKey

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
