module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Connects.Connect
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber.ChamberOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Fusion

/-!
# Fusing chambers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections.Packet

variable {t : Terrain} {d e j : Desk t} {f : d.Push j} {g : e.Push j}
  (F : Desk.Fusion f g)

def _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Fusion.music :
    IndepPair d.F.Single e.F.Single j.F.Single where
  left := (f.f.hom Mat.one).toBoundedLatticeHom
  right := (g.f.hom Mat.one).toBoundedLatticeHom
  rk_inf := F.left.indep

abbrev _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Push.fone (f : d.Push j) := f.f.hom Mat.one

variable {P : Biscore d.F.Single} {Q : Biscore e.F.Single}

lemma FlatKey.tensor (h : FlatKey d P) (h' : FlatKey e Q) :
    FlatKey j (P.tensor F.music Q) :=
  FlatKey.add (h.push f) (h'.push g) rfl rfl

lemma StrongKey.tensor (h : StrongKey d P) (h' : StrongKey e Q) :
    StrongKey j (P.tensor F.music Q) :=
  StrongKey.add (h.push f) (h'.push g) rfl rfl

variable {p : t.good} {i : ℤ}

include F in
lemma StrongKey.cross (h : StrongKey d P) :
    Connects j p i (P.push f.fone) (Q.push g.fone) := by
  obtain ⟨A,rfl⟩ := h.lift
  intro _ hx l
  obtain ⟨_,_,rfl⟩ := hx.push
  refine ⟨_,_, (f.f_sf _).symm, ?_, F.left.switch p i (A.isCompl l) _⟩
  rw [← f.f_sf, Biscore.push_neg, RankHom.gt_mapScore,
    Biscore.push_neg,RankHom.gt_mapScore]
  rfl

lemma Connects.tensor (rich : j.Rich)
    (u : StrongKey d P) (v : StrongKey e Q) {P' Q'}
    (h : Connects d p i P P') (h' : Connects e p i Q Q') :
    Connects j p i (P.tensor F.music Q) (P'.tensor F.music Q') :=
  Connects.add_left rich (u.push f)
    (Connects.add_right rich (u.push f) (h.push f) (u.cross F (Q:=Q')) rfl rfl)
    (v.push g)
    (Connects.add_right rich (v.push g) (v.cross F.symm (Q:=P')) (h'.push g) rfl rfl)
    rfl rfl

namespace Chamber

variable {R : Type} [CommRing R] {k : ℕ}
  {C C' : Chamber R k d.F.Single} {E E' : Chamber R k e.F.Single}
  {c : Nat.Primes → ℤ → R}

lemma Play.push (f : d.Push j) (h : C.Play d c) : (C.push f.fone).Play j c where
  H := h.H.push f
  X _ := (h.X _).push f
  D _ _ _ := (h.D _ _ _).push f
  switch _ _ _ _ := (h.switch _ _ _ _).push f

lemma Play.scale (r : d.Rich) (h : C.Play d c) (a) : (C.scale a).Play d c where
  H := h.H.scale a
  X _ := (h.X _).scale a
  D _ _ _ := (h.D _ _ _).scale a
  switch _ _ _ _ := Connects.scale r (h.D _ _ _) (h.switch _ _ _ _) a

lemma Play.tensor (r : j.Rich) (h : C.Play d c) (h' : E.Play e c) :
    (C.tensor E F.music).Play j c where
  H := h.H.tensor F h'.H
  X _ := (h.X _).tensor F (h'.X _)
  D _ _ _ := (h.D _ _ _).tensor F (h'.D _ _ _)
  switch _ _ _ _ := Connects.tensor F r (h.D _ _ _) (h'.D _ _ _) (h.switch _ _ _ _) (h'.switch _ _ _ _)

variable {v : WX R k}

lemma Snap.push (f : d.Push j) (h : C.Snap C' v) :
    (C.push f.fone).Snap (C'.push f.fone) v where
  row _ _ _ := congrArg f.fone.mapScore (h.row ..)
  static s _ ha hu hv := by rw [push_X,push_X,h.static s ha hu hv]

lemma Snap.scale (h : C.Snap C' v) (l) :
    (C.scale l).Snap (C'.scale l) v where
  row _ _ _ := congrArg (Score.scale · l) (h.row ..)
  static s _ ha hu hv := by rw [scale_X,scale_X,h.static s ha hu hv]

lemma Snap.tensor (h : C.Snap C' v) (h' : E.Snap E' v) :
    (C.tensor E F.music).Snap (C'.tensor E' F.music) v where
  row _ _ _ := by rw [tensor_D,tensor_D,Biscore.tensor_pos,Biscore.tensor_pos,h.row,h'.row]
  static s _ ha hu hv := by rw [tensor_X,tensor_X,h.static s ha hu hv,h'.static s ha hu hv]

end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
