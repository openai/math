module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Mallet

/-! # Conducting by the drummer -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}
variable {A : Ac.{0}} [Tensor A]
  {e : Performance h.X A} {u : Podium h A}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable (s : u.Cue e.action)

/-- Seat naturality in seeds. -/
def CanSpin (o : (SX h).Open) : Prop :=
  ∀ {x y} (f : (SX h).seeds.edge x y) (z : (SX h).thread),
    (e.actor (u.c.via z)).h.map ((SX h).line F.cone .direct f) ≫ (s.sit y z).hom =
      (s.sit x z).hom ≫ (SX h).line F.cone .direct (o.carriage.edge f z)

variable {s}

variable {M : Type} {t : Trolley h M} {q : h.tY.Packet}

namespace Kick

variable (b : Tight t q)

abbrev seat (u : Podium h A) (e : Performance h.X A) :=
  e.actor (u.c.via (drum t b))

include b in
lemma here (v : h.seed) : t.HereX v q :=
  (h.hedgeX.attach (Shuttle.index v) (drum t b)).property

private def inEdge {v w : h.seed} (f : h.Edge v w) :
    (SX h).seeds.edge (input h v) (input h w) :=
  .horizontal f _

variable (s)

def seatIso (v) : (seat b u e).ob (soundX h (input h v)) ≅
    soundX h (t.inX v q (here b v)) :=
  catISO (s.sit (input h v) (drum t b))

def enter (l : Intake h) (v) :
    (seat b u e).ob (mic h v) ≅ soundX h (t.inX v q (here b v)) :=
  (seat b u e).h.mapIso (l.iso v) ≪≫ seatIso s b v

variable {s} {o : (SX h).Open}

private lemma walk (sp : CanSpin s o) {v w} (f : h.Edge v w) :
    (seat b u e).h.map ((SX h).line F.cone .direct (inEdge f)) ≫
        (seatIso s b w).hom =
      (seatIso s b v).hom ≫
        Stand.mapGrain h.ex U F m (here b v) (here b w)
          (o.clear.spectate f (drum t b).1) :=
  sp (inEdge f) (drum t b)

private lemma inMove (l : Intake h) {v w} (f : h.Edge v w) :
    h.j.h.map (h.runEdge f) ≫ (l.iso w).hom =
      (l.iso v).hom ≫ (SX h).line F.cone .direct (inEdge f) :=
  l.move f

omit [Serre.Available.{0}] in
private lemma paste {R X Y : DGCat.{0}} (F : Enh X Y) (j : Enh R X)
    {a b : R.Obj} {f : a ⟶ b} {u v : X.Obj} {g : u ⟶ v}
    {m n : Y.Obj} {h : m ⟶ n}
    {i : j.h.obj a ⟶ u} {k : j.h.obj b ⟶ v}
    {r : F.h.obj u ⟶ m} {s : F.h.obj v ⟶ n}
    (p : j.h.map f ≫ k = i ≫ g) (q : F.h.map g ≫ s = r ≫ h) :
    (F.comp j).h.map f ≫ (F.h.map k ≫ s) = (F.h.map i ≫ r) ≫ h := by
  erw [DGCat.Obj.comp_h_map, ← Category.assoc, ← F.h.map_comp,
    p, F.h.map_comp, Category.assoc, q, Category.assoc]

/-- Cue identification yields a conductor on the raw category. -/
def conduct (l : Intake h) (sp : CanSpin s o) :
    Conduct t q (h.run ⋙ ((seat b u e).comp h.j).h) where
  here := here b
  iso := enter s b l
  move {v w} f := by
    refine ⟨o.clear.spectate f (drum t b).1, rfl, ?_⟩
    have z := paste (seat b u e) h.j (inMove l f) (walk b sp f)
    exact z

end Kick

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
