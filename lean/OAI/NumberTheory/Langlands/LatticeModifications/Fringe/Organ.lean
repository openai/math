module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Strips
public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Building universal flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {n d : ℕ} {X Y Z : Space k} {G : GD X} {H : GD Z} {s : GhostSystem p G n}
  {L M N : s.Lat} {f : Y ⟶ X}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

structure Labels (L M : s.Lat) (d : ℕ) (f : Y ⟶ X) where
  atY {A : CommAlgCat.{0} k} [PerfectRing A p] : Y A → Strip p n d A
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (y : Y A) :
    (atY y).base φ.hom.toRingHom = atY (Y.map φ y)
  start {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) :
    (atY y).v 0 = L.atPt (f.app y)
  tip {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) :
    (atY y).v (Fin.last d) = M.atPt (f.app y)

variable [PerfectRing k p]

structure Organ (L M : s.Lat) (d : ℕ) (f : Y ⟶ X) extends Labels L M d f where
  receives {Z : Space k} [PerfectLocal p Z] {g : Z ⟶ X} (t : Labels L M d g) :
    ∃ u : Z ⟶ Y, u ≫ f = g ∧ ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A),
      atY (u.app z) = t.atY z
  separates {Z : Space k} [PerfectLocal p Z] {u v : Z ⟶ Y} :
    u ≫ f = v ≫ f → (∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A),
      atY (u.app z) = atY (v.app z)) → u = v

def Ribbon.shift (w : Strip p n d A) (g : MatUnit n (Ghost p A)) : Strip p n d A where
  v i := Lat.gauge g (w.v i)
  step i := (w.step i).gauge g

namespace Organ

variable (O : Organ L M d f)

private def rotated : Labels L M d (pb.fst G.src f ≫ G.tgt) where
  atY z := (O.atY z.val.2).shift (s.mat z.val.1)
  map φ z := by
    change _ = (O.atY (Y.map φ z.val.2)).shift (s.mat (G.arr.map φ z.val.1))
    rw [← O.map, s.map]
    apply Ribbon.ext
    funext i
    exact Lat.map_gauge ..
  start z := by
    change Lat.gauge _ ((O.atY _).v 0) = _
    rw [O.start, ← z.2, L.act]; rfl
  tip z := by
    change Lat.gauge _ ((O.atY _).v (Fin.last d)) = _
    rw [O.tip, ← z.2, M.act]; rfl

def InTune (P : G.Action f) : Prop :=
  ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) (y : Y A) h,
    O.atY (P.act a y h) = (O.atY y).shift (s.mat a)

set_option backward.isDefEq.respectTransparency.types false in
lemma plays [PerfectLocal p X] [PerfectLocal p G.arr] [PerfectLocal p Y] :
    ∃ P, O.InTune P := by
  obtain ⟨r, top, act⟩ := O.receives O.rotated
  change ∀ {A} [PerfectRing _ p] (z : pb G.src f A),
    O.atY (r.app z) = (O.atY z.val.2).shift (s.mat z.val.1) at act
  have tg {A} (z : pb G.src f A) : f.app (r.app z) = G.tgt.app z.val.1 :=
    congrArg (fun q => Space.Hom.app q z) top
  refine ⟨{
    act := fun a y h => r.app ⟨(a,y),h⟩
    app_act := fun a y h => tg ⟨(a,y),h⟩
    act_map := fun φ a y h => r.naturality φ ⟨(a,y),h⟩
    act_id := ?_
    act_comp := ?_
  }, fun a y h => act ⟨(a,y),h⟩⟩
  · let e : Y ⟶ pb G.src f := pb.lift (f ≫ G.id) (𝟙 _) (by ext; simp)
    have h : e ≫ r = 𝟙 Y := by
      apply O.separates
      · ext; simp [tg, e]
      · intro A _ y
        simp [act, e, s.mat_id]
        apply Ribbon.ext
        funext i
        exact Lat.gauge_one _
    intro A x y h'
    rw [G.src_id] at h'
    subst x
    exact congrArg (fun q => Space.Hom.app q y) h
  · let T := pb (pb.fst G.src f ≫ G.tgt) G.src
    let mul : T ⟶ G.arr := {
      app z := G.comp z.val.1.val.1 z.val.2 z.2
      naturality φ z := (G.map_comp φ z.val.1.val.1 z.val.2 z.2).symm
    }
    let l : T ⟶ pb G.src f :=
      pb.lift mul (pb.fst _ _ ≫ pb.snd _ _) (by
        ext A z
        simpa [mul] using z.val.1.2)
    let m : T ⟶ pb G.src f :=
      pb.lift (pb.snd ..) (pb.fst _ _ ≫ r) (by
        ext A z
        simpa [tg] using z.2.symm)
    have h : l ≫ r = m ≫ r := by
      apply O.separates
      · ext; simp [tg, l, m, mul]
      · intro A _ z
        simp [act, l, m, mul, s.comp]
        apply Ribbon.ext
        funext i
        exact Lat.gauge_mul ..
    intro A a b y h₁ h₂
    let t : T A := ⟨(⟨(a,y),h₂⟩,b),h₁⟩
    exact congrArg (fun q => Space.Hom.app q t) h

namespace InTune

variable {O} {P : G.Action f} (h : O.InTune P)

def stave : Stave (s.pull P.map) d where
  v i := {
    atPt y := (O.atY y).v i
    map φ y := congrArg (fun w => w.v i) (O.map φ y)
    act a := congrArg (fun w => w.v i) (h a.val.1 a.val.2 a.2).symm
  }
  step i _ _ y := (O.atY y).step i

lemma start : h.stave.v 0 = L.pull P.map :=
  GhostSystem.Lat.ext (fun _ _ => O.start)

lemma tip : h.stave.v (Fin.last d) = M.pull P.map :=
  GhostSystem.Lat.ext (fun _ _ => O.tip)

variable {g : Z ⟶ X} (v : H.Map G g) (w : Stave (s.pull v) d)

set_option backward.isDefEq.respectTransparency.types false in
lemma factor [PerfectLocal p Z] [PerfectLocal p H.arr]
    (start : w.v 0 = L.pull v) (tip : w.v (Fin.last d) = M.pull v) :
    ∃ u : Z ⟶ Y, ∃ q : H.Map P.gd u, u ≫ f = g ∧ q.arr ≫ P.map.arr = v.arr ∧
      ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A),
        h.stave.atPt (u.app z) = w.atPt z := by
  let t : Labels L M d g := {
    atY := w.atPt
    map := w.base_atPt
    start z := congrArg (·.atPt z) start
    tip z := congrArg (·.atPt z) tip
  }
  obtain ⟨u, eq, read⟩ := O.receives t
  change ∀ {A} [PerfectRing _ p] (z : Z A), O.atY (u.app z) = w.atPt z at read
  have ug {A} (z : Z A) : f.app (u.app z) = g.app z :=
    congrArg (fun q => Space.Hom.app q z) eq
  let arr : H.arr ⟶ P.gd.arr :=
    pb.lift v.arr (H.src ≫ u) (by ext; simp [ug])
  have tg : arr ≫ P.gd.tgt = H.tgt ≫ u := by
    apply O.separates
    · ext A a
      change f.app (P.act (v.arr.app a) _ _) = f.app (u.app _)
      simp [ug]
    · intro A _ a
      change O.atY (P.act (v.arr.app a) (u.app _) _) = O.atY (u.app _)
      rw [h, read, read]
      apply Ribbon.ext
      funext i
      exact (w.v i).act a
  refine ⟨u, {
    arr := arr
    src _ := rfl
    tgt a := congrArg (fun q => Space.Hom.app q a) tg
    comp a b e := Subtype.ext (Prod.ext (v.comp a b e)
      (congrArg u.app (H.src_comp a b e)))
  }, eq, rfl, ?_⟩
  intro A _ z
  exact read z

end InTune
end Organ

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
