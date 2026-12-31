module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.EavesCar
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll

/-!
# Passage between two testers by identity on raw matrices

`Crossing`: packet functors, reading matches, raw arrow promotion,
cube-nullity and inversion transfer. For overlap in evaluating stations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open _root_.CategoryTheory PIT DG Cube

variable {I : Type} {M : Machine I} {U : UFrame I} {D ι : Type} [AddCommGroup D]

/-- Inclusion at the level of presentations (arrows only, not yet the cube relations).
Results in a functor on packets (not claiming fully faithful). -/
structure Permit (P Q : Program M U D ι) : Prop where
  ok {p} : P.ok p → Q.ok p
  go {p q b f} : P.ok p → P.ok q → P.Go b p q f → Q.Go b p q f

namespace Permit
variable {P Q : Program M U D ι} (s : Permit P Q) {p q : P.Packet}

@[implicit_reducible] def widen (p : P.Packet) : Q.Packet := ⟨p.val, s.ok p.ok⟩

def send (f : p ⟶ q) : s.widen p ⟶ s.widen q :=
  Q.arrow _ _ (P.rep f)

lemma send_arrow {x} (h : P.Go false p.val q.val x) :
    s.send (P.arrow p q x) = Q.arrow _ _ x := by
  rw [send, ← sub_eq_zero, ← map_sub]
  exact Q.arrow_zero _ _ (s.go p.ok q.ok (P.go_rep_arrow_sub p q h))

@[implicit_reducible]
def functor : P.Packet ⥤ Q.Packet where
  obj := s.widen
  map := s.send
  map_id p := by rw [← P.arrow_id, send_arrow _ (.id _)]; exact Q.arrow_id _
  map_comp {p q r} f g := by
    rw [P.comp_eq f g]
    rw [send_arrow _ (.seq q.ok (P.go_rep f) (P.go_rep g))]
    exact (Q.arrow_comp (p := s.widen p) (q := s.widen q) (r := s.widen r)
      (s.go p.ok q.ok (P.go_rep f)) (s.go q.ok r.ok (P.go_rep g))).symm

instance : s.functor.Additive :=
  ⟨fun {p q} f g => show s.send _ = _ from by rw [send, map_add, map_add]; rfl⟩

variable {n : ℕ} {X : Board M D n}
include s

lemma runs (r : P.Runs X) : Q.Runs X :=
  ⟨fun _ => s.ok (r.ok _), fun _ => s.go (r.ok _) (r.ok _) (r.go _), r.comm⟩

lemma cube (r : P.Runs X) : r.cube ⋙ s.functor = (s.runs r).cube :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun v w _ =>
    heq_of_eq (s.send_arrow (p := r.cube.obj v) (q := r.cube.obj w) (r.go _))

lemma tile (h : ∀ X : Board M D n, P.cube X → Q.cube X) (t : P.Tile X) : Q.Tile X := by
  induction t with
  | root r g => exact .root (s.runs r) (h _ g)
  | wl r g _ i => exact .wl (s.runs r) (s.ok g) i

end Permit

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open _root_.CategoryTheory DG PIT Emission Supply Cube

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T) (π : (I → Tokens) → Prop)

/-- Packet testers, presented as programs. -/
abbrev nativeProgram := P.bill.edict.program
abbrev miniProgram := (P.x.eaves P.m P.U P.F).program
abbrev officialProgram := (stock P π).book

/-- The three comparisons, with full-free serving as target of two. -/
structure Crossing : Prop where
  left : Permit (miniProgram P) (nativeProgram P)
  right : Permit (miniProgram P) (officialProgram P free)
  up : Permit (officialProgram P π) (officialProgram P free)
  left_car : GoodCar (miniProgram P).test (small P).test left.functor
  right_car : GoodCar (miniProgram P).test (studio P free).test right.functor
  up_car : GoodCar (studio P π).test (studio P free).test up.functor
  mini_eq (i) {p q} (f : p ⟶ q) (a : (roll P free).live i (right.widen p))
    (b : (roll P free).live i (right.widen q)) :
    P.roll.map i (left.send f) = (roll P free).map i (right.send f)
  up_eq (i) {p q} (f : p ⟶ q) (a : (roll P free).live i (up.widen p))
    (b : (roll P free).live i (up.widen q)) :
    (roll P π).map i f = (roll P free).map i (up.send f)
  shared {p} (ok : (nativeProgram P).ok p) :
    (officialProgram P π).ok p ↔ π p.box.use
  go {p q f} (oq : (nativeProgram P).ok q) (h : (nativeProgram P).Go false p q f) :
    (officialProgram P π).Go false p q f
  seep {n} {X : Board P.M Idle n}
    (r : (nativeProgram P).Runs X) (s : (officialProgram P π).Runs X) :
    (small P).test.null (tot r.cube) → (studio P π).test.null (tot s.cube)
  inverts {p q f} (op : (nativeProgram P).ok p) (oq : (nativeProgram P).ok q)
    (a : (officialProgram P π).ok p) (b : (officialProgram P π).ok q)
    (h : (nativeProgram P).Go false p q f) :
    IsIso ((small P).test.gen.map ((nativeProgram P).arrow ⟨p, op⟩ ⟨q, oq⟩ f)) →
    IsIso ((studio P π).test.gen.map ((officialProgram P π).arrow ⟨p, a⟩ ⟨q, b⟩ f))

namespace Crossing

variable {P π} (h : Crossing P π)

@[implicit_reducible]
def miniMatch :
    ((small P).roll.via h.left.functor).Match
      ((studio P free).roll.via h.right.functor) where
  live := id
  iso _ _ _ := .refl _
  test i _ _ k b c :=
    (Category.comp_id _).trans ((h.mini_eq i k b c).trans (Category.id_comp _).symm)
  edge _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

@[implicit_reducible]
def upMatch :
    ((studio P π).roll.via (𝟭 _)).Match
      ((studio P free).roll.via h.up.functor) where
  live := id
  iso _ _ _ := .refl _
  test i _ _ k b c :=
    (Category.comp_id _).trans ((h.up_eq i k b c).trans (Category.id_comp _).symm)
  edge _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
