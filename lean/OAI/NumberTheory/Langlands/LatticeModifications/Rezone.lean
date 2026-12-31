module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Raw zone changes

Bookkeeping for moving and checking passivity (actual passive
representability) at the raw level. Shares an elementary logical relation
argument for matrix operations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

namespace Bench

structure Zone (B : Bench) where
  hit {X Y} : B.Arr X Y → B.Arr X Y → Prop
  pas {X Y} (f : Mor X Y) : hit (B.F.map f) (B.F.map f)
  add {X Y} {f g a b : B.Arr X Y} : hit f a → hit g b → hit (f+g) (a+b)
  seq {X Y Z} {f a : B.Arr X Y} {g b : B.Arr Y Z} :
    hit f a → hit g b → hit (f ≫ₐ g) (a ≫ₐ b)
  wl {X Y} {f a : B.Arr X Y} : hit f a → ∀ Z, hit (B.A.wl Z f) (B.A.wl Z a)
  wr {X Y} {f a : B.Arr X Y} : hit f a → ∀ Z, hit (B.A.wr f Z) (B.A.wr a Z)

namespace Zone

def placed (B : Bench) (r : B.S.Region) : Zone B where
  hit f _ := B.s.Supports r f
  pas := B.s.supports_passive r
  add h t := h.add t
  seq h t := h.seq t
  wl := Stored.Supports.wl
  wr := Stored.Supports.wr

def sent (B : Bench) (m : B.S.Move) : Zone B where
  hit f g := B.s.move m f = g
  pas := B.s.move_passive m
  add := by rintro _ _ _ _ _ _ rfl rfl; simp
  seq := by rintro _ _ _ _ _ _ _ rfl rfl; simp
  wl := by rintro _ _ _ _ rfl _; simp
  wr := by rintro _ _ _ _ rfl _; simp

def passive (B : Bench) : Zone B where
  hit f _ := ∃ a, B.F.map a = f
  pas f := ⟨f, rfl⟩
  add := by rintro _ _ _ _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨_, B.F.map_add f g⟩
  seq := by rintro _ _ _ _ _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨_, B.F.map_seq f g⟩
  wl := by rintro _ _ _ _ ⟨f, rfl⟩ Z; exact ⟨_, (B.A.wl_passive Z f).symm⟩
  wr := by rintro _ _ _ _ ⟨f, rfl⟩ Z; exact ⟨_, (B.A.wr_passive f Z).symm⟩

variable {B : Bench} {G : Type} [AddCommGroup G] {R : Graded B.N G}
    (z : Zone B) {g h : G} {X Y : B.N}
    {a b c : Atom B.N G} {p q : Pkt B.N G}

theorem zero : z.hit (0 : B.Arr X Y) 0 := by rw [← B.F.map_zero]; exact z.pas _

theorem sum {J : Type} [Fintype J] {f g : J → B.Arr X Y} (h : ∀ j, z.hit (f j) (g j)) :
    z.hit (∑ j, f j) (∑ j, g j) := by
  suffices ∀ s : Finset J, z.hit (∑ j ∈ s, f j) (∑ j ∈ s, g j) from this _
  classical
  intro s
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using z.zero
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using z.add (h j) ih

theorem regrade {f t : Car R B.A g X Y} (e : g=h) (hf : z.hit f.arr t.arr) :
    z.hit (f.regrade e).arr (t.regrade e).arr := by subst e; exact hf

theorem ofEq (e : a.g=b.g) {f t : B.Arr a.aux b.aux} (hf : z.hit f t) :
    z.hit (Ent.ofEq R B.A e f).arr (Ent.ofEq R B.A e t).arr :=
  z.regrade _ (z.seq hf (z.pas _))

theorem ent_seq {f f' : Ent R B.A a b} {t t' : Ent R B.A b c} (hf : z.hit f.arr f'.arr)
    (ht : z.hit t.arr t'.arr) : z.hit (f.seq t).arr (f'.seq t').arr :=
  z.seq hf (z.seq (z.wr ht _) (z.pas _))

theorem whiskL {f t : Car R B.A g X Y} (hf : z.hit f.arr t.arr) (Z : B.N) :
    z.hit (f.whiskL Z).arr (t.whiskL Z).arr :=
  z.seq (z.wl hf _) (z.pas _)

theorem whiskR {f t : Car R B.A g X Y} (hf : z.hit f.arr t.arr) (Z : B.N) :
    z.hit (f.whiskR Z).arr (t.whiskR Z).arr :=
  z.seq (z.pas _) (z.seq (z.whiskL hf Z) (z.pas _))

def Has (f t : Mat R B.A p q) := ∀ j k, z.hit (f.at j k).arr (t.at j k).arr

variable {z} {f t : Mat R B.A p q}

theorem Has.wl (h : z.Has f t) (r : Pkt B.N G) : z.Has (f.wl r) (t.wl r) := by
  rintro ⟨k, i⟩ ⟨l, j⟩
  by_cases e : k=l
  · subst l
    rw [Mat.wl_same, Mat.wl_same]
    exact z.regrade _ (z.whiskL (h i j) _)
  · rw [Mat.wl_ne (e := e), Mat.wl_ne (e := e)]
    exact z.zero

theorem Has.wr (h : z.Has f t) (r : Pkt B.N G) : z.Has (f.wr r) (t.wr r) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  by_cases e : k=l
  · subst l
    rw [Mat.wr_same, Mat.wr_same]
    exact z.regrade _ (z.whiskR (h i j) _)
  · rw [Mat.wr_ne (e := e), Mat.wr_ne (e := e)]
    exact z.zero

end Zone

variable (B : Bench) {G : Type} [AddCommGroup G] {R : Graded B.N G}

def blowCar {g} {X Y} (m : B.S.Move) (f : Car R B.A g X Y) : Car R B.A g X Y :=
  .mk (B.s.move m f.arr)

def blowMat {p q} (m : B.S.Move) (f : Mat R B.A p q) : Mat R B.A p q :=
  fun i j => B.blowCar m (f.at i j)

end Bench

open PIT Bench

variable {I : Type} {M : Machine I} {i : I}
  {p q : Pkt (M.N i) Grade} {z : Zone (M.bench i)} {f t : Mat (M.R i) (M.bench i).A p q}

theorem Bench.Zone.Has.fire (h : z.Has f t) : z.hit (M.fire i f) (M.fire i t) :=
  z.sum fun j => z.sum fun k =>
    z.seq (z.pas _) (z.seq (z.seq (z.wr (h j k) _) (z.pas _)) (z.pas _))

theorem PIT.Machine.move_fire (m : (M.bench i).S.Move)
    (f : Mat (M.R i) (M.bench i).A p q) :
    (M.bench i).s.move m (M.fire i f) = M.fire i ((M.bench i).blowMat m f) :=
  Zone.Has.fire (z := Zone.sent _ m) fun _ _ => rfl

end OAI.NumberTheory.Langlands.LatticeModifications
