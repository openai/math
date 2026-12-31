module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge

/-!
# Moving storage positions on yards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac


section
variable {S : Store.{0}} {N C : Ac.{0}} [Tensor N] {F : AF N C}
variable {A : Active F} (D : Stored S A) (m : S.Move)
variable {G : Type} [AddCommGroup G] {R : Graded N G} {g h : G} {X Y : N}

/-- Move a single carrier. -/
def moveCar (f : Car R A g X Y) : Car R A g X Y :=
  .mk (D.move m f.arr)

lemma moveCar_zero : moveCar D m (0 : Car R A g X Y) = 0 :=
  D.move_zero ..

lemma moveCar_add (f a : Car R A g X Y) :
    moveCar D m (f + a) = moveCar D m f + moveCar D m a :=
  D.move_add ..

lemma moveCar_regrade (f : Car R A g X Y) (e : g = h) :
    moveCar D m (f.regrade e) = (moveCar D m f).regrade e := by cases e; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma moveCar_pure (R : Graded N G) (f : Mor (F X) (F Y)) :
    moveCar D m (.pure R A f) = .pure R A (D.move m f) := by
  simp [moveCar,Car.pure,Car.arr,Car.mk]

variable {x y z : Atom N G}

lemma moveCar_id (R : Graded N G) : moveCar D m (Ent.id R A x) = Ent.id R A x := by
  unfold Ent.id Ent.ofEq
  rw [moveCar_regrade, moveCar_pure, D.move_aid]

set_option backward.isDefEq.respectTransparency.types false in
lemma moveCar_seq (f : Ent R A x y) (a : Ent R A y z) :
    moveCar D m (f.seq a) = Ent.seq (moveCar D m f) (moveCar D m a) := by
  simp [moveCar,Ent.seq,Car.thenTo,Car.act,Car.arr,Car.mk]

end

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}
variable {r s : Region M}

/-- A mover into a prescribed region (no fixing required). -/
structure Tilt (U : UFrame I) (s : Region M) where
  move (i) : (M.bench i).S.Move
  lands : ∀ᶠ i in U.f, (M.bench i).S.act (move i) ⊤ ≤ s i

namespace Tilt
variable {p q : Grain M.N → Prop}
variable (m : Tilt U s) (h : p ≤ q)

def push (v : Viewer M) {i x y} (f : Stream v x y i) : Stream v x y i :=
  moveCar (v.lamp i).eye.store (m.move i) f

variable {a b : Yard U v r p}

def map (f : a ⟶ b) :
    (⟨a.grain,h _ a.grown⟩ : Yard U v s q) ⟶ ⟨b.grain,h _ b.grown⟩ :=
  Yard.hom _ _ (fun i => m.push v (Yard.year f i)) (by
    filter_upwards [m.lands, Yard.safe f] with i e w
    have support := (v.lamp i).eye.store.supports_move (m.move i) (Yard.year f i).arr
    refine ⟨support.mono e,fun g => ?_⟩
    rw [w.thin g]
    exact moveCar_zero ..)

lemma year_map (f : a ⟶ b) :
    ∀ᶠ i in U.f, Yard.year (m.map h f) i = m.push v (Yard.year f i) :=
  Yard.year_hom ..

@[instance_reducible]
def shift : Yard U v r p ⥤ Yard U v s q where
  obj a := ⟨a.grain,h _ a.grown⟩
  map := m.map h
  map_id a := by
    apply Yard.year_ext
    filter_upwards [m.year_map h (𝟙 a), Yard.year_id a,
      Yard.year_id (⟨a.grain,h _ a.grown⟩ : Yard U v s q)] with i w x y
    rw [w,x,y]
    exact moveCar_id ..
  map_comp f g := by
    apply Yard.year_ext
    filter_upwards [m.year_map h (f ≫ g), Yard.year_comp f g, m.year_map h f,
      m.year_map h g, Yard.year_comp (m.map h f) (m.map h g)] with i w x y z t
    rw [w,x,t,y,z]
    exact moveCar_seq ..

lemma year_shift (f : a ⟶ b) :
    ∀ᶠ i in U.f, Yard.year ((m.shift h).map f) i = m.push v (Yard.year f i) :=
  m.year_map h f

instance : (m.shift (v:=v) (r:=r) h).Additive where
  map_add {X Y} {f g} := by
    apply Yard.year_ext
    filter_upwards [m.year_shift h (f + g), Yard.year_add f g, m.year_shift h f,
      m.year_shift h g, Yard.year_add ((m.shift h).map f) ((m.shift h).map g)] with i w x y z t
    rw [w,x,t,y,z]
    exact moveCar_add ..

end Tilt
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
