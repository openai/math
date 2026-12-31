module

public import OAI.NumberTheory.Langlands.UFrame.Raw
public import OAI.NumberTheory.Langlands.Wires.Sim

/-!
# Pouring matrix sequences

Operations on through matrices in a jar can be specified on sequences.
Use `jar_square` to verify naturality equations; the Shoes API also
allows composition and reindexing.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory.Langlands

open Depths Filter
open scoped Ac Topology

variable [Serre.Available.{0}] [DepthStepping.{0,0}]
variable {I : Type} (U : UFrame I) (P : I → Cloud)

local notation "WW" => U.jarW P

universe v
variable {N C : Ac.{v}} [Abel C] [Depths C] [Measured C]

structure Pour (V : Wires N C) (F : U.Spool P → N) (r : ℝ) where
  raw (X Y : U.Spool P) : U.JarRaw P X Y → V.Mat (F X) (F Y)
  one (X : U.Spool P) :
    raw X X (fun i => aid ((P i).W.wire (U.pass P i X))) = aid (V.wire (F X))
  seq (X Y Z : U.Spool P) (f : U.JarRaw P X Y) (g : U.JarRaw P Y Z) :
    raw X Z (fun i => f i ≫ₐ g i) = raw X Y f ≫ₐ raw Y Z g
  add (X Y : U.Spool P) (f g : U.JarRaw P X Y) :
    raw X Y (fun i => f i + g i) = raw X Y f + raw X Y g
  scale (X Y : U.Spool P) (f : U.JarRaw P X Y) (d : ℝ) :
    V.crk d (raw X Y f) = (WW).crk d (U.jarMat P X Y f) * r

variable [U.JarFractions P]

theorem jar_clears : Shoes.Clears (fun {X Y} (f : (WW).Mat X Y) =>
    ∃ g, U.jarMat P X Y g = f) := by
  intro X Y f
  obtain ⟨a,b,ha,e⟩ := JarFractions.fraction X Y f
  exact ⟨_,ha,⟨a,rfl⟩,⟨b,e.symm⟩⟩

section

variable {D : Ac} {F G : U.Spool P → D} {X Y : U.Spool P}

theorem jar_square (L : Shoes (fun X => (WW).wire X) F) (R : Shoes (fun X => (WW).wire X) G)
    (c : ∀ X, Mor (F X) (G X))
    (h : ∀ X Y f, L.send (U.jarMat P X Y f) ≫ₐ c Y = c X ≫ₐ R.send (U.jarMat P X Y f))
    (f : (WW).Mat X Y) :
    L.send f ≫ₐ c Y = c X ≫ₐ R.send f :=
  Shoes.square (U.jar_clears P) L R c (by rintro A B _ ⟨g,rfl⟩; exact h A B g) f

theorem jar_same (L R : Shoes (fun X => (WW).wire X) F)
    (h : ∀ X Y f, L.send (U.jarMat P X Y f) = R.send (U.jarMat P X Y f))
    (f : (WW).Mat X Y) :
    L.send f = R.send f :=
  Shoes.same (U.jar_clears P) L R (by rintro A B _ ⟨g,rfl⟩; exact h A B g) f

end

namespace Pour
variable {U P} {V : Wires N C} {F : U.Spool P → N} {r : ℝ} (q : U.Pour P V F r)

omit [U.JarFractions P] in
theorem raw_neg (X Y : U.Spool P) (f : U.JarRaw P X Y) :
    q.raw X Y (fun i => -f i) = -q.raw X Y f := by
  rw [← add_left_inj (q.raw X Y f), neg_add_cancel,
      ← add_left_inj (q.raw X Y f), zero_add, ← q.add, ← q.add]
  exact congrArg _ (funext fun i => by rw [neg_add_cancel, zero_add])

def sim : (WW).Sim V F r where
  Val {X Y} f g := ∃ a, U.jarMat P X Y a = f ∧ q.raw X Y a = g
  one X := ⟨_, U.jarMat_aid P X, q.one X⟩
  seq := by
    rintro X Y Z _ _ _ _ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩
    exact ⟨_, U.jarMat_seq P X Y Z f g, q.seq X Y Z f g⟩
  add := by
    rintro X Y _ _ _ _ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩
    exact ⟨_, U.jarMat_add P X Y f g, q.add X Y f g⟩
  neg := by
    rintro X Y _ _ ⟨f,rfl,rfl⟩
    exact ⟨_, U.jarMat_neg P X Y f, q.raw_neg X Y f⟩
  scale := by rintro X Y _ _ ⟨f,rfl,rfl⟩; exact q.scale X Y f
  clears := by
    intro X Y f
    obtain ⟨a,b,ha,e⟩ := JarFractions.fraction X Y f
    exact ⟨_,_,_,ha,⟨a,rfl,rfl⟩,⟨b,e.symm,rfl⟩⟩

def shoes : Shoes (fun X => (WW).wire X) (fun X => V.wire (F X)) :=
  q.sim.shoes

theorem send_raw (X Y : U.Spool P) (f : U.JarRaw P X Y) :
    q.shoes.send (U.jarMat P X Y f) = q.raw X Y f :=
  q.sim.sent ⟨_,rfl,rfl⟩

theorem crk_send {X Y : U.Spool P} (f : (WW).Mat X Y) (d : ℝ) :
    V.crk d (q.shoes.send f) = (WW).crk d f * r :=
  q.sim.crk_send ..

end Pour
end OAI.NumberTheory.Langlands.UFrame
