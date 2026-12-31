module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw

/-!
# Posture on a packet atom

For working without casts. Grade proof `g=x.g`, iso `E → x.aux`.
Identifies evaluation source as `v g ⊗ E` (note the order).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}
variable {x y z : Atom N G} {p q r : Pkt N G}

structure Posture (x : Atom N G) (g : G) (X : N) where
  deg : g = x.g
  aux : IsoA X x.aux

namespace Posture

variable (a : Posture x g X) (b : Posture y h Y)

@[instance_reducible]
def refl (x : Atom N G) : Posture x x.g x.aux := ⟨rfl,.refl _⟩

@[instance_reducible]
def mul (e : g + h = k) : Posture (x.mul y) k (X ⊗ₒ Y) :=
  ⟨e.symm.trans (congrArg₂ _ a.deg b.deg), a.aux.tensor b.aux⟩

@[instance_reducible]
def via (e : IsoA Y X) : Posture x g Y := ⟨a.deg,e.trans a.aux⟩

def castV (R : Graded N G) : IsoA (R.v g) (R.v x.g) :=
  a.deg.symm ▸ .refl _

def iso (R : Graded N G) : IsoA (R.v g ⊗ₒ X) (x.val R) :=
  ((a.castV R).tensor a.aux).trans (tBraid _ _)


theorem iso_same (e : IsoA X x.aux) :
    ((⟨rfl,e⟩ : Posture x x.g X).iso R).hom =
      R.v x.g ◁ₐ e.hom ≫ₐ (tBraid _ _).hom := rfl

theorem iso_via (e : IsoA Y X) :
    ((a.via e).iso R).hom = R.v g ◁ₐ e.hom ≫ₐ (a.iso R).hom := by
  rcases a with ⟨h,b⟩
  subst g
  rw [via, iso_same, iso_same]
  change _ ◁ₐ (e.hom ≫ₐ b.hom) ≫ₐ _ = _
  rw [wl_seq, Mor.seq_assoc]

@[simp] theorem iso_refl :
    ((refl x).iso R).hom = (tBraid _ _).hom := by
  rw [refl, iso_same]
  change _ ◁ₐ aid _ ≫ₐ _ = _
  simp

def read (f : Ent R A x y) : Mor (F (R.v g ⊗ₒ X)) (F (R.v h ⊗ₒ Y)) :=
  F.map (a.iso R).hom ≫ₐ f.eval ≫ₐ F.map (b.iso R).inv

end Posture

end OAI.NumberTheory.Langlands.LatticeModifications
