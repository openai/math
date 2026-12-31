module

public import OAI.NumberTheory.Langlands.Probe.Koszul
public import OAI.NumberTheory.Langlands.QFree.QMap

/-!
# Monomial Koszul cubes under coordinate changes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open CategoryTheory

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

namespace MonoLine

variable {d : ι → ℕ} {x y x' y' : MonoLine G d}

/-- Powers of an arrow. -/
abbrev pow (f : x ⟶ y) : (i : ι) → Fin (d i + 1) → G :=
  Monom.pow (x := x.level) (y := y.level) f

@[simp] theorem pow_id (x : MonoLine G d) : pow (𝟙 x) = 0 := rfl
@[simp] theorem pow_comp {z} (f : x ⟶ y) (g : y ⟶ z) :
    pow (f ≫ g) = pow f + pow g := rfl

theorem hom_ext {f g : x ⟶ y} (h : pow f = pow g) : f = g := Monom.ext h

theorem hom_heq {f : x ⟶ y} {g : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : pow f = pow g) : HEq f g := by
  subst hx hy
  exact heq_of_eq (hom_ext h)

theorem functor_ext {C : Type*} [Category* C] {F H : C ⥤ MonoLine G d}
    (ho : ∀ x, (F.obj x).level = (H.obj x).level)
    (hp : ∀ x y (f : x ⟶ y), pow (F.map f) = pow (H.map f)) : F = H :=
  Functor.hext (fun x => MonoLine.ext (ho x))
    (fun _ _ f => hom_heq (MonoLine.ext (ho _)) (MonoLine.ext (ho _)) (hp _ _ f))

end MonoLine

open Koszul

def monCube (d : ι → ℕ) (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h) :
    (Fin (d i + 1) → Bool) ⥤ MonoLine G d where
  obj s := ⟨level d x i h s⟩
  map f := edge d x i hh (fun j => (f j).le)
  map_id _ := show edge _ _ _ _ _ = _ from Subsingleton.elim _ _
  map_comp _ _ := (edge_comp _ _ _ _ _ _).symm

variable (d : ι → ℕ) (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h)

@[simp] theorem monCube_level (s) : ((monCube d x i hh).obj s).level = level d x i h s := rfl

@[simp] theorem monCube_pow_here {s t} (f : s ⟶ t) :
    MonoLine.pow ((monCube d x i hh).map f) i = weight d i h t - weight d i h s :=
  edge_pow_here d x i hh (fun j => (f j).le)

@[simp] theorem monCube_pow_away {s t} (f : s ⟶ t) {k} (w : k ≠ i) :
    MonoLine.pow ((monCube d x i hh).map f) k = 0 :=
  edge_pow_away d x i hh (fun j => (f j).le) w

theorem koszul_eq : koszul d x i hh = monCube d x i hh ⋙ QFree.inclusion := rfl

theorem koszul_map_eq {C : Type*} [Category* C] (F : MonoLine G d ⥤ C) :
    koszul d x i hh ⋙ QFree.map F = (monCube d x i hh ⋙ F) ⋙ QFree.inclusion := by
  refine Functor.hext (fun _ => rfl) (fun _ _ f => ?_)
  exact heq_of_eq (QFree.map_gen F _)

end OAI.NumberTheory.Langlands.Probe
