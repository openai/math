module

public import OAI.NumberTheory.Transcendence.Geo.Topos.OverSite

/-!
# Points represented by maps from a family of objects

We collect some API for `OverPoint` and lifts along a morphism.
In particular induction on a point together with a lift.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.OverPoint

universe u

variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {A : ι → C} {X Y Z : C}

variable (x : OverPoint A X)

theorem push_eq_iff (f g : X ⟶ Y) :
    x.push f = x.push g ↔ x.hom ≫ f = x.hom ≫ g := by
  simp [push]

/-- Canonical lift of an image. Use `induction x, t using Lift.induction`
to reduce a general lift to this form. -/
abbrev taut (f : X ⟶ Y) : (x.push f).Lift f := ⟨x.hom, rfl⟩

namespace Lift

variable {x} {f : Y ⟶ X} (t : x.Lift f)

abbrev up : OverPoint A Y := ⟨x.idx, t.hom⟩

@[simp] lemma push_up : t.up.push f = x := congrArg (OverPoint.mk x.idx) t.fac

@[simp] lemma hom_taut (y : OverPoint A Y) : (y.taut f).hom = y.hom := rfl

@[simp] lemma up_taut (y : OverPoint A Y) : (y.taut f).up = y := rfl

@[elab_as_elim]
def induction {motive : (x : OverPoint A X) → (t : x.Lift f) → Sort*}
    (taut : ∀ y : OverPoint A Y, motive _ (y.taut f))
    (x : OverPoint A X) (t : x.Lift f) : motive x t := by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change g ≫ f = hom at fac
  subst hom
  exact taut ⟨Ω, g⟩

def sigmaEquiv (f : Y ⟶ X) : (Σ x : OverPoint A X, Lift x f) ≃ OverPoint A Y where
  toFun p := p.2.up
  invFun y := ⟨_, y.taut f⟩
  left_inv := by
    rintro ⟨x, t⟩
    induction x, t using Lift.induction with | taut y => rfl
  right_inv _ := rfl

lemma up_injective : Function.Injective (up (x := x) (f := f)) := by
  intro t s h
  exact Sigma.mk.inj_iff.mp ((sigmaEquiv f).injective (a₁ := ⟨_, t⟩) (a₂ := ⟨_, s⟩) h)
    |>.2 |> eq_of_heq

instance [Mono f] : Subsingleton (x.Lift f) :=
  ⟨fun t s => Lift.ext ((cancel_mono f).mp (t.fac.trans s.fac.symm))⟩

/-- Map a lift through a triangle. -/
def post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) : x.Lift i where
  hom := t.hom ≫ g
  fac := by rw [Category.assoc, w, t.fac]

@[simp] lemma hom_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) :
    (t.post g w).hom = t.hom ≫ g := rfl

@[simp] lemma up_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) :
    (t.post g w).up = t.up.push g := rfl

variable {W : C} {i : Y ⟶ Z} {g : X ⟶ W} {p : Z ⟶ W}

/-- Map a lift through a square. -/
def map (w : CommSq i f p g) : (x.push g).Lift p where
  hom := t.hom ≫ i
  fac := by rw [Category.assoc, w.w, t.fac_assoc, push_hom]

@[simp] lemma hom_map (w : CommSq i f p g) : (t.map w).hom = t.hom ≫ i := rfl

@[simp] lemma up_map (w : CommSq i f p g) : (t.map w).up = t.up.push i := rfl

lemma map_bijective (h : IsPullback i f p g) :
    Function.Bijective (fun t : x.Lift f => t.map h.toCommSq) := by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l, h₁, h₂⟩ := h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l, h₂⟩, Lift.ext h₁⟩

def equiv (x : OverPoint A X) (h : IsPullback i f p g) : x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)

@[simp] lemma equiv_apply (h : IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq := rfl

end Lift

end OAI.NumberTheory.Transcendence.OverPoint
