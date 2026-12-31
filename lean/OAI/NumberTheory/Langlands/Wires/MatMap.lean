module

public import OAI.NumberTheory.Langlands.Wires.ThroughDefs

/-!
# Maps on through matrices

An additive functor on through matrices over a wire functor.
Length-scaling condition at all widths. Extension to the window categories.

This file gives the definitions and the statement `Wires.ExtensionKit`
of the extension theorem for rich sources.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac

universe u v w

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
variable {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
variable {L E : Ac.{w}} [Abel E] [Depths E] [Measured E]

/-- Additive extension of a passive functor to through matrices. -/
structure MatMap (W : Wires N C) (V : Wires M D) (F : AF N M) where
  app {X Y} : W.Mat X Y → V.Mat (F X) (F Y)
  app_wire {X Y} (a : Mor X Y) : app (W.wire.map a) = V.wire.map (F.map a)
  app_seq {X Y Z} (a : W.Mat X Y) (b : W.Mat Y Z) : app (a ≫ₐ b) = app a ≫ₐ app b
  app_add {X Y} (a b : W.Mat X Y) : app (a + b) = app a + app b

variable {W : Wires N C} {V : Wires M D} {U : Wires L E}
variable {F : AF N M} {G : AF M L} {X Y : N}

namespace MatMap

@[ext]
theorem ext {f g : W.MatMap V F} (h : ∀ {X Y} (a : W.Mat X Y), f.app a = g.app a) : f = g := by
  cases f; cases g; congr 1
  funext _ _ a; exact h a

variable (f : W.MatMap V F)

attribute [simp] app_wire app_seq app_add

@[simp]
theorem app_aid (X : N) : f.app (aid (W.wire X)) = aid (V.wire (F X)) := by
  rw [← W.wire.map_aid, app_wire, AF.map_aid, AF.map_aid]

def functor : AF W.int V.int where
  obj X := V.wire (F X)
  map {X Y} := f.app (X := X) (Y := Y)
  map_aid := f.app_aid
  map_seq {X Y Z} := f.app_seq (X := X) (Y := Y) (Z := Z)
  map_add {X Y} := f.app_add (X := X) (Y := Y)

@[simp]
theorem app_zero (X Y : N) : f.app (0 : W.Mat X Y) = 0 :=
  f.functor.map_zero (W.wire X) (W.wire Y)

@[simp]
theorem app_neg (a : W.Mat X Y) : f.app (-a) = - f.app a :=
  f.functor.map_neg a

@[simp]
theorem app_sub (a b : W.Mat X Y) : f.app (a - b) = f.app a - f.app b :=
  f.functor.map_sub a b

protected def id (W : Wires N C) : W.MatMap W (.id N) where
  app a := a
  app_wire _ := rfl
  app_seq _ _ := rfl
  app_add _ _ := rfl

def seq (g : V.MatMap U G) : W.MatMap U (F.seq G) where
  app a := g.app (f.app a)
  app_wire a := by rw [app_wire, app_wire]; rfl
  app_seq a b := by rw [app_seq, app_seq]
  app_add a b := by rw [app_add, app_add]

@[simp]
theorem id_app (a : W.Mat X Y) : (MatMap.id W).app a = a := rfl

@[simp]
theorem seq_app (g : V.MatMap U G) (a : W.Mat X Y) : (f.seq g).app a = g.app (f.app a) := rfl

/-- All-width rank scaling. -/
def Scales (r : ℝ) : Prop :=
  ∀ d ⦃X Y⦄ (a : W.Mat X Y),
    (len D).rk (V.coeff (f.app a) d) = (len C).rk (W.coeff a d) * r

theorem scales_id (W : Wires N C) : (MatMap.id W).Scales 1 :=
  fun _ _ _ _ => (mul_one _).symm

theorem Scales.seq {f : W.MatMap V F} {g : V.MatMap U G} {r s}
    (hf : f.Scales r) (hg : g.Scales s) : (f.seq g).Scales (r * s) := by
  intro d X Y a
  change (len E).rk (U.coeff (g.app (f.app a)) d) = _
  rw [hg, hf, mul_assoc]

/-- Extension to an exact functor on windows with comparison isomorphisms. -/
structure Extension where
  fn : AF C D
  e (d) (X : N) : IsoA (fn (W.eval d X)) (V.eval d (F X))
  coeff (d) {X Y} (a : W.Mat X Y) :
    fn.map (W.coeff a d) ≫ₐ (e d Y).hom = (e d X).hom ≫ₐ V.coeff (f.app a) d
  down {d c : ℝ} (h : c ≤ d) (X : N) :
    fn.map (W.down h X) ≫ₐ (e c X).hom = (e d X).hom ≫ₐ V.down h (F X)
  exact : fn.Exact

namespace Extension

variable {f} (K : f.Extension)

theorem eval (d) (a : Mor X Y) :
    K.fn.map ((W.eval d).map a) ≫ₐ (K.e d Y).hom =
      (K.e d X).hom ≫ₐ (V.eval d).map (F.map a) := by
  rw [← W.coeff_wire, K.coeff, app_wire, coeff_wire]

def compare (d) : AI ((W.eval d).seq K.fn) (F.seq (V.eval d)) where
  app := K.e d
  natural := K.eval d

/-- Action on width cuts. -/
def sub {d} (p : Sb (W.eval d X)) : Sb (V.eval d (F X)) :=
  (K.e d X).hom.push (K.fn.sub p)

/-- Action on arrows (also between windows at different widths). -/
def arr {d c} (a : Mor (W.eval d X) (W.eval c Y)) :
    Mor (V.eval d (F X)) (V.eval c (F Y)) :=
  (K.e d X).inv ≫ₐ K.fn.map a ≫ₐ (K.e c Y).hom

@[simp]
theorem arr_coeff (d) (a : W.Mat X Y) : K.arr (W.coeff a d) = V.coeff (f.app a) d := by
  rw [arr, K.coeff, IsoA.inv_hom_seq]

@[simp]
theorem arr_down {d c} (h : c ≤ d) (X : N) : K.arr (W.down h X) = V.down h (F X) := by
  rw [arr, K.down, IsoA.inv_hom_seq]

end Extension
end MatMap

/-- Interface to extension of matrix maps. -/
class ExtensionKit : Prop where
  existence {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
      {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
      {W : Wires N C} {V : Wires M D} [W.Rich]
      {F} (f : W.MatMap V F) {r} (h : f.Scales r) :
    Nonempty f.Extension
  properties {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
      {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
      {W : Wires N C} {V : Wires M D} [W.Rich]
      {F} {f : W.MatMap V F} (H : f.Extension) :
    (∀ {r}, f.Scales r → ∀ P, len D (H.fn P) = len C P * r) ∧
    (∀ t P, H.fn.sub (Depths.D t P) = Depths.D t (H.fn P)) ∧
    (∀ (J : f.Extension) d X (p : Sb (W.eval d X)), H.sub p = J.sub p)
  presents {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
      (W : Wires N C) [W.Rich] (d) (X : N) :
    (∀ Y (a : Mor (W.eval d X) (W.eval d Y)), ∃ f, W.coeff f d = a) ∧
    (∀ p : Sb (W.eval d X), ∃ Y, ∃ f : W.Mat Y X, (W.coeff f d).range = p)

section
variable (W) [ExtensionKit.{u,u}] [W.Rich]

theorem X_coeff_surj {d} (a : Mor (W.eval d X) (W.eval d Y)) :
    ∃ f, W.coeff f d = a :=
  (ExtensionKit.presents.{u,u} W d X).1 Y a

theorem X_range_surj {d} (p : Sb (W.eval d X)) :
    ∃ Y, ∃ f : W.Mat Y X, (W.coeff f d).range = p :=
  (ExtensionKit.presents.{u,u} W d X).2 p

end

namespace MatMap

variable [ExtensionKit.{u,v}] [W.Rich]

def extend (f : W.MatMap V F) {r} (h : f.Scales r) : f.Extension :=
  (ExtensionKit.existence f h).some

namespace Extension

variable {f : W.MatMap V F} (K : f.Extension)

theorem len_fn {r} (h : f.Scales r) (P : C) : len D (K.fn P) = len C P * r :=
  (ExtensionKit.properties K).1 h P

theorem depth (t) (P : C) : K.fn.sub (Depths.D t P) = Depths.D t (K.fn P) :=
  (ExtensionKit.properties K).2.1 t P

theorem sub_unique (J : f.Extension) {d} (p : Sb (W.eval d X)) : K.sub p = J.sub p :=
  (ExtensionKit.properties K).2.2 J d X p

end Extension
end MatMap

end OAI.NumberTheory.Langlands.Wires
