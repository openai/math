module

public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.Transcendence.Geo.Along.Naive
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD

/-!
# Algebraic frames of de Rham cohomology in families

We work with Cell (therefore also with pairs). To specify de Rham sections
we allow roofs: a relative-cell map inducing isomorphism on cohomology
of fibers in a given degree, and classes from ordinary relative de Rham
hypercohomology there. This permits standard resolution and Čech recipes.

* `Fiber X t`: a fiber (cartesian Cell base change).
* `DChart X i`: a computing chart.
* `DFrame X i n`: an algebraic frame, given in some computing chart.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Module

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Cell

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable {X Y Z : Cell (SchFT A)} {t : A →+* B} {u : B →+* C}

/-- A base change of a cell. -/
structure Fiber (X : Cell (SchFT A)) (t : A →+* B) where
  cell : Cell (SchFT B)
  π : Along cell X (Sp.map t)
  cart : π.IsCart

namespace Fiber

abbrev std (X : Cell (SchFT A)) (t : A →+* B) : Fiber X t :=
  ⟨_, X.bc _, isCart_bc _ _⟩

abbrev id (X : Cell (SchFT A)) : Fiber X (RingHom.id A) :=
  ⟨X, (Along.id X).cast Sp.map_id.symm, (Along.isCart_id X).cast _⟩

variable (x : Fiber X t) (y : Fiber Y t) (z : Fiber Z t)

def map (f : X ⟶ Y) : x.cell ⟶ y.cell :=
  y.cart.vertLift (x.π.rcomp f)

lemma comm (f : X ⟶ Y) : x.π.Comm y.π (x.map y f) f :=
  y.cart.comm_vertLift_rcomp x.π f

lemma map_eq {a : x.cell ⟶ y.cell} {f : X ⟶ Y} (h : x.π.Comm y.π a f) :
    x.map y f = a :=
  (x.comm y f).unique h y.cart

@[simp] lemma map_id : x.map x (𝟙 X) = 𝟙 _ :=
  x.map_eq x (Along.comm_id _)

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    x.map z (f ≫ g) = x.map y f ≫ y.map z g :=
  x.map_eq z ((x.comm y f).comp (y.comm z g))

instance (f : X ⟶ Y) [IsIso f] : IsIso (x.map y f) :=
  (x.comm y f).isIso x.cart y.cart

lemma std_map (f : X ⟶ Y) :
    (std X t).map (std Y t) f = bchMap _ f :=
  map_eq _ _ (Along.comm_bc ..)

lemma id_map (f : X ⟶ Y) :
    (id X).map (id Y) f = f :=
  map_eq _ _ ((Along.comm_refl f).cast _)

lemma square (u : B →+* C) (t : A →+* B) {v : A →+* C} (e : u.comp t = v) :
    Sp.map u ≫ Sp.map t = Sp.map v :=
  (Sp.map_comp ..).symm.trans (congrArg _ e)

abbrev comp' (x' : Fiber x.cell u) (v : A →+* C) (e : u.comp t = v) : Fiber X v :=
  ⟨x'.cell, x'.π.comp' x.π _ (square _ _ e), x'.cart.comp' x.cart _ _⟩

abbrev comp (x' : Fiber x.cell u) : Fiber X (u.comp t) :=
  x.comp' x' _ rfl

lemma comp'_map (x' : Fiber x.cell u) (y' : Fiber y.cell u)
    (v : A →+* C) (e : u.comp t = v) (f : X ⟶ Y) :
    (x.comp' x' v e).map (y.comp' y' v e) f = x'.map y' (x.map y f) :=
  map_eq _ _ ((x'.comm y' _).trans' (x.comm y f) _ _)

lemma comp_map (x' : Fiber x.cell u) (y' : Fiber y.cell u) (f : X ⟶ Y) :
    (x.comp x').map (y.comp y') f = x'.map y' (x.map y f) :=
  comp'_map ..

/-- Regard the longer map as a composite, without changing its cell. -/
abbrev lift {v : A →+* C} (x' : Fiber X v) (u : B →+* C) (e : u.comp t = v) :
    Fiber x.cell u :=
  ⟨x'.cell, x.cart.lift x'.π _ (square _ _ e), x.cart.isCart_lift x'.cart _ _⟩

lemma comp'_lift {v : A →+* C} (x' : Fiber X v) (u : B →+* C) (e : u.comp t = v) :
    x.comp' (x.lift x' u e) v e = x' := by
  cases x'
  simp [comp', lift]

end Fiber

variable {K L : Type} [Field K] [Field L] {t : A →+* K} {i : ℤ}

structure DChart (X : Cell (SchFT A)) (i : ℤ) where
  roof : Cell (SchFT A)
  map : roof ⟶ X
  computes {K : Type} [Field K] (s : K →+* ℂ) {t : A →+* K}
    (x : Fiber X t) (y : Fiber roof t) :
    Function.Bijective (pullD i (y.map x map))

/-- A frame valid over the whole given stratum. -/
structure DFrame (X : Cell (SchFT A)) (i : ℤ) (n : Type) where
  d {K : Type} [Field K] (s : K →+* ℂ) {t : A →+* K} (x : Fiber X t) :
    Basis n K (x.cell.HD i)
  lifted : ∃ (chart : DChart X i) (η : n → chart.roof.HN i),
    ∀ {K : Type} [Field K] (s : K →+* ℂ) {t : A →+* K}
      (x : Fiber X t) (y : Fiber chart.roof t) (j : n),
    pullD i (y.map x chart.map) (d s x j) =
    y.cell.fromN i (y.π.pullN i (η j))

namespace DChart

lemma trivialComputes {K : Type} [Field K] (_s : K →+* ℂ) {t : A →+* K}
    (x y : Fiber X t) : Function.Bijective (pullD i (y.map x (𝟙 X))) :=
  pullD_bijective_of_isIso ..

def self (X : Cell (SchFT A)) (i : ℤ) : DChart X i :=
  ⟨X, 𝟙 _, trivialComputes⟩

def restrict {u : A →+* B} (c : DChart X i) (x : Fiber X u) (y : Fiber c.roof u) :
    DChart x.cell i :=
  ⟨y.cell, y.map x c.map, fun s _ x' y' =>
    y.comp_map x y' x' c.map ▸ c.computes s (x.comp x') (y.comp y')⟩

end DChart

namespace DFrame
variable {n m : Type} (d : DFrame X i n)

def reindex (e : n ≃ m) : DFrame X i m where
  d s _ x := (d.d s x).reindex e
  lifted := by
    obtain ⟨c,η,h⟩ := d.lifted
    exact ⟨c, η ∘ e.symm, by intros; simpa [Function.comp] using h ..⟩

def restrict {u : A →+* B} (x : Fiber X u) :
    DFrame x.cell i n where
  d s _ x' := d.d s (x.comp x')
  lifted := by
    obtain ⟨c,η,h⟩ := d.lifted
    let y := Fiber.std c.roof u
    refine ⟨c.restrict x y, fun j => y.π.pullN i (η j), ?_⟩
    intro K _ s t x' y' j
    have := h s (x.comp x') (y.comp y') j
    rw [Fiber.comp_map y x y' x' c.map] at this
    exact this.trans (congrArg _ (y.π.pullN_comp y'.π _))

lemma comp'_d (s : K →+* ℂ) (x : Fiber X t)
    {u : K →+* L} (s' : L →+* ℂ) (x' : Fiber x.cell u)
    (v : A →+* L) (e : u.comp t = v) (j : n) :
    d.d s' (x.comp' x' v e) j = x'.π.pullD i (d.d s x j) := by
  obtain ⟨c,η,h⟩ := d.lifted
  let y := Fiber.std c.roof t
  let y' := Fiber.std y.cell u
  apply (c.computes s' (x.comp' x' v e) (y.comp' y' v e)).1
  rw [h, Fiber.comp'_map, (y'.comm x' _).pullD, h, y'.π.pullD_fromN]
  exact congrArg _ (y.π.pullN_comp' y'.π v (Fiber.square _ _ e) _)

lemma d_congr (s s' : K →+* ℂ) (x : Fiber X t) :
    d.d s x = d.d s' x := by
  obtain ⟨c,η,h⟩ := d.lifted
  let y := Fiber.std c.roof t
  ext j
  apply (c.computes s x y).1
  rw [h,h]

end DFrame

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
