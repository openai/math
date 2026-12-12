module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Reynolds

/-!
# Pool realization of Reynolds projection (§D4)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology SurfaceEnergy
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena
open scoped Alphabet

section
variable [Digit]

/-- Translation group with a finite pool. -/
structure Fan (X : Type) [AddCommGroup X] where
  Y : Type
  [alphabet : Alphabet Y]
  G : Type
  [fin : Finite G]
  [grp : AddCommGroup G]
  ctl : G →+ (Y → X)

attribute [instance] Fan.alphabet Fan.fin Fan.grp

namespace Fan

variable {A : Arena} {X X' : Type} [AddCommGroup X] [AddCommGroup X']

def fixed (p : Fan X) : Set (A (p.Y × X)) :=
  {z | ∀ g, run (shear (p.ctl g)) z = z}

def gusts (p : Fan X) (u : ℝ) (x : A X) (g : p.G) : A (p.Y × X) :=
  run (shear (p.ctl g)) (A.anchor p.Y u ⊠ x)

def spin (p : Fan X) (u : ℝ) (x : A X) : A (p.Y × X) :=
  av (p.gusts u x)

/-- Place the group on a bigger pool. -/
@[implicit_reducible] def plus (p : Fan X) {Z Y : Type} [Alphabet Y] (e : Y ≃ Z × p.Y) : Fan X where
  Y := Y
  G := p.G
  ctl := {
    toFun := fun g y => p.ctl g (e y).2
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }

def layout {Z Y P : Type} (e : Y ≃ Z × P) (T : Type) :
    Y × T ≃ Z × P × T :=
  (e.prodCongr (Equiv.refl T)).trans (Equiv.prodAssoc ..)

def place {Z Y P T : Type} [Alphabet Z] (e : Y ≃ Z × P) (u : ℝ)
    (w : A (P × T)) : A (Y × T) :=
  run (layout e T).symm (A.anchor Z u ⊠ w)

/-- Separate groups acting on a product. -/
@[implicit_reducible] def pair (p : Fan X) (q : Fan X') : Fan (X × X') where
  Y := p.Y × q.Y
  G := p.G × q.G
  ctl := {
    toFun := fun g y => (p.ctl g.1 y.1, q.ctl g.2 y.2)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp }

@[implicit_reducible] def full (X : Type) [AddCommGroup X] [Alphabet X] (Y : Type) [Alphabet Y] : Fan X where
  Y := Y
  G := Y → X
  ctl := AddMonoidHom.id _

@[implicit_reducible] def row (X : Type) [AddCommGroup X] [Alphabet X] (m : ℕ) : Fan X :=
  full X (Fin m → X)

/-- Convergence in the sense of finite-pool comparisons. -/
def Converge (p : ℕ → Fan X) (u : ℝ) (x : A X) : Prop :=
  Tendsto (fun m =>
    dist ((p m).spin u x) (A.anchor (p m).Y u ⊠ reynolds u x)) atTop (𝓝 0)

structure Sound (A : Arena) (u : ℝ) (p : Fan X) : Prop where
  projects (x : A X) : Projects p.fixed (A.anchor p.Y u ⊠ x) (p.spin u x)
  plus {Z Y : Type} [Alphabet Z] [Alphabet Y] (e : Y ≃ Z × p.Y) (x : A X) :
    (p.plus e).spin u x = place e u (p.spin u x)
  distance {Z Y : Type} [Alphabet Z] [Alphabet Y] (e : Y ≃ Z × p.Y) (x y : A X) :
    dist ((p.plus e).spin u x) (A.anchor Y u ⊠ y) =
      dist (p.spin u x) (A.anchor p.Y u ⊠ y)
  paired {X' : Type} [AddCommGroup X'] (q : Fan X') (x : A X) (x' : A X') :
    (p.pair q).spin u (x ⊠ x') = run (Equiv.prodProdProdComm ..)
      (p.spin u x ⊠ q.spin u x')
  contains {x : A X} (h : Upper u x) : A.anchor p.Y u ⊠ x ∈ p.fixed
  lower {l : ℝ} (h : l ≤ u) {x : A X} (hx : Lower l x) :
    (∀ g, Lower l (p.gusts u x g)) ∧ Lower l (p.spin u x)

structure FullSound (A : Arena) (u : ℝ) (X : Type) [AddCommGroup X] [Alphabet X]
    (Y : Type) [Alphabet Y] : Prop where
  pool_eq (x : A X) : pool u x Y = (full X Y).spin u x
  invariant (σ : Equiv.Perm Y) (x : A X) :
    run (σ.prodCongr (Equiv.refl X)) (pool u x Y) = pool u x Y
  normalizes (σ : Equiv.Perm Y) (f : Y → X) :
    (shear f).trans (σ.prodCongr (Equiv.refl X)) =
      (σ.prodCongr (Equiv.refl X)).trans (shear (f ∘ σ.symm))

structure Realization (A : Arena) (u : ℝ) (X : Type) [AddCommGroup X] [Alphabet X] :
    Prop where
  projects (x : A X) : Projects {y | Upper u y} x (reynolds u x)
  colder {t : ℝ} (h : t ≤ u) (x : A X) :
    Upper u (A.anchor X t) ∧ dist (reynolds u x) (A.anchor X t) ≤ dist x (A.anchor X t)
  sound (p : Fan X) : Sound A u p
  full (Y : Type) [Alphabet Y] : FullSound A u X Y
  repeated (x : A X) : Converge (row X) u x
  paired {X' : Type} [AddCommGroup X'] [Alphabet X'] (x : A (X × X')) :
    Converge (fun m => (row X m).pair (row X' m)) u x

end Fan

end

class Baffle : Prop where
  law [Digit] (A : Arena) : ReynoldsLaw A
  realization [Digit] (A : Arena) (u : ℝ) (X : Type) [AddCommGroup X] [Alphabet X] :
    Fan.Realization A u X

end OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds
