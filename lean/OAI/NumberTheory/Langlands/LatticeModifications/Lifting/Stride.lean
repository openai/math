module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.API

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesTilt
public import OAI.CategoryTheory.Langlands.AbTilt.Aperture

/-!
# Geometric scene

One experiment's arithmetic slab windows. The `Scene` and its
`Good` and `Pays` properties interface between

* the geometric construction by aggregation of levels through
  slope heat,
* the law lift via endpoint potentials, assuming a supply of scenes
  on amplifications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

variable (R : Arith)

/-- One positive unit step for the heat walk, of slope width k. -/
structure Stride where
  k : ℝ
  B : AF R.C R.C
  exact : B.Exact
  rk X : R.rk (B X) = R.rk X
  deg X : R.deg (B X) = R.deg X + k * R.rk X
  call s X : R.call (s+k) (B X) = R.call s X
  j X : Mor X (B X)
  nat {X Y} (f : Mor X Y) : j X ≫ₐ B.map f = f ≫ₐ j Y
  slide X Y : IsoA (B (X ⊗ₒ Y)) (B X ⊗ₒ Y)
  slide_nat {X Y} (f : Mor X Y) (Z) :
    B.map (f ⊗ₐ aid Z) ≫ₐ (slide Y Z).hom =
      (slide X Z).hom ≫ₐ (B.map f ⊗ₐ aid Z)
  j_slide X Y : j (X ⊗ₒ Y) ≫ₐ (slide X Y).hom = j X ⊗ₐ aid Y

variable {R} [Compatible R] {t : R.SlopeTilt}

namespace Stride
variable (s : Stride R) {X Y T : R.C}

def Band (D : R.C) : Prop := SlopeGE 0 D ∧ SlopeLE s.k D

def Across (x : Mor X T) (y : Mor Y T) (a : Mor (s.B X) Y) : Prop :=
  a ≫ₐ y ≫ₐ s.j T = s.B.map x

/-- One possible right step, losing in a band. -/
def Ahead (x : Mor X T) (y : Mor Y T) : Prop :=
  ∃ a, s.Across x y a ∧ a.Epic ∧ s.Band a.ker.obj

/-- One possible left step (from x at right to y at left). -/
def Behind (x : Mor X T) (y : Mor Y T) : Prop :=
  ∃ a, s.Across y x a ∧ a.Monic ∧ s.Band a.range.quot

def Rise (u v : Sb (t.cut T)) : Prop := s.Ahead (t.out u) (t.out v)

def Fall (u v : Sb (t.cut T)) : Prop := s.Behind (t.out u) (t.out v)

end Stride

open Walk

@[ext]
structure Site where
  w : Node
  i : ℕ
  le : i ≤ w.depth

namespace Site

def atNode (w : Node) : Site :=
  ⟨w,w.a,w.add ▸ Nat.le_add_right ..⟩

def plus (z : Site) : Site :=
  if h : z.i < z.w.depth then ⟨z.w,z.i+1,h⟩ else atNode z.w.right

def minus (z : Site) : Site :=
  if z.i = 0 then atNode z.w.left else ⟨z.w,z.i-1,(Nat.sub_le ..).trans z.le⟩

def mid (w : Node) : Site := ⟨w,w.depth/2,Nat.div_le_self ..⟩

end Site

structure Scene (t : R.SlopeTilt) (T : R.C) where
  s : Stride R
  hk : 1 ≤ s.k
  iso : (s.j T).IsIso
  /-- Degree normalizer. -/
  q : ℝ
  pos : 0 < q
  /-- The n-th shifted windows. -/
  pin : ℕ → Site → Sb (t.cut T)
  step (n z) : pin (n+1) z ≤ pin n z
  rise (n z) : s.Rise (pin n z) (pin n z.plus)
  fall (n z) : s.Fall (pin n z) (pin n z.minus)
  r : Node → ℝ
  rank (n z) : R.rk (t.window (pin n z)) = r z.w

namespace Scene

variable {T : R.C} (g : Scene t T)

def v (w) := g.q * (g.s.k * g.r w)

def budget (p : ℕ) := (p+1 : ℝ)^5

structure Good (m p : ℕ) : Prop where
  energy : (2:ℝ)^p ≤ Walk.energy (2 ^ spanN m p) g.v
  upper (w : Node) (h : w.depth ≤ 2 ^ spanN m p) :
    (w.depth+1 : ℝ) * g.v w ≤ budget p
  large : (2:ℝ)^p ≤ g.s.k
  spend (n z) :
    g.q * (t.length.sb (g.pin 0 z) - t.length.sb (g.pin n z)) ≤ budget p
  pinch (n) (hn : n < p) (w : Node) (h : 4 ≤ w.depth) (hw : w.depth ≤ 2 ^ spanN m p) :
    ∃ u, g.pin (n+1) (.mid w) ≤ u ∧ u ≤ g.pin n (.mid w) ∧
      (w.depth+1 : ℝ) * 2^p * (g.q * (g.s.k * R.rk (t.window u))) ≤ budget p

def Pays (C : ℝ) (x : Mor T T) : Prop :=
  ∀ z, g.q * (t.length.sb (g.pin 0 z) -
    t.length.sb (g.pin 0 z ⊓ (t.cut.map x).pull (g.pin 0 z))) ≤ C

end Scene

open Filter

/-- Scene supply for a tuple. -/
def Supply (t : R.SlopeTilt) {T : R.C} {ι : Type} (x : ι → Mor T T) : Prop :=
  ∃ (m : ℕ) (C : ℝ), ∀ᶠ p in atTop,
    ∃ (a : R.C) (g : Scene t (a ⊗ₒ T)), g.Good m p ∧ ∀ i, g.Pays C (aid _ ⊗ₐ x i)

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
