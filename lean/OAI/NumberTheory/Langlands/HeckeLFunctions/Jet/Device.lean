module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stall
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint
public import OAI.NumberTheory.Langlands.AbelEnd

/-!
# Gauges on arithmetic realizations of a scope

We use devices (bundle family + gauge) on each active axis
mounting a frame that is common to all axes. All the action
data in a frame live at the scope level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve ED Scope

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {R : Arith}
  {k : Type} [Field k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  {X : C} (P : S.Paint R)

/-- Action data in scope. -/
structure Key (k₀ : Scalars C k) (B : Type) [CommRing B] [Algebra k B]
    (S : Scope C) (X : C) where
  op : B →+* Mor (S.i X) (S.i X)
  scal a : op (algebraMap k B a) = S.i.map (tScalar (k₀ a) X)

variable (q : Key k₀ B S X)

def Key.shift {T : Scope C} (j : S.Shift T) : Key k₀ B T X where
  op := (j.functor.endHom _).comp q.op
  scal a := by
    change j.arr (q.op _) = _
    rw [q.scal, j.arr_map]

def Key.action : B →+* Mor (P.bundle X).gen (P.bundle X).gen :=
  (P.eval.toAF.endHom _).comp q.op

def Key.alg : B →ₐ[k] R.End (P.field k₀) (P.bundle X).gen where
  toRingHom := KEnd.hom.symm.toRingHom.comp (q.action P)
  commutes' a := by
    apply KEnd.hom.injective
    rw [KEnd.hom_algebraMap]
    change P.arr (q.op _) = _
    rw [q.scal, P.scalar]
    rfl

variable [Division] [Algebra K0 k] {d : Type} [Fintype d]

def ink (k₀ : Scalars C k) : Scalar R := fun a =>
  R.kEnd (P.field k₀ (algebraMap K0 k a))

omit [Division] in
theorem ink_valid (k₀ : Scalars C k) : (ink P k₀).Valid where
  add a b := by simp [ink]
  mul a b := by
    rw [mul_comm]
    unfold ink
    rw [map_mul, map_mul, map_mul]
    rfl
  one := by
    unfold ink
    rw [map_one, map_one, map_one]
    rfl

structure Device (P : S.Paint R) (X : C) (d : Type) [Fintype d] where
  A : Diagram d R.B
  g : Gauge A (P.bundle X)

namespace Device

variable {P} (a : Device P X d)

structure Mounts (p : Framed k d B) : Prop where
  horiz : (ink P k₀).Horizontal a.A
  based : a.g.Based
  reads : a.g.Reads p (q.action P)

def Wired : Prop :=
  ∀ W, Bundle.Rat (a.A W) (P.bundle X) (a.g.e W).hom

abbrev stall : Stall k B d (P.bundle X) where
  basis := P.field k₀
  ρ := q.alg P
  A := a.A
  g := a.g

end Device

variable {P}

/-- Device realizes a product at split widths with prescribed lattices. -/
def ProductAt {Y : C} (c : Device P (X ⊗ₒ Y) d) (W : Width d)
    {A B : R.B} (e : IsoA (R.gen A) (P.bundle X).gen)
    (f : IsoA (R.gen B) (P.bundle Y).gen) : Prop :=
  ∃ i : IsoA (c.A W) (A ⊗ₒ B),
    (c.g.e W).hom = R.gen.map i.hom ≫ₐ e.hom ⊗ₐ f.hom ≫ₐ
      ((P.F.seq R.genT).mul X Y).hom

def Device.LeftSplit {d' : Type} [Fintype d'] {Y : C}
    (a : Device P X d) (c : Device P (X ⊗ₒ Y) (d ⊕ d')) : Prop :=
  ∀ W V, ProductAt c (Width.sum W V) (a.g.e W)
    (B := P.F Y) (IsoA.refl _)

def Device.RightSplit {d' : Type} [Fintype d'] {Y : C}
    (a : Device P Y d') (c : Device P (X ⊗ₒ Y) (d ⊕ d')) : Prop :=
  ∀ W V, ProductAt c (Width.sum W V)
    (A := P.F X) (IsoA.refl _) (a.g.e V)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
