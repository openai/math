module

public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Generating systems

A system is a finitely generated submodule over the ground field which generates
the unit ideal. Here we collect elementary operations on systems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

open scoped Pointwise

/-- A finite-dimensional generating system. -/
@[ext]
structure System (k R : Type) [Field k] [CommRing R] [Algebra k R] where
  sub : Submodule k R
  fg : sub.FG
  full : Ideal.span (sub : Set R) = ⊤

namespace System

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable (X Y : System k R)

lemma sub_injective : Function.Injective (sub : System k R → _) :=
  fun _ _ ↦ System.ext

instance : PartialOrder (System k R) :=
  PartialOrder.lift _ sub_injective

lemma le_def : X ≤ Y ↔ X.sub ≤ Y.sub := .rfl

variable (k) in
lemma ideal_span_span (s : Set R) :
    Ideal.span (Submodule.span k s : Set R) = Ideal.span s :=
  Submodule.span_span_of_tower k R s

lemma span_full {s : Set R} (h : Submodule.span k s = X.sub) : Ideal.span s = ⊤ := by
  rw [← ideal_span_span k, h, X.full]

variable (k) in
/-- System spanned by a finite unimodular set. -/
def span (s : Set R) (hfin : s.Finite) (hfull : Ideal.span s = ⊤) : System k R where
  sub := Submodule.span k s
  fg := Submodule.fg_span hfin
  full := (ideal_span_span ..).trans hfull

@[simp] lemma sub_span (s : Set R) (hfin hfull) :
    (span k s hfin hfull).sub = Submodule.span k s := rfl

variable (k) in
/-- System spanned by a finite unimodular tuple. -/
def of_tuple {ι : Type*} [Finite ι] (u : ι → R)
    (h : Ideal.span (Set.range u) = ⊤) : System k R :=
  span k (Set.range u) (Set.finite_range _) h

@[simp] lemma sub_of_tuple {ι : Type*} [Finite ι] (u : ι → R) (h) :
    (of_tuple k u h).sub = Submodule.span k (Set.range u) := rfl

instance : One (System k R) where
  one := ⟨1, by rw [Submodule.one_eq_span]; exact Submodule.fg_span (Set.finite_singleton _),
    by rw [Submodule.one_eq_span, ideal_span_span, Ideal.span_singleton_eq_top]; exact isUnit_one⟩

@[simp] lemma sub_one : (1 : System k R).sub = 1 := rfl

instance : Mul (System k R) where
  mul X Y := ⟨X.sub * Y.sub, X.fg.mul Y.fg, by
    rw [Submodule.mul_def, ideal_span_span, ← Ideal.span_mul_span, X.full, Y.full]
    simp⟩

@[simp] lemma sub_mul : (X * Y).sub = X.sub * Y.sub := rfl

instance : CommMonoid (System k R) where
  mul_assoc X Y Z := sub_injective (mul_assoc X.sub Y.sub Z.sub)
  mul_comm X Y := sub_injective (mul_comm X.sub Y.sub)
  mul_one X := sub_injective (mul_one X.sub)
  one_mul X := sub_injective (one_mul X.sub)

instance : IsOrderedMonoid (System k R) where
  mul_le_mul_left _ _ h Z := mul_le_mul_left (α := Submodule k R) h Z.sub

@[simp] lemma sub_pow (n : ℕ) : (X ^ n).sub = X.sub ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, sub_mul, ih]

instance : Max (System k R) where
  max X Y := ⟨X.sub ⊔ Y.sub, X.fg.sup Y.fg, top_unique
    (X.full.ge.trans (Ideal.span_mono (show X.sub ≤ _ from le_sup_left)))⟩

@[simp] lemma sub_sup : (X ⊔ Y).sub = X.sub ⊔ Y.sub := rfl

instance : SemilatticeSup (System k R) :=
  Function.Injective.semilatticeSup _ sub_injective Iff.rfl Iff.rfl sub_sup

lemma mul_sup (Z : System k R) : X * (Y ⊔ Z) = X * Y ⊔ X * Z :=
  sub_injective (Submodule.mul_sup X.sub Y.sub Z.sub)

lemma sup_mul (Z : System k R) : (X ⊔ Y) * Z = X * Z ⊔ Y * Z :=
  sub_injective (Submodule.sup_mul X.sub Y.sub Z.sub)

lemma exists_fin :
    ∃ n, ∃ u : Fin n → R, Submodule.span k (Set.range u) = X.sub :=
  Submodule.fg_iff_exists_fin_generating_family.mp X.fg

lemma one_le : 1 ≤ X ↔ (1 : R) ∈ X.sub := Submodule.one_le

variable (k)

/-- Principal system. -/
def single (u : Rˣ) : System k R :=
  span k {(u : R)} (Set.finite_singleton _) (Ideal.span_singleton_eq_top.mpr u.isUnit)

/-- System for a pencil cost. -/
def pencil (x : R) : System k R :=
  span k {1, x} (by simp)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one)

@[simp] lemma single_one : single k (1 : Rˣ) = 1 :=
  sub_injective (Submodule.one_eq_span).symm

lemma single_mul (u v : Rˣ) : single k (u * v) = single k u * single k v := by
  apply sub_injective
  simp [single, Submodule.span_mul_span]

lemma single_pow (u : Rˣ) (n : ℕ) : single k (u ^ n) = single k u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, single_mul, ih]

lemma pencil_unit (u : Rˣ) : pencil k (u : R) = 1 ⊔ single k u := by
  apply sub_injective
  rw [sub_sup, sub_one, Submodule.one_eq_span]
  exact Submodule.span_insert ..

variable {k}

@[simp] lemma sub_single (u : Rˣ) : (single k u).sub = k ∙ (u : R) := rfl

@[simp] lemma sub_pencil (x : R) : (pencil k x).sub = Submodule.span k {1, x} := rfl

lemma single_le (u : Rˣ) : single k u ≤ X ↔ (u : R) ∈ X.sub :=
  Submodule.span_singleton_le_iff_mem ..

variable {S T : Type} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
variable (f : R →ₐ[k] S)

/-- Change the coefficient ring. -/
def map (X : System k R) : System k S where
  sub := X.sub.map f.toLinearMap
  fg := X.fg.map _
  full := by
    change Ideal.span (f '' _) = _
    rw [← Ideal.map_span, X.full, Ideal.map_top]

@[simp] lemma sub_map : (X.map f).sub = X.sub.map f.toLinearMap := rfl

@[simp] protected lemma map_one : (1 : System k R).map f = 1 :=
  sub_injective (Submodule.map_one f)

protected lemma map_mul : (X * Y).map f = X.map f * Y.map f :=
  sub_injective (Submodule.map_mul X.sub Y.sub f)

protected lemma map_sup : (X ⊔ Y).map f = X.map f ⊔ Y.map f :=
  sub_injective (Submodule.map_sup ..)

@[simp] protected lemma map_id : X.map (AlgHom.id _ _) = X := sub_injective (Submodule.map_id _)

protected lemma map_comp (g : S →ₐ[k] T) : X.map (g.comp f) = (X.map f).map g :=
  sub_injective (Submodule.map_comp f.toLinearMap g.toLinearMap X.sub)

protected lemma map_mono : Monotone (map f) := fun _ _ h ↦ Submodule.map_mono h

end System
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
