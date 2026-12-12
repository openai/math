module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import OAI.NumberTheory.Transcendence.Curves.Punctured

/-!
# Chronological conventions for Paper 5

`Loop` is the group of based loops up to homotopy fixing ends,
multiplication in **chronological** order. So the underlying path
of a product `p * q` is literally `p.path.trans q.path`.
Mathlib's `FundamentalGroup` has the opposite convention;
`Loop` is just its opposite.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

open Curves (πpath)
open Path.Homotopic.Quotient

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x x' x'' : X} {y y' : Y} {z : Z}

/-- Group of based loops (see file doc). -/
abbrev Loop (x : X) := (FundamentalGroup X x)ᵐᵒᵖ

namespace Loop

/-- The path class underlying a `Loop`. -/
def path (p : Loop x) : πpath x x := p.unop.toPath

/-- The loop of a path class. -/
def of (p : πpath x x) : Loop x := MulOpposite.op (FundamentalGroup.fromPath p)

@[simp] lemma of_path (p : Loop x) : of p.path = p := rfl
@[simp] lemma path_of (p : πpath x x) : (of p).path = p := rfl

lemma path_bijective : Function.Bijective (@path X _ x) :=
  Function.bijective_iff_has_inverse.mpr ⟨of, of_path, path_of⟩

lemma path_injective : Function.Injective (@path X _ x) := path_bijective.1

@[simp] lemma path_one : (1 : Loop x).path = refl x := rfl

@[simp] lemma path_mul (p q : Loop x) : (p * q).path = p.path.trans q.path := rfl

@[simp] lemma path_inv (p : Loop x) : p⁻¹.path = p.path.symm := rfl

lemma of_refl (x : X) : of (refl x) = 1 := rfl

lemma of_trans (p q : πpath x x) : of (p.trans q) = of p * of q := rfl

lemma of_symm (p : πpath x x) : of p.symm = (of p)⁻¹ := rfl

lemma ind {motive : Loop x → Prop} (mk : ∀ p, motive (of (mk p))) (p : Loop x) :
    motive p := by
  rw [← of_path p]
  exact Path.Homotopic.Quotient.ind (motive := fun q => motive (of q)) mk _

/-- Map of fundamental groups. -/
def map (f : C(X,Y)) (h : f x = y) : Loop x →* Loop y :=
  (FundamentalGroup.mapOfEq f h).op

lemma map_unop (f : C(X,Y)) (h : f x = y) (p : Loop x) :
    (map f h p).unop = FundamentalGroup.mapOfEq f h p.unop := rfl

@[simp] lemma path_map (f : C(X,Y)) (h : f x = y) (p : Loop x) :
    (map f h p).path = (p.path.map f).cast h.symm h.symm :=
  FundamentalGroup.mapOfEq_apply f h p.unop

lemma map_comp (f : C(X,Y)) (g : C(Y,Z)) (hf : f x = y) (hg : g y = z) (p : Loop x) :
    map (g.comp f) ((congrArg g hf).trans hg) p = map g hg (map f hf p) :=
  path_injective (by rw [path_map, path_map, path_map, map_cast, Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.map_comp])

lemma map_id (p : Loop x) : map (.id X) rfl p = p :=
  path_injective (by rw [path_map]; simp)

/-- Basepoint change (path from new basepoint to old). -/
def shift (r : πpath x x') : Loop x' ≃* Loop x where
  toFun p := of (r.trans (p.path.trans r.symm))
  invFun p := of (r.symm.trans (p.path.trans r))
  left_inv _ := path_injective (by simp [trans_assoc])
  right_inv _ := path_injective (by simp [trans_assoc])
  map_mul' _ _ := path_injective (by simp [trans_assoc])

@[simp] lemma path_shift (r : πpath x x') (p : Loop x') :
    (shift r p).path = r.trans (p.path.trans r.symm) := rfl

lemma shift_symm (r : πpath x x') : (shift r).symm = shift r.symm :=
  MulEquiv.ext fun p => by
    change of (r.symm.trans (p.path.trans r)) = of (r.symm.trans (p.path.trans r.symm.symm))
    rw [Curves.πpath.symm_symm]

@[simp] lemma shift_refl (p : Loop x) : shift (refl x) p = p :=
  path_injective (by simp)

lemma shift_trans (r : πpath x x') (s : πpath x' x'') (p : Loop x'') :
    shift (r.trans s) p = shift r (shift s p) :=
  path_injective (by simp [trans_assoc])

lemma shift_path (r p : Loop x) : shift r.path p = r * p * r⁻¹ := by
  rw [mul_assoc]; rfl

lemma map_shift (f : C(X,Y)) (h : f x = y) (h' : f x' = y')
    (r : πpath x x') (p : Loop x') :
    map f h (shift r p) =
      shift ((r.map f).cast h.symm h'.symm) (map f h' p) := by
  subst y y'
  exact path_injective (by simp)

/-- Group equivalence to Mathlib's fundamental group, by reversing paths. -/
def reverse : Loop x ≃* FundamentalGroup X x := (MulEquiv.inv' _).symm

lemma reverse_apply (p : Loop x) : reverse p = p.unop⁻¹ := rfl

lemma reverse_toPath (p : Loop x) : (reverse p).toPath = p.path.symm := rfl

lemma reverse_map (f : C(X,Y)) (h : f x = y) (p : Loop x) :
    reverse (map f h p) = FundamentalGroup.mapOfEq f h (reverse p) := by
  rw [reverse_apply, map_unop, reverse_apply, map_inv]

end Loop
end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
