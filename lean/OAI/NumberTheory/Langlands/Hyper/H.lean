module

public import OAI.NumberTheory.Langlands.Hyper.Res
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Hypercohomology via roofs

`H J L V`: derived morphisms (all degrees, direct sum) from L to V,
using complexes of presheaves on the site with topology J.
We take the usual roofs definition. The L and V specify representatives *before*
sheafification, over constant field k (characteristic zero).

* Generators: roofs. Left leg `R ⟶ L` a local quasi-isomorphism (isomorphism on associated
  cohomology sheaves), right leg `R ⟶ V` a map of complexes of any degree.
* Relations: linear in the right leg, identify any roof with its refinement.
* Sign: we specify the right leg using **signless** maps of degree m. To convert to dg-Hom
  (maps to V[m]), change on degree i by sign (-1)^(im). See P3 §22 col:conventions.
* We separately prove right legs can equivalently be taken modulo homotopy, roofs
  can be added via common refinements, homogeneous classes represented by single roofs,
  and vanishing equivalent to nullhomotopy after refinement (`Zero`).

Context (not formalizing equivalence to other foundations):
This presentation gives exactly Verdier roofs in the presheaf homotopy category for
local quasi-isomorphisms. Indeed the generators and relations hold there, addition
computed via common refinement; every roof has our form; roofs identified after refinement
modulo homotopy are identified here too: after good truncation ≤0 of the refining resolution,
the left legs agree strictly (homotopic maps to L then agree), right legs homotopic.
This localization computes ordinary derived morphisms for associated sheaf complexes:
sheafification and inclusion back into presheaves induce mutually inverse equivalences
(sheafification exact; presheaf unit a local quasi-isomorphism).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

open scoped DirectSum

open scoped Classical


variable {V W : Coeff k C} {m n : ℤ} {R S : Res J L}

namespace H

abbrev Formal (J : GrothendieckTopology C) (L : Sys k C) (V : Coeff k C) :=
  ⨁ i : Res J L × ℤ, Cycle i.1.toCoeff V i.2

def basi (R : Res J L) : Cycle R.toCoeff V m →ₗ[k] Formal J L V :=
  DirectSum.lof k _ (fun i : Res J L × ℤ => Cycle i.1.toCoeff V i.2) (R,m)

inductive Rel : Formal J L V → Prop where
  | refine {R S : Res J L} {m : ℤ} (a : S.Map R) (f : Cycle R.toCoeff V m) :
      Rel (basi S (f.pre a.hom) - basi R f)

def rels (J : GrothendieckTopology C) (L : Sys k C) (V : Coeff k C) :
    Submodule k (Formal J L V) := Submodule.span k {x | Rel x}

end H

/-- Hypercohomology with source L (constant scalars in the usual case). -/
def H (J : GrothendieckTopology C) (L : Sys k C) (V : Coeff k C) : Type 2 :=
  H.Formal J L V ⧸ H.rels J L V
deriving AddCommGroup, Module k

namespace H

def q : Formal J L V →ₗ[k] H J L V := (rels J L V).mkQ

lemma ker_q : q.ker = rels J L V := Submodule.ker_mkQ _

/-- A roof. -/
def roof (R : Res J L) : Cycle R.toCoeff V m →ₗ[k] H J L V := q ∘ₗ basi R

lemma roof_refine (a : S.Map R) (f : Cycle R.toCoeff V m) :
    roof S (f.pre a.hom) = roof R f := by
  rw [← sub_eq_zero]
  change q _ - q _ = 0
  rw [← map_sub, ← LinearMap.mem_ker, ker_q]
  exact Submodule.subset_span (Rel.refine a f)

lemma roof_congr {f : Cycle R.toCoeff V m} {g : Cycle R.toCoeff V n} (e : m = n)
    (h : ∀ X x, f.app X x = g.app X x) : roof R f = roof R g := by
  subst n; rw [Cycle.ext h]

@[simp] lemma roof_cast (f : Cycle R.toCoeff V m) (e : m = n) :
    roof R (f.cast e) = roof R f := roof_congr e.symm fun _ _ => rfl

@[elab_as_elim]
lemma induction {P : H J L V → Prop} (x : H J L V)
    (roof : ∀ (R : Res J L) m (f : Cycle R.toCoeff V m), P (roof R f))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  have hq : Function.Surjective (q (J := J) (L := L) (V := V)) :=
    Submodule.mkQ_surjective _
  obtain ⟨x,rfl⟩ := hq x
  induction x using DirectSum.induction_on with
  | zero => simpa using roof (.trivial J L) 0 0
  | of i f => exact roof i.1 i.2 f
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

section Lift

variable {N : Type*} [AddCommGroup N] [Module k N]
  (F : ∀ (R : Res J L) m, Cycle R.toCoeff V m →ₗ[k] N)

def fold : Formal J L V →ₗ[k] N := DirectSum.toModule k _ _ fun i => F i.1 i.2

lemma fold_basi (R : Res J L) (f : Cycle R.toCoeff V m) :
    fold F (basi R f) = F R m f := by
  rw [fold, basi, DirectSum.toModule_lof]

/-- Universal property. -/
def lift (h : ∀ (R S : Res J L) (a : S.Map R) m (f : Cycle R.toCoeff V m),
      F S m (f.pre a.hom) = F R m f) : H J L V →ₗ[k] N :=
  (rels J L V).liftQ (fold F) (by
    refine Submodule.span_le.mpr ?_
    intro x hx
    change Rel x at hx
    cases hx with
    | refine a f =>
      apply LinearMap.mem_ker.mpr
      rw [map_sub, fold_basi, fold_basi, h, sub_self])

lemma lift_roof (h) (R : Res J L) (f : Cycle R.toCoeff V m) :
    lift F h (roof R f) = F R m f := fold_basi F R f

end Lift

def rotate (t : kˣ) : H J L V →ₗ[k] H J L V :=
  lift (fun R m => (t : k)^m • roof R) (fun _ _ a _ f => by
    simp only [LinearMap.smul_apply, roof_refine a f])

lemma rotate_weight (R : Res J L) (f : Cycle R.toCoeff V m) :
    Weight rotate m (roof R f) := by
  intro t
  rw [rotate, lift_roof]
  rfl

/-- Cohomological grading. -/
def gr (J : GrothendieckTopology C) (L : Sys k C) (V : Coeff k C) :
    Grade k (H J L V) where
  scale := rotate
  spanning _ hom add x :=
    induction x (fun R _ f => hom _ _ (rotate_weight R f)) add

lemma homog_roof (R : Res J L) (f : Cycle R.toCoeff V m) :
    (gr J L V).Homog m (roof R f) := rotate_weight R f

/-- Postcompose the right leg. -/
def post (g : Cycle V W n) : H J L V →ₗ[k] H J L W :=
  lift (fun R _ => roof R ∘ₗ g.postLinear) (fun _ _ a _ f => roof_refine a (g.comp f))

lemma post_roof (g : Cycle V W n) (R : Res J L) (f : Cycle R.toCoeff V m) :
    post g (roof R f) = roof R (g.comp f) := by erw [post, lift_roof]; rfl

lemma degree_post (g : Cycle V W n) :
    (gr J L V).Degree (gr J L W) n (post g) := by
  intro t x
  induction x using H.induction with
  | roof R _ f =>
      rw [post_roof, homog_roof R f, homog_roof R (g.comp f), map_smul, post_roof,
        zpow_add₀ t.ne_zero, mul_smul]
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]

end H

end OAI.NumberTheory.Langlands.Hyper
