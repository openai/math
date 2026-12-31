module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.PPHom
public import Mathlib.Order.Hom.Basic

/-!
# Subobjects as a predicate system

* `PP.ofCategory C`: predicates subobjects, map/pre definitional push/pull.
* `F.pp`: pullback along an additive functor into C.

Typing: `(PP.ofCategory C).pred X` is definitionally `Sb X`, but not reducibly
so. Use `change` for rewrites. We provide identity-function wrappers for explicit
conversions as well.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u
variable (C : Ac.{u}) [Abel C]

@[instance_reducible] def RawPP.ofCategory : RawPP C where
  pred := Sb
  latt := inferInstance
  bound := inferInstance
  map := Mor.push
  pre := Mor.pull

theorem Sb.neg_mem_iff_aux {C : Ac} [Abel C] {X : C} (p : Sb X) (x : El X) :
    -x ∈ p ↔ x ∈ p :=
  ⟨fun h => by simpa using p.neg_mem h, p.neg_mem⟩

def RawPP.ofCategoryModel : (RawPP.ofCategory C).Model where
  toModelA := Abel.model
  mem := fun (p : Sb _) (x : El _) => x ∈ p
  le_iff _ _ := .rfl
  mem_top := Sb.mem_top
  mem_bot _ := .rfl
  mem_inf _ _ _ := .rfl
  mem_sup := by
    intro X p q x
    constructor
    · rintro ⟨y,hy,z,hz,e⟩; exact ⟨y,z,hy,hz,e⟩
    · rintro ⟨y,z,hy,hz,e⟩; exact ⟨y,hy,z,hz,e⟩
  mem_map _ _ _ := .rfl
  mem_pre _ _ _ := .rfl
  mem_neg := Sb.neg_mem_iff_aux

@[instance_reducible] def PP.ofCategory : PP C where
  toRawPP := RawPP.ofCategory C
  sound := ⟨RawPP.ofCategoryModel C⟩

def PP.ofCategoryModel : (PP.ofCategory C).Model :=
  RawPP.ofCategoryModel C

variable {C} {D : Ac.{u}}

/-- Predicates given by subobjects after F. -/
@[instance_reducible] def AF.pp (F : AF D C) : PP D :=
  (PP.ofCategory C).pull F

def AF.ppModel (F : AF D C) : F.pp.Model :=
  (PP.ofCategoryModel C).pull F

def PP.ofCategoryOrderIso (X : C) : (PP.ofCategory C).pred X ≃o Sb X :=
  OrderIso.refl (Sb X)

def AF.ppOrderIso (F : AF D C) (X : D) : F.pp.pred X ≃o Sb (F X) :=
  OrderIso.refl (Sb (F X))

end OAI.NumberTheory.Langlands
