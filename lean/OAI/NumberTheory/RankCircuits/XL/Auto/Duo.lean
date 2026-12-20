module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Dpos

/-!
# Fiber product group

Couples an adelic action with a coefficient group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


variable {B : Type*} [Group B]

@[ext] structure Duo (χ : B →* UnitHat) where
  ga : GA
  base : B
  eqn : dpos ga = χ base

namespace Duo

variable {χ : B →* UnitHat}

instance : One (Duo χ) := ⟨⟨1,1,by simp⟩⟩

instance : Mul (Duo χ) :=
  ⟨fun x y => ⟨x.ga * y.ga, x.base * y.base, by simp [x.eqn,y.eqn]⟩⟩

instance : Inv (Duo χ) :=
  ⟨fun x => ⟨x.ga⁻¹,x.base⁻¹,by simp [x.eqn]⟩⟩

@[simp] lemma one_ga : (1 : Duo χ).ga = 1 := rfl
@[simp] lemma mul_ga (x y : Duo χ) : (x * y).ga = x.ga * y.ga := rfl
@[simp] lemma inv_ga (x : Duo χ) : (x⁻¹).ga = x.ga⁻¹ := rfl

@[simp] lemma one_base : (1 : Duo χ).base = 1 := rfl
@[simp] lemma mul_base (x y : Duo χ) : (x * y).base = x.base * y.base := rfl
@[simp] lemma inv_base (x : Duo χ) : (x⁻¹).base = x.base⁻¹ := rfl

instance : Group (Duo χ) where
  one_mul _ := Duo.ext (one_mul _) (one_mul _)
  mul_one _ := Duo.ext (mul_one _) (mul_one _)
  mul_assoc _ _ _ := Duo.ext (mul_assoc ..) (mul_assoc ..)
  inv_mul_cancel _ := Duo.ext (inv_mul_cancel _) (inv_mul_cancel _)

variable (χ)

def gaHom : Duo χ →* GA where
  toFun := ga
  map_one' := rfl
  map_mul' _ _ := rfl

def baseHom : Duo χ →* B where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma gaHom_apply (x) : gaHom χ x = x.ga := rfl
@[simp] lemma baseHom_apply (x) : baseHom χ x = x.base := rfl

/-- Lift of a positive rational matrix. -/
def rat : QG →* Duo χ where
  toFun x := ⟨irat x,1,by simp⟩
  map_one' := Duo.ext (map_one irat) rfl
  map_mul' x y := Duo.ext (map_mul irat x y) (one_mul _).symm

@[simp] lemma rat_ga (x) : (rat χ x).ga = irat x := rfl
@[simp] lemma rat_base (x) : (rat χ x).base = 1 := rfl

/-- Diagonal section. -/
def diag : B →* Duo χ where
  toFun b := ⟨ig (KA.diagA (χ b)), b, by simp⟩
  map_one' := by apply Duo.ext <;> simp
  map_mul' _ _ := by apply Duo.ext <;> simp

@[simp] lemma diag_ga (b) : (diag χ b).ga = ig (KA.diagA (χ b)) := rfl
@[simp] lemma diag_base (b) : (diag χ b).base = b := rfl

/-- Inclusion of dpos kernel. -/
def incl : dpos.ker →* Duo χ where
  toFun g := ⟨g,1,by rw [map_one]; exact g.property⟩
  map_one' := rfl
  map_mul' _ _ := Duo.ext rfl (one_mul _).symm

@[simp] lemma incl_ga (g) : (incl χ g).ga = g := rfl
@[simp] lemma incl_base (g) : (incl χ g).base = 1 := rfl

variable {χ}

lemma exists_incl {x : Duo χ} (h : x.base = 1) : ∃ g, incl χ g = x :=
  ⟨⟨x.ga,show dpos x.ga = 1 by rw [x.eqn,h,map_one]⟩,Duo.ext rfl h.symm⟩

section

variable {C : Type*} [Group C] {ψ : C →* UnitHat}
variable (f : B →* C) (h : ∀ b, χ b = ψ (f b))

def map (h : ∀ b, χ b = ψ (f b)) : Duo χ →* Duo ψ where
  toFun x := ⟨x.ga,f x.base, x.eqn.trans (h x.base)⟩
  map_one' := Duo.ext rfl (map_one f)
  map_mul' _ _ := Duo.ext rfl (map_mul f _ _)

@[simp] lemma map_ga (x) : (map f h x).ga = x.ga := rfl
@[simp] lemma map_base (x) : (map f h x).base = f x.base := rfl

@[simp] lemma map_diag (b) : map f h (diag χ b) = diag ψ (f b) := by
  apply Duo.ext <;> simp [h]

@[simp] lemma map_rat (x) : map f h (rat χ x) = rat ψ x := Duo.ext rfl (map_one f)

@[simp] lemma map_incl (g) : map f h (incl χ g) = incl ψ g := Duo.ext rfl (map_one f)

lemma map_surjective (s : Function.Surjective f) : Function.Surjective (map f h) := by
  intro x
  obtain ⟨b,r⟩ := s x.base
  exact ⟨⟨x.ga,b,by rw [h,r,x.eqn]⟩,Duo.ext rfl r⟩

end

variable [TopologicalSpace B]

instance : TopologicalSpace (Duo χ) :=
  .induced (fun x => (x.ga,x.base)) inferInstance

lemma inducing : Topology.IsInducing (fun x : Duo χ => (x.ga,x.base)) := ⟨rfl⟩

instance [IsTopologicalGroup B] : IsTopologicalGroup (Duo χ) :=
  inducing.isTopologicalGroup ((gaHom χ).prod (baseHom χ))

lemma continuous_ga : Continuous (ga (χ := χ)) := inducing.continuous.fst

lemma continuous_base : Continuous (base (χ := χ)) := inducing.continuous.snd

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Duo χ} :
    Continuous f ↔ Continuous (fun x => (f x).ga) ∧ Continuous (fun x => (f x).base) :=
  ⟨fun h => ⟨continuous_ga.comp h, continuous_base.comp h⟩,
   fun h => inducing.continuous_iff.mpr (h.1.prodMk h.2)⟩

lemma continuous_diag (h : Continuous χ) : Continuous (diag χ) :=
  continuous_iff.mpr ⟨continuous_ig.comp (KA.continuous_diagA.comp h),continuous_id⟩

lemma continuous_incl : Continuous (incl χ) :=
  continuous_iff.mpr ⟨continuous_subtype_val,continuous_const⟩

end Duo

end OAI.NumberTheory.RankCircuits.XL.Auto
