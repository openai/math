module

public import OAI.NumberTheory.Langlands.ED.K0
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.ConcreteBasic

/-! A scoped ground-field calculus on additive categories. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED
open scoped Ac

/-- Scalar action. In tensor categories use `ofTensor` in a sequel file. -/
class Space (C : Ac) where
  scalar (X : C) : K0 →+* Mor X X
  nat (a : K0) {X Y : C} (f : Mor X Y) : scalar X a ≫ₐ f = f ≫ₐ scalar Y a

namespace Space

variable {C : Ac} [Space C] {X Y Z : C}

scoped instance : Module K0 (Mor X Y) := Module.compHom _ (scalar Y)

lemma smul_eq (a : K0) (f : Mor X Y) : a • f = f ≫ₐ scalar Y a := rfl

@[simp] lemma seq_smul (f : Mor X Y) (a : K0) (g : Mor Y Z) :
    f ≫ₐ (a • g) = a • (f ≫ₐ g) := (Mor.seq_assoc ..).symm

@[simp] lemma smul_seq (a : K0) (f : Mor X Y) (g : Mor Y Z) :
    (a • f) ≫ₐ g = a • (f ≫ₐ g) := by
  rw [smul_eq, Mor.seq_assoc, nat]; exact (Mor.seq_assoc ..).symm

lemma smul_aid (a : K0) (X : C) : a • aid X = scalar X a := Mor.aid_seq ..

scoped instance : Algebra K0 (Mor X X) where
  algebraMap := scalar X
  commutes' a f := (nat a f).symm
  smul_def' _ _ := rfl

lemma algebraMap_apply (a : K0) (X : C) :
    algebraMap K0 (Mor X X) a = scalar X a := rfl

lemma isIso {a : K0} (ha : a ≠ 0) (X : C) : (scalar X a).IsIso :=
  (Mor.isUnit_iff _).mp ((isUnit_iff_ne_zero.mpr ha).map (scalar X))

variable [Abel C]

scoped instance : Module K0 (El X) := Module.compHom _ (scalar X)

@[simp] lemma scalar_apply (a : K0) (x : El X) : scalar X a x = a • x := rfl

@[simp] lemma smul_apply (a : K0) (f : Mor X Y) (x : El X) :
    (a • f) x = a • f x := Mor.seq_apply ..

@[simp] lemma map_smul (f : Mor X Y) (a : K0) (x : El X) :
    f (a • x) = a • f x := by simpa using Mor.congr (nat a f) x

lemma smul_mem {S : Sb X} (a : K0) {x : El X} (h : x ∈ S) : a • x ∈ S := by
  rw [← Sb.proj_eq_zero, map_smul, S.proj_eq_zero.mpr h, smul_zero]

lemma smul_mem_iff {S : Sb X} {a : K0} (ha : a ≠ 0) {x : El X} :
    a • x ∈ S ↔ x ∈ S := by rw [← Sb.proj_eq_zero, map_smul, smul_eq_zero_iff_right ha, Sb.proj_eq_zero]

def elMap (f : Mor X Y) : El X →ₗ[K0] El Y where
  toFun := f
  map_add' := Mor.map_add f
  map_smul' := map_smul f

@[simp] lemma elMap_apply (f : Mor X Y) (x) : elMap f x = f x := rfl

end Space

variable {C D E : Ac} [Space C] [Space D] [Space E]
open scoped Space

def Linear (F : AF C D) : Prop := ∀ (a : K0) (X : C),
  F.map (Space.scalar X a) = Space.scalar (F X) a

lemma Linear.map_smul {F : AF C D} (h : Linear F) (a : K0) {X Y} (f : Mor X Y) :
    F.map (a • f) = a • F.map f := by rw [Space.smul_eq, F.map_seq, h]; rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
