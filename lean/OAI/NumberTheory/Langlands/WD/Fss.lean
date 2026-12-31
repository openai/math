module

public import OAI.NumberTheory.Langlands.WDOps
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Frobenius semisimplification

Definitions (P7 def:fss). Same vector space and N by definition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W)

/-- Frobenius semisimple. -/
def Fss : Prop := Module.End.IsSemisimple (D.r.ρ (frob W))

namespace Equiv

variable {D}

instance : Group (D.Equiv D) where
  one := refl D
  mul e f := f.trans e
  inv := symm
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel e := ext fun x => e.symm_apply_apply x

@[simp] theorem one_apply (x : D) : (1 : D.Equiv D) x = x := rfl

theorem mul_apply (e f : D.Equiv D) (x : D) : (e * f) x = e (f x) := rfl

/-- Underlying endomorphism. -/
def op (e : D.Equiv D) : Module.End k D := e.r.toLinearMap

@[simp] theorem op_apply (e : D.Equiv D) (x : D) : e.op x = e x := rfl

end Equiv

variable (e : D.Equiv D)

/-- Multiply away powers of an automorphism of a pair. -/
def untwistRep : Representation k W D where
  toFun g := D.r.ρ g * (e ^ (-deg g)).op
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext x
    rw [deg_mul, neg_add, zpow_add, map_mul]
    simp only [Module.End.mul_apply, Equiv.op_apply, Equiv.mul_apply, Equiv.intertwine]

theorem untwistRep_apply (g : W) (x : D) :
    D.untwistRep e g x = D.r.ρ g ((e ^ (-deg g)) x) := rfl

theorem openKer_untwistRep : (FRep.of (D.untwistRep e)).OpenKer := by
  rw [FRep.openKer_iff_eventually]
  filter_upwards [D.openKer.eventually, (isOpen_inertia W).mem_nhds (inertia W).one_mem]
    with g hg hi
  have hd : deg g = 0 := hi
  apply LinearMap.ext
  intro x
  change D.untwistRep e g x = x
  simp [untwistRep_apply, hg, hd]

/-- Multiply away powers of an automorphism of a pair. -/
@[instance_reducible]
def untwist : WD k W :=
  of _ (D.openKer_untwistRep e) D.N (fun g x => by
    change D.untwistRep e g (D.N x) = (q W : k) ^ deg g • D.N (D.untwistRep e g x)
    rw [untwistRep_apply, untwistRep_apply, Equiv.map_N, D.relation])

/-- Unipotent part characterized as an automorphism e of the pair which is
unipotent and whose removal makes Frobenius semisimple. -/
def IsFrobUnipotentPart : Prop :=
  IsNilpotent (e.op - 1) ∧ (D.untwist e).Fss

/-- Unipotent part of arithmetic Frobenius; chosen by specification.
(Proof existence and uniqueness needed separately.) -/
def unipotent : D.Equiv D := Classical.epsilon D.IsFrobUnipotentPart

theorem unipotent_spec_of_exists (h : ∃ e, D.IsFrobUnipotentPart e) :
    D.IsFrobUnipotentPart D.unipotent := Classical.epsilon_spec h

/-- Unipotent part as endomorphism of the pair. -/
def U : D.Hom D := D.unipotent.toHom

/-- Frobenius semisimplification. -/
@[instance_reducible]
def fss : WD k W := D.untwist D.unipotent

theorem N_fss : D.fss.N = D.N := rfl

theorem fss_apply (g : W) (x : D) :
    D.fss.r.ρ g x = D.r.ρ g ((D.unipotent ^ (-deg g)) x) := rfl

end OAI.NumberTheory.Langlands.WD
