module

public import OAI.NumberTheory.Transcendence.Modularity.Base
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.Arch
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.ZMod

/-!
# Galois representation conventions for modularity

Generally `open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local` e.g. for
the scoped p-adic instances, `GQp`, `GQ`, `conjQ`, `cycQ`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Matrix

variable (p q : Nat.Primes)

abbrev OBar : Type := integers (Qpbar p)
abbrev kBar := res (Qpbar p)

def embed : qbar →+* Qpbar q :=
  (ιp q).symm.toRingHom.comp qbar.val.toRingHom

def loc : GQp q →* GQ := resQ (embed q)

def IsArt (x : ℚ_[q]ˣ) (g : GQp q) : Prop :=
  let n := x.val.valuation
  (∃ f : GQp q, IsGeoFrob f⁻¹ q ∧ g * (f ^ n)⁻¹ ∈ inertia q) ∧
    ↑(cyc q g).val * x.val = (q.val : ℚ_[q]) ^ n

/-- Arbitrary lift of arithmetic Artin. -/
def art (x : ℚ_[q]ˣ) : GQp q := Classical.epsilon (IsArt q x)

scoped instance : Algebra (ZMod p) (kBar p) :=
  (ZMod.castHom dvd_rfl (kBar p)).toAlgebra

def primeElt : ℚ_[q]ˣ := Units.mk0 q.val (Nat.cast_ne_zero.mpr q.2.ne_zero)

/-- Fixed arithmetic Frobenius. -/
def Frob : GQp q := art q (primeElt q)

def FrobQ : GQ := loc q (Frob q)

abbrev GR (G A : Type*) [Monoid G] [CommRing A] := G →* GL (Fin 2) A

abbrev Res := GR GQ (ZMod p)

def cycMod : GQ →* (ZMod p)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp (cycQ p)

variable {p q} {G A B : Type*} [Monoid G] [CommRing A] [CommRing B]

def GR.loc (ρ : GR GQ A) (q : Nat.Primes) : GR (GQp q) A :=
  ρ.comp (Modularity.loc q)

def GR.map (ρ : GR G A) (f : A →+* B) : GR G B :=
  (GeneralLinearGroup.map f).comp ρ

def GR.tr (ρ : GR G A) (g : G) : A :=
  (ρ g).val.trace

def GR.det (ρ : GR G A) : G →* Aˣ :=
  GeneralLinearGroup.det.comp ρ

def GR.AbsIrr (ρ : GR G A) : Prop :=
  Submodule.span A (Set.range (fun g ↦ (ρ g).val)) = ⊤

def GR.Unram (ρ : GR (GQp q) A) : Prop :=
  ∀ g ∈ inertia q, ρ g = 1

def GR.reduce (ρ : GR GQ ℤ_[p]) : Res p :=
  ρ.map PadicInt.toZMod

def GR.reduceBar (ρ : GR G (OBar p)) : GR G (kBar p) :=
  ρ.map (IsLocalRing.residue _)

def Res.toBar (ρ : Res p) : GR GQ (kBar p) :=
  ρ.map (algebraMap _ _)

structure Res.Good (ρ : Res p) : Prop where
  continuous : Continuous ρ
  det_cyc : ρ.det = cycMod p
  absIrr : ρ.AbsIrr
  conj_ne_one : ρ conjQ ≠ 1
  small : p.val ≤ 5
  strong : GR.AbsIrr (ρ.comp (cycQ p).ker.subtype)

def GR.gap (ρ : GR GQ A) (q : Nat.Primes) : A :=
  q.val * (ρ.tr (FrobQ q)) ^ 2 * ((ρ.det (FrobQ q))⁻¹).val - (q.val + 1 : A)^2

end OAI.NumberTheory.Transcendence.Modularity
