module

public import OAI.NumberTheory.Transcendence.Site.CohomologicalDimension
public import OAI.NumberTheory.Transcendence.Deep.Et.Site
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArPair
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
public import Mathlib.Topology.KrullDimension

/-! # Uniform dimension estimates in vertical étale sites -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Deep.LDR
open Arith.Local ArPair

structure SmallDetection {O k : Type} [CommRing O] [Field k]
    (ι : O →+* k) : Prop where
  dimension (P : ArPair ι) : NoetherianSpace P.Y.X ∧
    ∃ d : ℕ, topologicalKrullDim P.Y.X ≤ d
  detect {F G : (ArPair ι)ᵒᵖ ⥤ Cx.{1}} (u : Cx.NatX F G)
    (h : ∀ (d : ℕ) (i : ℤ), ∃ (H : (ArPair ι)ᵒᵖ ⥤ Cx.{1})
      (v : Cx.NatX F H) (w : Cx.NatX H G),
      u = w.comp v ∧ LocQiso w ∧
      ∀ P : ArPair ι, topologicalKrullDim P.Y.X ≤ d →
        Function.Bijective ((v.app (Opposite.op P)).H i)) :
    LocQiso u

class StableDetection : Prop where
  arithmetic (p : ℕ) [Fact p.Prime] :
    SmallDetection (integers (Qpbar p)).subtype
  generic (p : ℕ) [Fact p.Prime] :
    SmallDetection (.id (Qpbar p))

def DimensionBound (O : Type) [CommRing O] (N : ℕ → Prop) : Prop :=
  ∀ d : ℕ, ∃ c : ℕ, ∀ (X : Scheme) (π : X ⟶ Sp O), IsProper π →
    NoetherianSpace X → topologicalKrullDim X ≤ d →
      (EtSite X).CD.{1,1} N c

class EtCD : Prop where
  arithmetic (p : ℕ) [Fact p.Prime] :
    DimensionBound (integers (Qpbar p)) (fun n => ¬ p ∣ n)
  generic (p : ℕ) [Fact p.Prime] :
    DimensionBound (Qpbar p) (· ≠ 0)

end OAI.NumberTheory.Transcendence.Deep.LDR
