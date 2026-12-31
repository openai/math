module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Groove
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Stereoscope

/-! # Existence of an outward stereoscope and packet-groove seam -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

structure Hood
    (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) : Prop where
  wheel : ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ) (k : Stereoscope t U F a m d),
    Function.Surjective k.s.label ∧ Tendsto k.s.label atTop atTop
  groove : (bare x U F m).test.Grooved

class HoodAPI : Prop where
  hood [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
        {x : Years K T}
        {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records} {b s} :
    t.Backed U F a m b s → Hood t U F a m

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
