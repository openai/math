module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Gale

/-! # Requalifying the faster directions

A charge qualified using an actor with HC is qualified for the designated
actor too. Thus witnesses can meet our acceleration-direction criterion
(at this layer of direction theory).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland
open Emission Supply Pair Illum DG Cryos

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law]

structure Frostline : Prop where
  bora {I : Type} {U : UFrame I}
      {f : Starlight} {c : Seal.Mode} {A : f.S.Request} {F G : Face} {i : (f.S.theme I).Pad U}
      {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
      {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M] [AllLengths M]
      {j : TFun N f.H} {r : TFun M f.H} {χ h} :
    Bora f c A F G i j χ h → j.HC → Greeting r → Bora f c A F G i r χ h

/-- No change to fees. -/
lemma Frostline.gale (t : Frostline)
    {I : Type} {U : UFrame I}
    {f : Starlight} {c : Seal.Mode} {A : f.S.Request} {F G : Face} {i : (f.S.theme I).Pad U}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M] [AllLengths M]
    {j : TFun N f.H} {r : TFun M f.H} {χ n}
    (g : Gale f c A F G i j χ n) (hc : j.HC) (greet : Greeting r) :
    Gale f c A F G i r χ n := by
  obtain ⟨_, b, costs⟩ := g
  exact ⟨_, t.bora b hc greet, costs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland
