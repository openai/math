module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Law

/-! # A Ward with complete horizontal prices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)

abbrev ward := b.merger.C.full b.sun.Ward
abbrev insert : b.ward ⟶ b.merger.C := (b.merger.C.ι _).arr

structure Nest (p : (σ → ℂ) → Price b.ward.triCat) : Prop where
  complete : ∀ ⦃z⦄, z ∈ (orthant σ).tube → (p z).Complete
  displays : ∀ ⦃z⦄, z ∈ Q.cone.tube →
    Q.width z ∈ (orthant σ).tube ∧ b.insert.Shows (p (Q.width z)) (b.merger.P.price z) 1
  paid (s : b.Square) : ∀ ⦃z⦄, z ∈ (orthant σ).tube →
    (b.insert ≫ s.H).Shows (p z) ((mix U s.D).P.price z) s.r

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle
