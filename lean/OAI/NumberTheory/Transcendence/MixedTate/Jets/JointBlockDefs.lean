module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-!
# Direct-sum conventions for datum and Siegel block products

Reindex after taking the direct sum. This file contains definitions
only (for light imports of the spec).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

open Exponential.Siegel Matrix Groups
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I] [DecidableEq I]

variable {m n p q : I → Type} {M N P Q : Type}

variable {R : Type}

/-- Rectangular blocks on the diagonal. -/
def blocks [Zero R] (e : (Σ i, m i) ≃ M) (d : (Σ i, n i) ≃ N)
    (a : ∀ i, Matrix (m i) (n i) R) : Matrix M N R :=
  reindex e d (blockDiagonal' a)

/-- Square blocks on the diagonal. -/
abbrev block [Zero R] (e : (Σ i, n i) ≃ N) := blocks (R := R) e e

variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [Fintype N] [DecidableEq N]

variable (e : (Σ i, n i) ≃ N)

/-- Reindexed `glBlock`. -/
def blockGL [CommRing R] : (∀ i, GL (n i) R) →* GL N R :=
  (glReindex e).toMonoidHom.comp glBlock

/-- Reindex the block-diagonal product of Hodge maps. -/
def blockH (x : ∀ i, HMap (n i)) : HMap N :=
  fun s => blockGL e (fun i => x i s)

/-- Block product of matrix groups via a faithful rational representation. -/
def blockGroup (G : ∀ i, Subgroup (GL (n i) ℂ)) : Subgroup (GL N ℂ) :=
  (Subgroup.pi Set.univ G).map (blockGL e)

/-- Product of arithmetic levels, as subgroup of the product group. -/
def blockLevel (G : ∀ i, Subgroup (GL (n i) ℂ)) (Γ : ∀ i, Subgroup (G i)) :
    Subgroup (blockGroup e G) :=
  (blockGroup e (fun i => (Γ i).map (G i).subtype)).subgroupOf (blockGroup e G)

variable (g : I → ℕ)

/-- Total genus. -/
def genus : ℕ := Fintype.card (Σ i, Fin (g i))

/-- Reindexing for Siegel block sums. -/
def std : (Σ i, Fin (g i)) ≃ Fin (genus g) :=
  Fintype.equivFin _

/-- Reindexing for symplectic block sums. -/
def stdSym : (Σ i, Idx (g i)) ≃ Idx (genus g) :=
  (Equiv.sigmaSumDistrib _ _).trans ((std g).sumCongr (std g))

/-- Siegel block sum. -/
abbrev tauSum {g : I → ℕ} : (∀ i, Mat (g i)) → Mat (genus g) :=
  block (std g)

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint
