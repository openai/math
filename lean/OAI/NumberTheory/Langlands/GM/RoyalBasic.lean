module

public import OAI.NumberTheory.Langlands.GM.CutLie
public import OAI.NumberTheory.Langlands.GM.Common

/-!
# Royalty and conjugation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

open _root_.Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ



def adG (g : Aˣ) : A ≃ₐ[ℂ] A :=
  MulSemiringAction.toAlgEquiv _ A (ConjAct.toConjAct g)

lemma adG_apply (g : Aˣ) (X : A) : adG g X = g.val * X * g⁻¹.val := rfl

lemma adG_inv (g : Aˣ) : adG g⁻¹ = (adG g).symm := rfl

lemma adG_fix {g : Aˣ} {X : A} (h : Commute X g.val) : adG g X = X := by
  rw [adG_apply, ← h.eq, mul_assoc, Units.mul_inv, mul_one]

lemma Tangent.change {G : Subgroup (Aˣ)} {X : A} (h : Tangent G X) (g : Aˣ) :
    Tangent (changeGrp G g) (adG g X) :=
  h.conj_between fun _ ha => ⟨_,ha,rfl⟩

lemma Tangent.of_change {G : Subgroup (Aˣ)} {X : A} {g : Aˣ}
    (h : Tangent (changeGrp G g) X) :
    Tangent G ((adG g).symm X) := by
  rw [← adG_inv]
  exact h.conj_between (g := g⁻¹) fun _ ha => by rw [inv_inv]; exact mem_changeGrp.mp ha

theorem Royal.after {G : Subgroup (Aˣ)} (h : Royal G) {g : Aˣ}
    (hh : ∀ T, Tangent G T → T.IsDiag → Commute T g.val) :
    Royal (changeGrp G g) := by
  intro X hX hcomm
  have hdiag : ((adG g).symm X).IsDiag := by
    apply h _ hX.of_change
    intro T hT hd
    have e := adG_fix (hh T hT hd)
    have hc := hcomm _ (hT.change g) (e.symm ▸ hd)
    simpa using hc.map (adG g).symm
  have e := adG_fix (hh _ hX.of_change hdiag)
  rw [AlgEquiv.apply_symm_apply] at e
  rw [e]; exact hdiag
