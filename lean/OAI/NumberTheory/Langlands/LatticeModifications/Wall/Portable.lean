module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Relabel

/-!
# Portability across relabelling

Compatibility for pricing of the same seal (or same frame over a selected plaque)
across relabelling of settings. We intend to apply this to joint peak years: a
price on the unary plaque relative to the left slots can be read with the new label,
and we want the new invoice to recognize it as the joint price for the inverse-image
plaque.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R} {D E : Setting R}

def Brocade.Portable (m : Brocade S) (A : Ordnance S) (v : E.View A.D)
    (c : m.Seal A.D) (c' : m.Seal E) (n : ℕ+) (U : Set A.D.Stone) : Prop :=
  ∀ ⦃X : A.Rig⦄ ⦃e⦄, m.Prices c n U X e →
    m.Prices c' n (v.project ⁻¹' U) (X.relabel v) e

lemma Setting.Coin.relabel {U : Set D.Stone} (h : D.Coin U) (v : E.View D) :
    E.Coin (v.project ⁻¹' U) := by
  refine ⟨h.clopen.preimage v.continuous, fun j hj => ?_⟩
  ext x
  change v.project (MulOpposite.op j • x) ∈ U ↔ v.project x ∈ U
  rw [v.smul]
  exact Set.ext_iff.mp (h.fixed j hj) _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
