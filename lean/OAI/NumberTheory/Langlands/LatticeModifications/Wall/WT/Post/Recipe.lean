module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher

/-!
# Recipes

At any healthy cell a voucher for an operation gives leaves; at unit
color this gives an offer. Reading such an offer is the finite
prescription for a measurement.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Filter Ordnance Setting Lab Plaques
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} [Finite σ] [Finite τ] {X Y : Node R.k}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

structure Recipe (P : Post A σ α X) (j : ℕ) (ξ : X.E) (i : P.cells) where
  healthy : (P.q i).Healthy
  script : (P.q i).desk.Script
  voucher : (P.win i).Voucher script j ξ

namespace Recipe

variable {j : ℕ} {ξ : X.E} {b : A.ChartBook σ}

section
variable {P : Post A σ α X} {i : P.cells} (r : P.Recipe j ξ i)

def leaf (x : A.D.Dye α) : Leaf A σ :=
  ⟨P.quote i r.healthy x, r.script, r.voucher.eligible,P.book i x⟩

end

variable {P : Post A σ Unit X} {i : P.cells} (r : P.Recipe j ξ i)

def offer : Offer A σ where
  q := P.q i
  healthy := r.healthy
  script := r.script
  eligible := r.voucher.eligible
  U := P.U
  O := P.O
  sectors := P.sectors
  read δ c := P.read i (Dye.one δ c)
  book δ c := P.book i (Dye.one δ c)

lemma leaf_one (δ c) : r.leaf (Dye.one δ c) = r.offer.leaf δ c := rfl


lemma issued : r.offer.Issued j := by
  intro _ h
  obtain ⟨t,ht,s,hs⟩ := r.voucher.reach r.healthy h
  exact ⟨t,s,ht,hs⟩

end Recipe

/-- All offers issued from recipes for this operation meet the condition. -/
def Issues (P : Post A σ Unit X) (j : ℕ) (ξ : X.E) (h : Offer A σ → Prop) :=
  ∀ ⦃i⦄ (r : P.Recipe j ξ i), h r.offer

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
