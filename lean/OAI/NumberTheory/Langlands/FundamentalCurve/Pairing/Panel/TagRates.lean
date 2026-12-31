module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Tags
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fold

/-! # Pricing property of tags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {B : CommAlgCat.{0} k}

variable (F : Panel K b B) (m : Marking K b)

/-- The elementary symbol of each raw point exists. -/
def HasSimple (d : Deco B) : Prop :=
  ∀ p, IsSymbol d (fun _ => F.cutPoint p)

/-- Tail cost estimate on any countable family after a movement. -/
def Rates (d : Deco B) : Prop :=
  ∀ {ι : Type} [Countable ι] (x : ι → Symbol d) (v : ι → Legs n m.E) (s : ι → ℝ),
    (∀ i, F.Tagged m (x i) (v i)) → (∀ i, ‖v i‖ < s i) →
    ∀ᶠ r in F.folds d, ∃ b : Budget B, b.Valid d ∧ ∀ i,
      ∀ᶠ j in atTop, b.Pays (𝟙 _) d ((Symbol.map r.hom (x i)) j) (s i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
