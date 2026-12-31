module
public import OAI.NumberTheory.Langlands.Reservoir.Timber
public import OAI.NumberTheory.Langlands.TriCat.Cuff

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT DG Filter
variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open _root_.CategoryTheory
variable {C : TriCat.{0}} {y : (H.grove.seeds eff).Rep C}


/-- Both complementary periods present the width-reduction as quotient and subobject. -/
@[expose]
def Pier (y : (G).Rep C) (w d : ℝ) (x : (G).Obj) {T : C} (q : y.obj x ⟶ T) :=
  ∀ f g, Anchor d x f → Anchor (w-d) x g → TriCat.CuffPair (y.map f) q (y.map g)

/-- Local width-reduction witnesses, with no coherence required. -/
@[expose]
def Breakwater (y : (G).Rep C) (w : ℝ) :=
  ∀ d, 0 < d → d ≤ w → ∀ x, ∃ (T : C) (q : y.obj x ⟶ T), Pier y w d x q

end OAI.NumberTheory.Langlands.Reservoir
