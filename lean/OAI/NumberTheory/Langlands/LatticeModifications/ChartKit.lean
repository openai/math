module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart

/-!
# Chart kit

Interface to the algebraic results for mills, charts and signed books.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply
open scoped Ac

/-- Meter with zero-cost detection. -/
structure Supply.Cost.Strict {N : Ac.{0}} [Tensor N] (p : Cost N) : Prop extends p.Meter where
  detects {X Y : N} (f : Mor X Y) : p.cost f = 0 → f = 0

namespace Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N]

/-- Binary derivative lower estimate. Persists under cost-drop specialization. -/
def Weave.Firm {α : Type} [DecidableEq α] (w : Weave N α) (B : Finset α)
    (p : Cost N) : Prop :=
  ∀ A G j, j ∉ G → (Cell.mk A (insert j G)).Fits B → (∀ y ∈ G, Disjoint j y) →
    p.rank (w.v ⟨A,G⟩) - p.rank (w.v ⟨A,insert j G⟩) ≤
      p.loss (w.stack A (insert j G) G j) - p.rank (w.problem A (insert j G) G).col

structure FirmLaw (N : Ac.{0}) [Tensor N] (α : Type) [DecidableEq α] : Prop where
  sharp {w : Weave N α} {B} {p : Cost N} :
    p.Meter → w.toMill.Valid B → w.toMill.Light p.rank B → w.Sharp p B → w.Firm B p

variable {m : Mill K Badge} {G : TFun K N}

def Chart.Independent (g : Chart m G) (B : Badges) (rank : N → ℝ) : Prop :=
  ∀ A D E : Badges, CatWords A D E → E ⊆ B → Disjoint A.slots D.slots →
    rank (g.base E).v = rank (g.base A).v * rank (g.base D).v

structure ChartLaw (g : Chart m G) (B : Badges) : Prop where
  mill : m.Valid B → g.Quotient B → g.mill.Valid B
  cycles : m.Valid B → g.Quotient B →
    (∀ c : Cell Badge, c.Fits B → g.Splits c) → g.weave.Cycles B
  separates {p : Cost N} :
    m.b.Separates B → g.Quotient B → p.Strict → g.Independent B p.rank →
    g.book.Separates B
  sharp {p : Cost N} :
    g.Quotient B → p.Meter → (g.weave.Sharp p B ↔ g.Sharp B p)
  valid {p : Cost N} :
    m.Valid B → g.Quotient B → (∀ c : Cell Badge, c.Fits B → g.Splits c) →
    g.book.Separates B → p.Strict → g.Sharp B p → g.Valid B

  map {P : Ac.{0}} [Tensor P] (F : TFun N P) : g.Valid B → (g.map F).Valid B
  drag {G' : TFun K N} (η : G.TIso G') : g.Valid B → (g.drag η).Valid B
  map_firm {P : Ac.{0}} [Tensor P] (F : TFun N P) {p : Cost N} {q : Cost P} :
    (∀ X, q.rank (F X) = p.rank X) →
    (∀ {X Y : N} (f : Mor X Y), q.cost (F.map f) ≤ p.cost f) →
    q.Meter → g.weave.Firm B p → (g.map F).weave.Firm B q
  drag_firm {G' : TFun K N} (η : G.TIso G') {p : Cost N} :
    p.Meter → g.weave.Firm B p → (g.drag η).weave.Firm B p
  reflects {P : Ac.{0}} [Tensor P] (F : TFun N P) :
    (∀ {X Y : N} (f g : Mor X Y), F.map f = F.map g → f = g) →
    (∀ {X Y : N} (f : Mor X Y), (F.map f).IsIso → f.IsIso) →
    (g.map F).Valid B → g.Valid B

  agrees {m' : Mill K Badge} {g' : Chart m' G} :
    Chart.Agrees B g g' → Weave.Same B g.weave g'.weave
  agrees_map {m' : Mill K Badge} {g' : Chart m' G} {P : Ac.{0}} [Tensor P] (F : TFun N P) :
    Chart.Agrees B g g' → Chart.Agrees B (g.map F) (g'.map F)
  agrees_drag {m' : Mill K Badge} {g' : Chart m' G} {G' : TFun K N} (η : G.TIso G') :
    Chart.Agrees B g g' → Chart.Agrees B (g.drag η) (g'.drag η)

class ChartKit : Prop where
  law {K N : Ac.{0}} [Tensor K] [Tensor N] {m : Mill K Badge} {G : TFun K N}
    (g : Chart m G) (B) : ChartLaw g B
  firmLaw {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α] : FirmLaw N α
  weaveBook {N : Ac.{0}} [Tensor N] {w : Weave N Badge} {T : Tray} :
    T.Names → w.Valid T.badges → (T.weaveBook w).Valid T.kit.tokens

end Dust
end OAI.NumberTheory.Langlands.LatticeModifications

