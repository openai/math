module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle
public import OAI.NumberTheory.Langlands.LatticeModifications.WeaveBook

/-!
# Vacuum input at a deck

Bridge from the trace tests to signed-word positivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply
open scoped Ac

variable {N : Ac.{0}} [Tensor N]

/-- Tensor separation across slots for ordinary pages. -/
def Book.Separates (b : Book N Badge) (B : Badges) : Prop :=
  ∀ {A D E : Badges}, CatWords A D E → E ⊆ B → Disjoint A.slots D.slots →
    (b.mul A D E).IsIso

def Dust.Cell.slots (c : Dust.Cell Badge) : Finset ℕ :=
  Badges.slots c.A ∪ c.G.biUnion Badges.slots

/-- Separation for signed pages (on any cells). -/
def Dust.Weave.Separates (w : Dust.Weave N Badge) (B : Badges) : Prop :=
  ∀ {c d e : Dust.Cell Badge}, Dust.Join c d e → e.Fits B → Disjoint c.slots d.slots →
    (w.mult c d e).IsIso

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Vacuum

def Tray.slower (T : Tray) (x y : Badge) : Prop :=
  T.zoom x.lane < T.zoom y.lane ∨ (T.zoom x.lane = T.zoom y.lane ∧ y.exp < x.exp)

def Tray.shelf (T : Tray) (F : Face) : Shelf :=
  ⟨T.badges, F, T.slower⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Filter Dust
open scoped Topology

/-- Pointwise assumptions. -/
structure Stock {N : Ac.{0}} [Tensor N] (B : Badges) (c : Cost N)
    (w : Weave N Badge) : Prop where
  workshop : c.Workshop
  valid : w.Valid B
  light : w.toMill.Light c.rank B
  sep : w.b.Separates B
  signed_sep : w.Separates B

def restrict (x : Col → ℝ) (s : ℕ) (c : Col) : ℝ :=
  if c.1 = s then x c else 0

/-- Slot volumes in a compact family; total active volume obtained at
distinguished point. -/
structure Album where
  Θ : Type
  [top : TopologicalSpace Θ]
  [compact : CompactSpace Θ]
  vol : Θ → ℕ → (Col → ℝ) → ℝ
  continuous : ∀ s, Continuous (fun z : Θ × (Col → ℝ) => vol z.1 s z.2)
  center : Θ

attribute [instance] Album.top Album.compact

def Album.total (V : Album) (F : Face) (x : Col → ℝ) : ℝ :=
  ∏ s ∈ F.slots, V.vol V.center s (restrict x s)

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]

structure Ready (D : Deck U) (F : Face)
    (r : I → RateCard) (c : ∀ i, Cost (N i))
    (w : ∀ i, Weave (N i) Badge)
    (vol : (Col → ℝ) → ℝ) : Prop where
  valid : D.Valid
  nonempty : D.Nonempty
  covers : D.Covers F
  continuous : Continuous vol
  stock : ∀ᶠ i in U.f, Stock (D.tray i).badges (c i) (w i)
  traces : ∃ (V : Album) (θ : I → V.Θ) (T : Tune),
    (∀ x, 0 ≤ x → F.supports x → V.total F x = vol x) ∧
    Tendsto θ U.f (𝓝 V.center) ∧
    ∀ᶠ i in U.f, Oracle (D.epoch.inn i) ((D.tray i).shelf F)
      T r c w (V.vol (θ i))

class VacuumKit : Prop where
  positive {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {D : Deck U} {F : Face}
    {r : I → RateCard} {c : ∀ i, Cost (N i)}
    {w : ∀ i, Weave (N i) Badge}
    {vol : (Col → ℝ) → ℝ} :
    F.Nonempty → Ready D F r c w vol →
    Positive U D.kit F (fun i => (r i).scale)
      (fun i => (D.tray i).weaveBook (w i)) c vol

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
