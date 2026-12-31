module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Outline

/-!
# Price charts

Sibling of Outline: a chart for every score; sale addresses; the basic price discount.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Crystal

/-- Cuts indexed by score, depth, fee. -/
abbrev Chart (ι F : Type) (α : Type*) :=
  F → (ι → ℝ) → ℝ → α

/-- An address in a chart. -/
structure Addr (ι F : Type) where
  score : F
  point : ι → ℝ
  fee : ℝ

variable {ι F : Type} {α : Type*}

def Addr.bill (D : Chart ι F α) (a : Addr ι F) : α :=
  D a.score a.point a.fee

def Addr.cut [Fintype ι] (price : ι → ℝ) (w : ℝ) (a : Addr ι F) : Addr ι F :=
  ⟨a.score, a.point, a.fee - (w + a.point ⬝ᵥ price)⟩

def pile [SemilatticeSup α] [OrderBot α] (D : Chart ι F α) (l : List (Addr ι F)) :=
  l.foldr (fun a x => a.bill D ⊔ x) ⊥

variable [Lattice α] [OrderBot α] [Ranked α]

/-- Rank charged to a given address relative to a list. -/
def charge (D : Chart ι F α) (a : Addr ι F) (l : List (Addr ι F)) :=
  gap (a.bill D) (pile D l)

variable [Fintype ι]

/-- Discounted charge. -/
def discount (D : Chart ι F α) (price : ι → ℝ) (w : ℝ)
    (a : Addr ι F) (l : List (Addr ι F)) :=
  charge D (a.cut price w) (l.map (Addr.cut price w))

/-- Every stencil near this point can be paid for at discount. -/
def PaysNear (D : Chart ι F α) (z : ι → ℝ) :=
  ∀ p : ι → ℝ, 0 ≤ p → ∃ A ∈ nhds z,
  ∀ (w : ℝ), 0 ≤ w → ∀ (a : Addr ι F) (l : List (Addr ι F)),
    (∀ r ∈ a :: l, r.point ∈ A) → discount D p w a l ≤ charge D a l

def Pays (K : Set (ι → ℝ)) (D : Chart ι F α) :=
  ∀ z ∈ K, PaysNear D z

/-- Exact call law for a single score. -/
def Clear (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → α) (c : ℝ) :=
  ∀ z ∈ K, ∀ h, gap (D z h) ⊥ = c * simplexCall z h

variable [Zero F] [Preorder F] [Lowers α]

/-- A collection of nested Outlines with a simple score scaling law. -/
structure Tidy (K : Set (ι → ℝ)) (δ : F → ℝ) (D : Chart ι F α) : Prop where
  outline (s) : Outline K (D s)
  anti {z s t} : z ∈ K → s ≤ t → ∀ h, D t z h ≤ D s z h
  scale {z} : z ∈ K → ∀ s h, gap (D s z h) ⊥ = δ s * gap (D 0 z h) ⊥

/-- Exact certificate, convenient full-strength form. -/
structure ClearChart (K : Set (ι → ℝ)) (δ : F → ℝ) (D : Chart ι F α) (c : ℝ) : Prop extends
    Tidy (wing K) δ D where
  nonneg : 0 ≤ c
  clear : Clear (wing K) (D 0) c
  pays : Pays K D
  inter {z s t h H} :
    z ∈ wing K → s ≤ t → h ≤ H → D s z h ⊓ D t z H = D t z h
end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
