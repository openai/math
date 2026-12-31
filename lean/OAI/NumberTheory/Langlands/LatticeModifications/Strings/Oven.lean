module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tuning
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Channels
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Gold

/-!
# Further heat

Companion estimates to Steam, with the same dial, on actual epochs.
Works uniformly over fresh packed choices at each window, needing
tuple certificates only for the grains in question. Still use only
tests of binary matrices, but now estimate with possibly bigger
subtraction divisor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open Supply Vacuum Dust Kiln Filter
open Mirror (Gear)
open scoped Ac

structure Solid (A : Gear) (b : Book A.N Badge) (S : Shelf) (m : Mill A.N Badge) :
    Prop where
  book : m.b = b
  onGear : A.On
  valid : m.Valid S.inventory
  light : m.Light A.c.rank S.inventory

section

variable (A : Gear) (m : Mill A.N Badge)

/-- Ready at the singleton, for each grain. -/
def StringsReady (t : Tuning) (G : Finset Badges) : Prop :=
  ∀ j ∈ G, Ready (t.arity j) A.c.rank (m.duo {j} j)

/-- Scores. -/
def cold (P : Curve) (G : Finset Badges) (a : ℝ) (t : Tuning) : ℝ :=
  Fintype.card (Bits G)*P a - P (a - t.debt G)

def hot (P : Curve) (G : Finset Badges) (a : ℝ) (t : Tuning) (w : ℝ) : ℝ :=
  Fintype.card (Bits G)*(P (a+w) - P a) -
    (P (a+w - t.debt G) - P (a - t.debt G)) + ∑ i : Pair G, P (a + t.width i.j)

/-- Packed fee estimate with optional last-assignment mask. -/
def Chilled (P : Curve) (c : Cell Badge) (a : ℝ) (t : Tuning) (u h δ : ℝ)
    (H : A.c.Cut (m.b.v c.A)) : Prop :=
  let L := A.c.comap (bipro.proj (m.cell c).X (Bits.top _)) (A.c.wr H (m.car c.G))
  h*u*(cold P c.G a t - δ) ≤ A.c.cost L (m.cell c).d (A.g.floor h _)

def Heated (P : Curve) (c : Cell Badge) (y : Badges) (a : ℝ)
    (t : Tuning) (u δ : ℝ) : Prop :=
  A.c.W*u*(hot P (c.G.erase y) a t (t.width y) - δ) ≤
    A.c.cost ⊤ (m.stack c.A c.G (c.G.erase y) y) ⊥

def Glazed (P : Curve) (c : Cell Badge) (X : Badges) (a : ℝ)
    (t : Tuning) (u h δ v e tol : ℝ) : Prop :=
  ∃ H, A.g.Slim h H ∧ Chilled A m P c a t u h δ H ∧
    ∀ (E : A.N), A.c.rank E = 1 → ∀ S : A.c.Cut (m.b.v c.A ⊗ₒ E), A.g.Slim h S →
      (A.c.size (⊤ : A.c.Cut (m.b.v c.A ⊗ₒ E)) - A.c.size (S ⊔ A.c.wr H E)
        ≤ h*u*tol) →
      A.g.SlimHall h (m.b.mul X c.A (X ∪ c.A)) S (e*v)

end

variable {I : Type}

structure Oven (U : UFrame I) (S : Shelf) (D : Dial) (r : I → RateCard)
    (A : I → Gear) (b : ∀ i, Book (A i).N Badge) (v : Volume) : Prop where
  curve_law {s L c a t} : Fee S s L c a t → D.CurveLaw (curve v s L)
  emit {s X j} : S.Unary s X → S.Unary s j → S.Lags j X → Disjoint X j →
    ∀ δ > 0, ∀ᶠ i in U.f, ∀ m, Solid (A i) (b i) S m →
      ∀ k, Ready k (A i).c.rank (m.duo {j} j) →
        ∀ H, H ⊆ S.inventory.powerset → j ∈ H →
          (A i).c.counter.loss (m.emit X (X ∪ j) H j false) ≤ (r i).unit X * δ
  ice {s L c a t} : Fee S s L c a t → ∀ δ > 0,
    ∀ᶠ i in U.f, ∀ m, Solid (A i) (b i) S m → StringsReady (A i) m t c.G →
      Chilled (A i) m (curve v s L) c a t ((r i).unit c.A) (A i).c.W δ ⊤
  coal {s L c a t} : Fee S s L c a t → ∀ y ∈ c.G, ∀ δ > 0,
    ∀ᶠ i in U.f, ∀ m, Solid (A i) (b i) S m → StringsReady (A i) m t c.G →
      Heated (A i) m (curve v s L) c y a t ((r i).unit c.A) δ
  frost {R ε μ s L c a t X} : 0 < R → 0 < ε → 0 < μ →
    Fee S s L c a t → S.Unary s X → S.Appends L c X →
    a ≤ R → UpTo R X → μ ≤ a - t.debt c.G →
    ∀ δ > 0, ∀ᶠ i in U.f, ∀ m, Solid (A i) (b i) S m →
      StringsReady (A i) m t c.G → Slabs (A i).g fun h =>
        Glazed (A i) m (curve v s L) c X a t ((r i).unit c.A) h δ
          ((r i).unit X) ε (D.tol R ε μ)

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
