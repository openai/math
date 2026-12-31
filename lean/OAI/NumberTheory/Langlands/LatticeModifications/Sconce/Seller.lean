module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Blaze
public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Motet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Pricing
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Calendar

/-!
# Earnable shares by unary pricing

Primitive prices on Z, in physical units scaled down by θ. Currency c
in these scaled units; thus the physical currency unit is θc.
A flavorful touch is a witness tying such prices (at z) to a pose
observed at the tether. A window fixes the shallow labels,
so the touch includes a hit and a through-depth promise of all
receipt prices (under all gauges).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open FieldSetup Filter _root_.Topology Wall Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

structure Panes (h : Hall u l) where
  n : ℕ
  y : Fin n → (h.g.shape h.g.base).Coast
  U : Fin n → Set (l.setting Unit).D
  τ : ℝ

variable {h : Hall u l}

structure Panes.Clear (m : Panes h) : Prop where
  pos : 0 < m.τ
  roof : ∃ K, IsCompact K ∧ ∃ H, ∀ i, ∀ d ∈ m.U i, d () ∈ S.roof K H

abbrev Panes.basin (m : Panes h) (i : Fin m.n) :
    Basin (l.setting Unit) (h.g.shape h.g.base) where
  y := m.y i
  U := m.U i
  w := .const 1
  cap := 0

def Panes.Hit (m : Panes h) (t : ℝ) (r : h.q.Pair) : Prop :=
  let a : h.g.Sites h.z := fun _ => r
  ∃ i, (m.basin i).Hit (Rise.strings h.g.base a) (Rise.label a) (m.τ * t)

structure NearPair {i} (r : h.q.Pair) (x : h.pose i) : Prop where
  label : r.label = (h.pair x).label
  sync (s) : Tags.String.Synch 1 (r.string s) ((h.pair x).string s)


section
variable {x : h.Blaze} {b : ℕ} {I : Type} {Z : Type*}

set_option backward.isDefEq.respectTransparency.types false in
def Flavor (m : Panes h) (θ c : ℝ) (w : Bean Z Unit I)
    (D : ℕ) (π : I → x.G.marks.Song b)
    (χ : x.G.marks.Atom → ℝ) (η : ℝ)
    {i} (y : h.pose i) (z : Z) : Prop :=
  ∃ r : h.q.Pair, NearPair r y ∧ m.Hit (θ*c) r ∧
    ∀ j, w.Redeems (fun _ => χ) η z fun k price t =>
      Crochet.Target D x.ss h.z (fun _ => r) j (π k) (θ • price) (θ * t)

variable [Fintype I] [LinearOrder I] [Nonempty I]

/--
A share Δ in units of physical currency, backed for the Sky audience D.
The visible region E requires knot colors matching.
-/
structure Taste (w : Bean Z Unit I) (c : ℝ)
    (yummy : (Σ i, h.pose i) → Z → Prop)
    {a : Baste I} (k : a.knot)
    (D E : Set h.sky) (Δ : h.sky → ℝ) : Prop where
  home : D ⊆ h.home
  sub : E ⊆ D
  flavor (s) : s ∈ D → ∀ ε : ℝ, 0 < ε → ∀ᶠ y in s.f,
    ∃ z, yummy y z ∧ a.Hit w c z ∧
      (s ∈ E → k.colors = (a.grid w c z).close a.c.τ) ∧
      |Δ s - ∑ j ∈ k.paid, (a.grid w c z).bid j| < ε


variable [Serre.Available.{0}] (x : h.Blaze)

/-- If the auction estimate (in currency units) is backed by the physical readings,
we can price: worker duty pays the estimate with markup one,
and on the corresponding region can also be met to tolerance ε.
Currency unit worth θ*c. -/
def Serves (w : Bean Z Unit I) (θ c : ℝ)
    (yummy : (Σ i, h.pose i) → Z → Prop)
    (a : Baste I) (H ε : ℝ) : Prop :=
  ∀ k : a.knot, ∀ D E Δ,
    Taste w c yummy k D E Δ →
    ∃ low high,
      Pricing (h.tone x.P) (h.tone x.Q) D H low high ∧
      (∀ s ∈ D, θ*c * Δ s + θ*c ≤ low s) ∧
      (∀ s ∈ E, high s ≤ θ*c * Δ s + θ*c + ε * (θ*c))

variable {x}

lemma Serves.restrict {w : Bean Z Unit I} {θ c yummy a H ε}
    (g : Serves x w θ c yummy a H ε) {H'} (le : H' ≤ H) :
    Serves x w θ c yummy a H' ε := by
  intro k D E Δ t
  obtain ⟨l,u,p,b⟩ := g k D E Δ t
  exact ⟨l,u,p.restrict (Set.Subset.refl _) le,b⟩

end

variable [Serre.Available.{0}]

def SellerLaw (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {u : Fixture f} {h : Hall u l} (x : h.Blaze)
    {b D}, l.MeterSize b D →
    ∀ y, (∀ k, y k ∈ Set.Ioo 0 (x.G.full x.width k)) →
    (∀ i, 0 < x.G.hope p y i) →
    ∃ score : x.G.marks.Ranking b,
    ∀ {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
      (π : I → x.G.marks.Song b), StrictAnti (score.score ∘ π) →
    ∀ {Z : Type 1} (w : Bean Z Unit I), w.Law →
    ∀ θ > 0, ∀ η > 0, ∃ P > w.K^2, ∃ spread,
    ∀ (m : Panes h), m.Clear →
    ∀ (a : Baste I), a.Sound w spread →
    ∀ H > 0, ∀ ε > 0,
    ∀ᶠ c in 𝓝[>] (0:ℝ), a.Trial w P c →
      Serves x w θ c (fun t => Flavor m θ c w D π (x.G.hope p y) η t.2) a H ε

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
