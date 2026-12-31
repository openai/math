module

public import OAI.NumberTheory.Langlands.Search.Rank
public import OAI.NumberTheory.Langlands.Search.Window
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Geometry input for the lower Gaussian search estimate

Normalized rectangle and jet-box data for each label. A marker template (a rectangle
replicated over the Θ strata) is charged an overhead for stratum rounding: this allows
applications with a fiberwise capacity, not just global capacity.

The geometry is common across scales; the spike scores themselves depend on scales.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

/-- Raw payload geometry, independent of scales. -/
structure Geo (g n : ℕ) (L : Type) where
  /-- Rectangle [x,x') × [0,h), full jets. -/
  rect : Lab g n 0 → ℝ → ℝ → ℝ → L
  /-- Initial jet segment at a site label. -/
  jet : Lab g n 0 → (i : Fin g) → Lab g n i.succ → ℝ → L
  /-- Opposite (terminal) jet segment, common to all site labels. -/
  opp : Lab g n 0 → Fin g → ℝ → L

namespace Geo

variable {g n : ℕ} {L : Type}

instance [Nonempty L] : Nonempty (Geo g n L) := by
  obtain ⟨x⟩ := ‹Nonempty L›
  exact ⟨⟨fun _ _ _ _ => x, fun _ _ _ _ => x, fun _ _ _ => x⟩⟩

def xMax (n : ℕ) : ℝ := 1 / N n
def yMax (n : ℕ) (c : ℝ) : ℝ := c / (N n : ℝ) ^ 5

/-- Valid rectangle arguments. -/
structure RectOK (n : ℕ) (c x x' h : ℝ) : Prop where
  left : -xMax n ≤ x
  le : x ≤ x'
  right : x' ≤ xMax n
  nonneg : 0 ≤ h
  top : h ≤ yMax n c

/-- Rectangular marker template charge across strata. -/
def charge (n : ℕ) (x x' h : ℝ) : ℝ := ((N n : ℝ) ^ 3 * (x' - x) + 10) * h

abbrev Sites (g n : ℕ) := (i : Fin g) → Lab g n i.succ

variable (G : Geo g n L)

def payload (c : ℝ) (ℓ : Lab g n 0) : L :=
  G.rect ℓ (-xMax n) (xMax n) (yMax n c)

variable [CompleteLattice L]

/-- Box restricting the rectangle further by jet intervals [s,t). -/
def box (ℓ : Lab g n 0) (x x' h : ℝ) (j : Sites g n) (s t : Fin g → ℝ) : L :=
  G.rect ℓ x x' h ⊓ ⨅ i, (G.jet ℓ i (j i) (t i) ⊓ G.opp ℓ i (s i))

variable [Ranked L]

/-- Input properties. Used with positive `c`, positive `den L`, `CutOK L`. -/
structure Valid (c : ℝ) : Prop where
  rect_mono (ℓ) {x x' h y y' k} :
    RectOK n c x x' h → RectOK n c y y' k → y ≤ x → x' ≤ y' → h ≤ k →
    G.rect ℓ x x' h ≤ G.rect ℓ y y' k
  rect_adjacent (ℓ) {x y z h} :
    RectOK n c x y h → RectOK n c y z h →
    G.rect ℓ x y h ⊓ G.rect ℓ y z h = ⊥
  jet_mono (ℓ i a) : MonotoneOn (G.jet ℓ i a) (Set.Icc 0 1)
  jet_one (ℓ i a) : G.jet ℓ i a 1 = G.payload c ℓ
  opp_anti (ℓ i) : AntitoneOn (G.opp ℓ i) (Set.Icc 0 1)
  opp_zero (ℓ i) : G.opp ℓ i 0 = G.payload c ℓ
  box_rank (ℓ) {x x' h} (j) (s t : Fin g → ℝ) :
    RectOK n c x x' h →
    (∀ i, s i ∈ Set.Icc 0 1) → (∀ i, t i ∈ Set.Icc 0 1) →
    rk (G.box ℓ x x' h j s t) =
      den L * ((x' - x) * h * ∏ i, max (t i - s i) 0)
  jets_direct (ℓ) (i : Fin g) {α : Type} [Fintype α]
      (j : α → Lab g n i.succ) (t : α → ℝ) :
    Function.Injective j → (∀ a, t a ∈ Set.Icc 0 1) → (∑ a, t a) ≤ 1 →
    rk (⨆ a, G.jet ℓ i (j a) (t a)) = ∑ a, rk (G.jet ℓ i (j a) (t a))
  rects_direct {α : Type} [Fintype α]
      (x x' h : α → ℝ) (j : α × Θ n → Lab g n 0) :
    (∀ a, RectOK n c (x a) (x' a) (h a)) →
    (∑ a, charge n (x a) (x' a) (h a)) ≤ 1 →
    Function.Injective j → (∀ z, (j z).1 = z.2) →
    rk (⨆ z, G.rect (j z) (x z.1) (x' z.1) (h z.1)) =
      ∑ z, rk (G.rect (j z) (x z.1) (x' z.1) (h z.1))

/-- One-sided containment in bump levels, with second moment normalization. -/
structure Fits (p : Cfg g n) (F : Labels g n → Win g n → Score L) : Prop where
  inRange (ℓ s) : (F ℓ s).InRange 0 1
  moment (ℓ s) : (F ℓ s).pair (F ℓ s) = den L * p.σ ^ 2
  level (ℓ : Labels g n) (s) {x x' h} (t : Fin g → ℝ) :
    RectOK n p.c x x' h →
    p.δ * (offset g n s - 1) ≤ x → x' ≤ p.δ * offset g n s →
    (∀ i, t i ∈ Set.Icc 0 1) →
    G.rect (ℓ 0) x x' h ⊓ (⨅ i, G.jet (ℓ 0) i (ℓ i.succ) (t i)) ≤
      (F ℓ s).ge (1 - h / p.y0 - ∑ i, t i / p.v i.succ)

end Geo

end OAI.NumberTheory.Langlands.Search
