module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteExperiment

/-!
# Branch consequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {I : Type}

/-- Probe measures agree. -/
def Tracks (x y : I) (X : Edges D I) (u : X.space) (Y : Edges D I) (v : Y.space) :=
  ∀ i j : I, i ≠ j → ¬ isPair x y i j → X.S i j u = Y.S i j v

variable {x y : I} {X Y Z : Edges D I} {u : X.space} {v : Y.space} {w : Z.space}

omit [Group D] [TopologicalSpace D] [Setup D] in
lemma Tracks.symm (h : Tracks x y X u Y v) : Tracks x y Y v X u :=
  fun i j a b => (h i j a b).symm

omit [Group D] [TopologicalSpace D] [Setup D] in
lemma Tracks.trans (h : Tracks x y X u Y v) (k : Tracks x y Y v Z w) :
    Tracks x y X u Z w := fun i j a b => (h i j a b).trans (k i j a b)

/-- A fusion rotation. -/
def Fuses (x y : I) (X : Edges D I) (u : X.space) (l : kerTime D) :=
  ∀ k, k ≠ x → k ≠ y → ∀ f : D → ℝ, NTest univ f →
    X.score k y f u = X.score k x (fun d => f (d * (l : D))) u

/-- Along a branch. -/
structure Sweep (z : I → ℝ) (x y : I) (X : Edges D I) (B : ℝ → Edges D I) : Prop where
  ne : x ≠ y
  hx : z x = 1
  hy : z y = 1
  tie : X.Good z
  good (r : ℝ) (hr : 1 < r) : (B r).Good z
  totals (r : ℝ) (hr : 1 < r) : (B r).Totals z (branchExtra x y r)
  probe (r : ℝ) (hr : 1 < r) (p : Probe D z) (hp : ¬isPair x y p.i p.j) (c : ℝ) :
    (B r).mean.expect (fun ω => max (c - (B r).read p ω) 0) =
      X.mean.expect (fun ω => max (c - X.read p ω) 0)
  along (r R : ℝ) (hr : 1 < r) (hR : r < R) :
    X.Comparison (B r) (B R) ((r-1)/(R-1)) (fun _ _ _ => NTest univ)

lemma Experiments.Branch.sweep [Finite I] {E : Experiments D} {z : I → ℝ} {B : ℝ → Edges D I}
    (hb : E.Branch z x y B) (ne : x ≠ y) (hx : z x = 1) (hy : z y = 1)
    (ht : (E.atPrice z).Good z) :
    Sweep z x y (E.atPrice z) B :=
  ⟨ne,hx,hy,ht,hb.good,hb.totals,hb.probe,hb.along⟩

/-- Probe outcomes at the tie predict the exceptional edge. -/
def Predicts (x y : I) (X : Edges D I) (u : X.space) :=
  ∀ v, Tracks x y X u X v → X.S x y u = X.S x y v

/-- An open set avoiding fusion rotations for these probe outcomes. -/
def Avoids (x y : I) (X : Edges D I) (u : X.space) (U : Set D) :=
  IsOpen U ∧ ∀ l, Fuses x y X u l → (l : D) ∉ U

/-- Conclusions for given probe outcomes. -/
structure FusionInfo (x y : I) (X : Edges D I) (u : X.space) (B : ℝ → Edges D I)
    (l : kerTime D) : Prop where
  fuses : Fuses x y X u l
  excess (hp : Predicts x y X u) (U : Set D) (hu : Avoids x y X u U)
    (r : ℝ) (hr : 1 < r) (v) (hv : Tracks x y X u (B r) v) :
    X.S x y u ≤ (B r).S x y v ∧
    (X.S x y u).restrict U = ((B r).S x y v).restrict U
  self (hp : Predicts x y X u) (U : Set D) (hu : Avoids x y X u U)
    (K : Set D) (hk : IsCompact K) (hk' : K ⊆ {1}ᶜ) :
    X.S x y u (K * {(l : D)}) ≤ lam K ∧
    (K * {(l : D)} ⊆ U → lam K ≤ X.S x y u (K * {(l : D)}))

structure FusionLaws (x y : I) (X : Edges D I) (B : ℝ → Edges D I) : Prop where
  track (r : ℝ) (hr : 1 < r) (v) : ∃ u, Tracks x y X u (B r) v
  fuse (u : X.space) : ∃ l, FusionInfo x y X u B l

def FusionTheorem : Prop :=
  ∀ ⦃D : Type⦄ [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] [AtPrime D]
    {I : Type} {z : I → ℝ} {x y : I} {X : Edges D I} {B : ℝ → Edges D I},
    Sweep z x y X B → FusionLaws x y X B

lemma FusionTheorem.fusionResult (h : FusionTheorem) : FusionResult := by
  intro D _ _ _ _ _ E I _ z hz i j ne hi hj u
  obtain ⟨B,hb⟩ := E.branched.branches z hz i j ne hi hj
  obtain ⟨l,hl⟩ := (h (hb.sweep ne hi hj (E.ordinary.good z hz))).fuse u
  exact ⟨l,hl.fuses⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
