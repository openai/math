module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.AffineHoles
public import Mathlib.Analysis.Meromorphic.Order

/-! Assembly spec: holes over a line. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace Set Metric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Topology Filter

variable {U : Opens ℂ} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]

structure Clear [IsSurface T] (p : T → U) : Prop where
  source (x : T) : (window p x).source = circ U (p x)
  zero (x : T) : (0 : ℂ) ∈ (window p x).source
  ball (x : T) {r : ℝ} : closedBall (p x : ℂ) r ⊆ (U : Set ℂ) →
    closedBall 0 r ⊆ (window p x).source
  center (x : T) : window p x 0 = x
  add (x : T) {z} : z ∈ (window p x).source → (p (window p x z) : ℂ) = (p x : ℂ) + z
  continuousAt (x : T) {z} : z ∈ (window p x).source →
    ContinuousAt (fun v : T × ℂ => window p v.1 v.2) (x, z)
  deck_eq (γ : deck p) (x : T) {z} : z ∈ (window p x).source →
    window p (γ.val x) z = γ.val (window p x z)
  shift (x : T) {z w : ℂ} (hz : z ∈ (window p x).source) (hw : w ∈ (window p (window p x z)).source)
      (hs : z + w ∈ (window p x).source) :
    window p (window p x z) w = window p x (z + w)
  shift_ev (x : T) {z} (hz : z ∈ (window p x).source) :
    ∀ᶠ w in 𝓝 0, window p (window p x z) w = window p x (z + w)
  recenter (x : T) :
    ∀ᶠ y in 𝓝 x, (p y : ℂ) - p x ∈ (window p x).source ∧ window p x ((p y : ℂ) - p x) = y

namespace Roof
variable {p : T → U}

structure Clean (r : Roof p) : Prop where
  clear : Clear r.b
  source (x) : (r.win x).source = (window r.b x).source
  apply (x : r.T) (z : ℂ) : r.win x z = r.cap.ι (window r.b x z)
  duo_legal {x y : r.T} {l : ℝ} : Twins U (r.b x) (r.b y) l → Legal (r.duo x y l)
  duo_disk {x y : r.T} {l : ℝ} :
    ∀ i, (r.duo x y l i).disk ⊆ range r.cap.ι
  connected : ConnectedSpace r.cap.X

structure World (r : Roof p) : Prop where
  hol : Hol r.globe
  coord (x : r.T) : r.coord (r.cap.ι x) = r.b x
  mero (t : Tile r.cap.X) {z} : z ∈ t.source → MeromorphicAt (r.coord ∘ t) z
  order (t : Tile r.cap.X) {z} (hz : z ∈ t.source) (x : r.T)
      (h : ∀ γ : deck r.b, t z ≠ r.cap.ι (γ.val x)) :
    0 ≤ meromorphicOrderAt (fun w => (r.coord (t w) - (r.b x : ℂ))⁻¹) z
  fiber (x : r.T) (y : r.cap.X) :
    r.globe y = (r.b x : ℂ) ↔ ∃ γ : deck r.b, y = r.cap.ι (γ.val x)

end Roof

class Portage : Prop where
  edges_symm {U : Opens ℂ} {a b : ℂ} {C k : ℝ} :
    Edges U a b C k → Edges U b a C k
  edges_mono {U : Opens ℂ} {a b : ℂ} {C D k : ℝ} :
    Edges U a b C k → 0 ≤ k → C ≤ D → Edges U a b D k
  twins {U : Opens ℂ} {a b : ℂ} {C k l : ℝ} :
    Edges U a b C k → l ≤ -C*k - 1 → Twins U a b l
  twins_symm {U : Opens ℂ} {a b : ℂ} {l : ℝ} : Twins U a b l → Twins U b a l
  twins_mono {U : Opens ℂ} {a b : ℂ} {l m : ℝ} : Twins U a b l → m ≤ l → Twins U a b m
  clear {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : S → U} :
    Hol p → IsCoveringMap p → Clear p
  clean {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U} (r : Roof p) :
    r.Clean
  world {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U} (r : Roof p) :
    (U : Set ℂ)ᶜ.Finite → r.World
  through {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : S → U} (r : Roof p) :
    Hol p → IsCoveringMap p → ∀ (x : S) {z}, z ∈ (window p x).source →
      window r.b (r.q x) z = r.q (window p x z)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
