module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.AnnularEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DualLine

/-!
# Scalar meromorphic graph statements for *Arithmetic estimates*

Prose claims and backing, §C.3. Coordinates are unit-normalized;
negative mode number k counts from 0 (exponent -k-1).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

variable {ι : Type}

namespace Seed

variable (s : Seed S ι) (P : ι → Port S)

def Frames : Prop :=
  ∀ i, ∀ x ∈ (P i).disk, s.line.Frame (s.portFrame i) x

/-- A meromorphic section with prescribed poles and no others,
using finite-part convention (subtract to get holomorphic even
at the center itself; polar terms assigned zero at center). -/
structure Expansion {n : ℕ} (a : ι × Fin n → ℂ) (f : S → ℂ) : Prop where
  regular (x : S) (hx : ∀ i, x ≠ (P i).center) : s.line.Regular f x
  poles (i : ι) : AnalyticAt ℂ
    (fun z => f (place (P i) z) / s.portFrame i (place (P i) z)
      - ∑ k : Fin n, a (i,k) / z ^ (k.val+1)) 0

/-- Positive output coefficients. -/
def response [Fintype ι] {n : ℕ} (a : ι × Fin n → ℂ) (i : ι) (k : ℕ) : ℂ :=
  ∑ j : ι × Fin n, s.G P i j.1 k j.2 * a j

/-- Holomorphic section solve, uniqueness, coefficients, jet evaluations. -/
structure Readings [Fintype ι] : Prop where
  solves (n : ℕ) (a : ι × Fin n → ℂ) :
    ∃! f, s.Expansion P a f
  coeffs {n : ℕ} {a : ι × Fin n → ℂ} {f : S → ℂ}
      (hf : s.Expansion P a f) (i : ι) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => s.response P a i k * z ^ k)
      (f (place (P i) z) / s.portFrame i (place (P i) z)
        - ∑ k : Fin n, a (i,k) / z ^ (k.val+1))
  taylor {n : ℕ} {a : ι × Fin n → ℂ} {f : S → ℂ}
      (hf : s.Expansion P a f) {t : Scope S} (ht : t.Ready s P) (x : S) (hx : x ∈ wet P) :
    ∀ᶠ y in 𝓝 x, HasSum
      (fun k : ℕ => (∑ j : ι × Fin n, s.jet P t x k j.1 j.2 * a j)
        * (t.height y - t.height x)^k)
      (f y / t.frame y)
  jet_hol {t : Scope S} (ht : t.Ready s P) (x : S) (hx : x ∈ wet P)
      (k : ℕ) (j : ι) (l : ℕ) :
    HolAt (fun y => s.jet P t y k j l) x
  decay : ∃ a > 0, ∃ C > 0, ∀ i j m l,
    ‖s.G P i j m l‖ ≤ C * Real.exp (-a * ((m : ℝ) + l + 1))

/-- Dual line and port frames. -/
structure Dual (d : Seed S ι) : Prop where
  line : s.line.Dual d.line
  frame (i : ι) : d.portFrame i = dh (coord (P i)) / s.portFrame i

/-- The dual graph is the annihilator. Pairing finite because finite
negative supports (matching exponents k and -k-1). Also exactly on
truncating [-n,n). -/
structure Annihilator [Fintype ι] (d : Seed S ι) : Prop where
  all (n : ℕ) (a : ι × Fin n → ℂ) (b : ι → ℕ → ℂ) :
    b = d.response P a ↔
      ∀ (m : ℕ) (v : ι × Fin m → ℂ),
        (∑ i : ι × Fin n, s.response P v i.1 i.2 * a i) +
        (∑ i : ι × Fin m, v i * b i.1 i.2) = 0
  finite (n : ℕ) (a b : ι × Fin n → ℂ) :
    b = (d.mat P n n).mulVec a ↔
      ∀ v, ((s.mat P n n).mulVec v) ⬝ᵥ a + v ⬝ᵥ b = 0

end Seed

/-- Lexical checks on local line vocabulary and scope condition. -/
structure Germs (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] : Prop where
  coord_iff (h : S → ℂ) (x) : Coord h x ↔ HolAt h x ∧ dh h x ≠ 0
  open_coord (h : S → ℂ) : IsOpen {x | Coord h x}
  chart (x : S) : Coord (chartAt ℂ x) x
  basis_frame (L : Line S) (x y : S) (hy : y ∈ L.domain x) :
    L.Frame (L.basis x) y
  regular (L : Line S) (e f : S → ℂ) (x : S) (he : L.Frame e x) :
    L.Regular f x ↔ HolAt (f / e) x
  open_frame (L : Line S) (e : S → ℂ) : IsOpen {x | L.Frame e x}

/-- Assertions for any port set. -/
structure Book [Fintype ι] (P : ι → Port S) : Prop where
  chart (i : ι) (x : S) (hx : x ∈ (P i).disk) : Coord (coord (P i)) x
  tile (i : ι) :
    ∃ t : Tile S, closedBall 0 1 ⊆ t.source ∧ t.target = (P i).tile.target ∧
      Set.EqOn (place (P i)) t t.source ∧ EqOn (coord (P i)) t.symm t.target ∧
      t 0 = (P i).center ∧ t '' closedBall 0 1 = (P i).disk ∧
      t '' ball 0 1 = (P i).tile '' ball 0 (P i).radius
  wet_eq [PreconnectedSpace S] [Nonempty ι] :
    wet P = (⋃ i, (P i).tile '' ball 0 (P i).radius)ᶜ
  frame (i : ι) (L : Line S) : ∃ e, ∀ x ∈ (P i).disk, L.Frame e x
  scope (s : Seed S ι) : ∃ t : Scope S, t.Ready s P
  domain (s : Seed S ι) (t : Scope S) (ht : t.Ready s P) :
    ∃ U : Set S, IsOpen U ∧ wet P ⊆ U ∧ (∀ i, (P i).center ∉ U) ∧
      ∀ x ∈ U, Coord t.height x ∧ s.line.Frame t.frame x
  exists_good : ∃ s : Seed S ι, s.Good P
  good_genus [ConnectedSpace S] {g : ℕ} (hg : Genus S g) :
    ∃ s : Seed S ι, s.Good P ∧ s.line.HasDegree (g-1 : ℤ)
  margin (s : Seed S ι) (hs : s.Good P) :
    ∃ b > 0, Legal (puff P b) ∧ s.Good (puff P b)
  criterion [ConnectedSpace S] [Nonempty ι] (s : Seed S ι) (hs : s.Frames P) :
    s.line.Acyclic ↔ ∀ (n : ℕ) (a : ι × Fin n → ℂ), ∃! f, s.Expansion P a f
  readings (s : Seed S ι) (hs : s.Good P) : s.Readings P
  dual_exists (s : Seed S ι) : ∃ d : Seed S ι, s.Dual P d
  duality (s d : Seed S ι) (hs : s.Good P) (hd : s.Dual P d) :
    d.Good P ∧ s.Annihilator P d

/-- §C.3 scalar meromorphic graph. -/
structure Pages : Prop where
  germs {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] :
    Germs S
  genus (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] [ConnectedSpace S] :
    ∃ g, Genus S g
  book {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S]
      {ι : Type} [Fintype ι] (P : ι → Port S) (hp : Legal P) :
    Book P

/-- Calibration of annulus setup in AnnulusConstruction. -/
structure Silver : Prop where
  surface : IsSurface (OnePoint ℂ)
  connected : ConnectedSpace (OnePoint ℂ)
  near : Sail.land.target = {OnePoint.infty}ᶜ
  far : Sail.sea.target = {OnePoint.some 0}ᶜ
  z (a : ℝ) (x : ℂ) : coord (rings a false) x = x
  y (a : ℝ) (x : ℂ) (hx : x ≠ 0) :
    coord (rings a true) x = (Real.exp a : ℂ) / x
  at_infty (a : ℝ) : coord (rings a true) OnePoint.infty = 0
  region {a : ℝ} (ha : 0 < a) :
    wet (rings a) = (OnePoint.some '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp a})

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
