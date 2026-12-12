module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Gate
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckModels
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric TopologicalSpace PowerSeries
open scoped Matrix.Norms.L2Operator

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
  {R V : Type}

/-- Holomorphic frame extending meromorphically with pole bounds.
`extend` uses value zero off the open (irrelevant for meromorphicity and order). -/
structure Mast (r : Roof p) (P : ℕ) (F : r.T → Matrix R V ℂ) : Prop where
  hol : ∀ i j, Hol (fun x => F x i j)
  poles : ∀ i j (c : Tile r.cap.X) {z}, z ∈ c.source →
    let f := Function.extend r.cap.ι (fun x => F x i j) (fun _ => 0) ∘ c
    MeromorphicAt f z ∧ ((-(P : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z

/-- Frame and right inverse, equivariant. -/
structure Rig [Fintype R] [Fintype V] [DecidableEq R] (r : Roof p)
    (ρ : deck r.b → Matrix R R ℂ) (P : ℕ) (F : r.T → Matrix R V ℂ)
    (G : r.T → Matrix V R ℂ) : Prop where
  mastF : Mast r P F
  mastG : Mast r P G
  rightInv : ∀ x, F x * G x = 1
  equivF : ∀ γ : deck r.b, ∀ x, F (γ.val x) = ρ γ * F x
  equivG : ∀ γ : deck r.b, ∀ x, G (γ.val x) * ρ γ = G x

/-- Uniformity data for frames on the same cover (even with varying dimensions). -/
structure Badge (r : Roof p) where
  pole : ℕ
  bound : Set r.T → ℝ

/-- Acknowledges estimates (compact bounds on the open in operator norm). -/
structure Badge.Covers [Fintype R] [Fintype V] [DecidableEq R] [DecidableEq V] {r : Roof p}
    (b : Badge r) (ρ : deck r.b → Matrix R R ℂ)
    (F : r.T → Matrix R V ℂ) (G : r.T → Matrix V R ℂ) : Prop where
  rig : Rig r ρ b.pole F G
  le : ∀ {K : Set r.T}, IsCompact K → ∀ x ∈ K, ‖F x‖ + ‖G x‖ ≤ b.bound K

open Filter Topology

lemma ink_local (r : Roof p) : IsLocalHomeomorph ((↑) ∘ r.b : r.T → ℂ) :=
  U.isOpenEmbedding'.isLocalHomeomorph.comp r.b_reg.cover.isLocalHomeomorph

/-- Series in the local coordinate centered at x (projection to the base),
with scaling (`z` maps to coordinate `s * z`). -/
def ink (r : Roof p) (x : r.T) (s : ℂ) (F : r.T → Matrix R V ℂ) : Matrix R V ℂ⟦X⟧ :=
  let e := (ink_local r x).choose
  Matrix.of fun i j => taylorSeries 0 (fun z => F (e.symm ((r.b x).val + s * z)) i j)

lemma ink_eq {r : Roof p} {x : r.T} {s : ℂ} {F : r.T → Matrix R V ℂ} {i : R} {j : V}
    {f : ℂ → r.T} (hf : Tendsto f (𝓝 0) (𝓝 x))
    (hf' : ∀ᶠ z in 𝓝 0, (r.b (f z)).val = (r.b x).val + s * z) :
    ink r x s F i j = taylorSeries 0 (fun z => F (f z) i j) := by
  let e := (ink_local r x).choose
  obtain ⟨hx, he⟩ := (ink_local r x).choose_spec
  simp only [ink, ← show e = (ink_local r x).choose from rfl, Matrix.of_apply]
  refine taylorSeries_congr ?_
  filter_upwards [hf', hf.eventually (e.open_source.eventually_mem hx)] with z hz hz'
  have hez : (r.b (f z)).val = e (f z) := congrFun he (f z)
  rw [← hz, hez, e.left_inv hz']

/-- Taylor endpoint gate: d input and output modes, m for intermediate truncation.
In the normalized variant (`normed = true`, for points over distinct bases),
use affine coordinates sending source center to 0, target to 1. -/
def step [Fintype R] [Fintype V] [DecidableEq R] [DecidableEq V] (r : Roof p)
    (d m : ℕ) (normed : Bool) (x y : r.T) (F : r.T → Matrix R V ℂ)
    (G : r.T → Matrix V R ℂ) : Matrix (R × Fin d) (R × Fin d) ℂ :=
  let δ := (r.b y).val - (r.b x).val
  let s := if normed then δ else 1
  gate d m (if normed then 1 else δ) (ink r x s G) (ink r y s F)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
