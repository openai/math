module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.See

/-!
Tangent calculus interface for Year and Light.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

def thinZoom : Zoom UFrame.omega where
  ε i := 1 / ((i:ℝ) + 1)
  pos i := by positivity

lemma zoom_thin : Tendsto thinZoom.ε UFrame.omega.f (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop

universe u
open Crystal

section
variable {I : Type u} {U : UFrame I} {a : Sound U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}] {X : ∀ i, C i}
  {ι F : Type} [Fintype ι] [Preorder F] [Zero F]

structure Engine (K : Set (ι → ℝ)) (δ : F → ℝ) (D : Chart ι F (a.Pic X)) : Prop where
  /-- Complete certification given exact pressures. -/
  exactChart {c : ℝ} : 0 ≤ c → Clear K (D 0) c → ClearChart K δ D c
  /-- Contact on a central line suffices. -/
  touch {c : ℝ} : 0 ≤ c → SoftCap K (D 0) c →
    (0 < c → ∃ z ∈ K, ∀ h > 0, gap (D 0 z h) ⊥ = c * simplexCall z h) → ClearChart K δ D c
  /-- Unique asymptotic coefficient in recession. -/
  recession {c : ℝ} : 0 ≤ c → SoftCap K (D 0) c →
    (∀ z ∈ K, ∀ h > 0, ∀ t > 0, gap (D 0 (t • z) (t*h)) ⊥ = t * gap (D 0 z h) ⊥) →
    ∃ r, 0 ≤ r ∧ SoftCap K (D 0) r ∧ ∀ z ∈ K,
      Tendsto (fun t => gap (D 0 z t) ⊥ / simplexCall z t) atTop (𝓝 r)
  /-- Tangent spectrum available even in a boundary aim. -/
  slit {c : ℝ} (h : ClearChart K δ D c) {T : Type} {W : UFrame T} [W.CI]
    {Z : Zoom W} {z : ι → ℝ} {b : ℝ} {y : T → ι → ℝ} {H R : T → ℝ} :
    Aim Z K z b y H R → Nonempty (Z.Slit D δ c z b y H)

end
class TangentAPI : Prop where
  engine {I : Type u} {U : UFrame I} {a : Sound U}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
    [Serre.Available.{u}] {X : ∀ i, C i}
    {ι F : Type} [Fintype ι] [Preorder F] [Zero F]
    {K : Set (ι → ℝ)} {δ : F → ℝ} {D : Chart ι F (a.Pic X)} :
    GoodCone K → Tidy (wing K) δ D → Pays K D → (∀ s, 0 ≤ δ s) → Engine K δ D

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
