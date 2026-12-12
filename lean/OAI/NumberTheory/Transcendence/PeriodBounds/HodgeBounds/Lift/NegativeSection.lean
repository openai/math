module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.GeometricPeriods

/-!
# The negative section

*Arithmetic estimates* H, K; *p-adic Schanuel*.
TR.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
open SurfaceMetric Filter Topology TopologicalSpace
open scoped Matrix.Norms.L2Operator

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
  {U V J : Type}

def onTile (r : Roof p) (c : Tile r.cap.X) (f : r.T → Matrix U J ℂ) (i : U) (j : J) :
    ℂ → ℂ :=
  Function.extend r.cap.ι (fun w => f w i j) (fun _ => 0) ∘ c

variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype J] [DecidableEq J]

structure Shadow (r : Roof p) (x : r.T) (s : ℂ) (d : ℕ)
    (ρ : deck r.b → Matrix U U ℂ)
    (F : r.T → Matrix U V ℂ) (G : r.T → Matrix V U ℂ)
    (A : Matrix (U × Fin d) J ℂ)
    (f : r.T → Matrix U J ℂ) : Prop where
  deck_eq (γ : deck r.b) (w) : f (γ.val w) = ρ γ * f w
  meromorphic (c : Tile r.cap.X) {z} (hz : z ∈ c.source) (i j) :
    MeromorphicAt (onTile r c f i j) z
  order (c : Tile r.cap.X) {z} (hz : z ∈ c.source)
      (away : ∀ γ : deck r.b, c z ≠ r.cap.ι (γ.val x))
      (i j) (b : WithTop ℤ)
      (hF : ∀ k, b ≤ meromorphicOrderAt (onTile r c F i k) z) :
    b ≤ meromorphicOrderAt (onTile r c f i j) z
  vanishes :
    Tendsto (fun z : ℂ => (z^d)⁻¹ • (dye d (ink r x s G) z * A))
      (cocompact ℂ) (𝓝 0)
  principal (γ : deck r.b) (i j) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      spool r (γ.val x) s f z i j =
        (z^d)⁻¹ * (ρ γ * hor U d z * A) i j + g z
  identity : ρ 1 = 1
  analytic {y} (hy : slip r x y ≠ 0) (t) :
    AnalyticAt ℂ (spool r y t f) 0
  reads {y} (hy : slip r x y ≠ 0) (t m) :
    peel m (spool r y t f) = tunnel r x s d y t m F G * A

class Penumbra : Prop where
  sectionLaw {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {p : S → Ω} {r : Roof p}
      {U V J : Type} [Fintype U] [DecidableEq U]
      [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
      (cof : (Ω : Set ℂ)ᶜ.Finite)
      {ρ P} {F : r.T → Matrix U V ℂ} {G} (rig : Rig r ρ P F G)
      (x : r.T) {s : ℂ} (hs : s ≠ 0) (d : ℕ)
      (A : Matrix (U × Fin d) J ℂ) :
    Shadow r x s d ρ F G A (fun w => umbra r x s d F G w * A)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
