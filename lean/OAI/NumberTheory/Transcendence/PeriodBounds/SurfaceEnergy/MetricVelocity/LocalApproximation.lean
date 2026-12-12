module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.LowerLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Dissections

/-!
# Strong approximation: subpieces

Backing for *Arithmetic estimates* §C.9. Energy identities and strong approximation on
subpieces taken after re-triangulation or cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open SurfaceMetric MetricMesh Triangulation OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Set
open scoped NNReal Topology

/-- Map `k` on one plot, map `f` on another. Near any meeting point
the maps agree up to isometry. -/
def Links {S : Type} {X : Type*} [MetricSpace X] (q p : ℂ → S) (k f : ℂ → X) : Prop :=
  let A := {u : ℂ × ℂ | u ∈ patch ×ˢ patch ∧ q u.1 = p u.2}
  ∀ u ∈ A, ∃ a : X ≃ᵢ X, ∀ᶠ v in 𝓝[A] u, k v.1 = a (f v.2)

structure Transfer.{u,v,w} : Prop where
  links_plain {S : Type} {X : Type v} [MetricSpace X]
      (q p : ℂ → S) (f : S → X) :
    Links q p (f ∘ q) (f ∘ p)
  links_deck {S B T : Type} [TopologicalSpace B] [TopologicalSpace T]
      {r : T → B} (hr : Reg r)
      {X : Type v} [MetricSpace X] {f : T → X}
      {ρ : deck r →* (X ≃ᵢ X)} (hf : Equivariant ρ f)
      (a : S → B) {q p : ℂ → S} {m l : ℂ → T}
      (hm : ContinuousOn m patch) (hl : ContinuousOn l patch)
      (hem : EqOn (r ∘ m) (a ∘ q) patch) (hel : EqOn (r ∘ l) (a ∘ p) patch) :
    Links q p (f ∘ m) (f ∘ l)
  lift {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
      {r : T → B} (hr : Reg r)
      {p : ℂ → B} (hp : ContinuousOn p patch) :
    ∃ l, ContinuousOn l patch ∧ EqOn (r ∘ l) p patch
  lip
      {S ι : Type} [TopologicalSpace S] [T2Space S] [Finite ι]
      {c : S → S → ℂ} {p n} (hp : Dissection c (n : ι → Bool) p)
      {q b} (hq : Plot c b q)
      {J : Type u} (Y : J → Type w) [∀ j, MetricSpace (Y j)] :
    ∃ C : ℝ≥0, ∀ (j : J) (f : ι → ℂ → Y j) (k : ℂ → Y j) (L : ℝ≥0),
      FaceLip L f → (∀ i, Links q (p i) k (f i)) →
      LipschitzOnWith (L * C) k patch
  -- Additivity, or re-triangulation
  cut
      {S ι κ : Type} [Finite ι] [Finite κ]
      {X : Type v} [MetricSpace X] [Space X]
      {D : Diff ι κ} {p : ι → ℂ → S} {q : κ → ℂ → S} (h : D.Matches p q)
      {f : ι → ℂ → X} {k : κ → ℂ → X}
      {L R : ℝ≥0} (hf : FaceLip L f) (hk : FaceLip R k)
      (he : ∀ i j, Links (q j) (p i) (k j) (f i)) :
    (∑' i, mapArea (f i) patch) = (∑' j, mapArea (k j) patch) ∧
      ∀ (g : Cloth ι) (g' : Cloth κ), g.Smooth → g'.Smooth →
        (∀ i j, ∀ z ∈ (D.e i j).source, ∀ v : ℂ, ‖g i z v‖ ^ 2 =
          ‖g' j (D.e i j z) (fderiv ℝ (D.e i j) z v)‖ ^ 2) →
        total patch g f = total patch g' k
  strong
      {S ι : Type} [TopologicalSpace S] [T2Space S] [Finite ι]
      {c : S → S → ℂ} {p n} (hp : Dissection c (n : ι → Bool) p)
      {q b} (hq : Plot c b q)
      {X : Type v} [MetricSpace X] [Space X]
      {J : Type u} {l : Filter J} [l.NeBot]
      {Y : J → Type w} [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)]
      {f : ι → ℂ → X} {u : ∀ j, ι → ℂ → Y j} {L}
      (h : Approach l L patch u f)
      {g : Cloth ι} (hg : g.Smooth)
      (he : ∀ i, Tendsto (fun j => energy (g i) (u j i) patch)
        l (𝓝 (energy (g i) (f i) patch)))
      {k : ℂ → X} {v : ∀ j, ℂ → Y j}
      (hk : ∀ i, Links q (p i) k (f i))
      (hv : ∀ᶠ j in l, ∀ i, Links q (p i) (v j) (u j i))
      {b' : ℂ → Op} (hb : Test b' patch) :
    Tendsto (fun j => energy b' (v j) patch) l (𝓝 (energy b' k patch))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
