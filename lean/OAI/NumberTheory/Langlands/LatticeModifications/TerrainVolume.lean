module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Yield
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-!
# Single-slot volume charts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter
open scoped Topology

namespace ClockData

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)

/-- The single-slot volume profile in a given palette with given colors.

The slot argument is a label. In use one passes width vectors supported in
that slot, and the chart on a larger palette containing them gives the
same value.

Here coordinates are in the *folded* terrain. Thus reference is zero.
-/
def canvas (f : Face) (u : f → c.Color) (_j : ℕ) (x : Col → ℝ) : ℝ :=
  c.nominal 0 u (fun i => x i)

lemma continuous_canvas (f : Face) (j : ℕ) :
    Continuous (fun z : (f → c.Color) × (Col → ℝ) => c.canvas f z.1 j z.2) :=
  c.continuous_nominal continuous_const continuous_fst
    (continuous_pi fun i => (continuous_apply i.val).comp continuous_snd)

lemma canvas_smul (f : Face) (u : f → c.Color) (j : ℕ) (r : ℝ) (x : Col → ℝ) :
    c.canvas f u j (r • x) = r ^ c.totalDim * c.canvas f u j x :=
  c.nominal_smul 0 u r (fun i => x i)

lemma canvas_smaller {f f' : Face} {u : f → c.Color} {u' : f' → c.Color}
    {x : Col → ℝ} (j : ℕ) (hx : f.supports x) (h : f ⊆ f')
    (he : ∀ i, u i = u' ⟨i, h i.property⟩) :
    c.canvas f u j x = c.canvas f' u' j x := by
  unfold canvas nominal
  apply congrArg
  funext k
  change (∑ i : f, x i * c.len (u i) k) = ∑ i : f', x i * c.len (u' i) k
  apply Fintype.sum_of_injective (fun i => ⟨i, h i.property⟩)
  · exact fun _ _ e => Subtype.ext (congrArg (fun i : f' => i.val) e)
  · intro i hi
    rw [hx _ (fun hi' => hi ⟨⟨_, hi'⟩, rfl⟩), zero_mul]
  · intro i
    rw [he]

end ClockData

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Terrain

variable {I : Type} {U : UFrame I} {f : Face} {T : I → Terrain l y} {t : Terrain l y}

def palette (t : Terrain l y) (f : Face) (i : f) : S.clock.Color := t.colors i

def volume (t : Terrain l y) (f : Face) := S.clock.canvas f (t.palette f)

lemma volume_width (t : Terrain l y) {A : Badges} (h : A.face ⊆ f) (j) :
    t.volume f j (fun i => A.width i) = t.sched.yield j A := by
  rw [Schedule.yield_pigment, ← t.sched.paint_width h, Schedule.paint, ClockData.bleed_tint]
  rfl

lemma volume_smaller {f' : Face} (t : Terrain l y) (j) {x} (hx : f.supports x)
    (h : f ⊆ f') :
    t.volume f j x = t.volume f' j x :=
  S.clock.canvas_smaller j hx h (fun _ => rfl)

lemma Climate.palette (c : Climate U f T t) :
    Tendsto (fun i => (T i).palette f) U.f (𝓝 (t.palette f)) :=
  tendsto_pi_nhds.mpr fun i => c.colors _ i.property

lemma Legal.volume_pos (h : Legal f t) (j) {x : Col → ℝ}
    (hx : 0 < (fun i : f => x i)) :
    0 < t.volume f j x :=
  S.clock.nominal_pos 0 (fun i => (h.chamber _ i.property).1.basic) hx

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
