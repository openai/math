module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer.Screen.Monday
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tally

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Using continuous weights on finite price measurements

Completion interpretation: payment at all finite stages modulo the
asymptotic uniform error measured with the given price caps.
-/
open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
namespace Wall

variable {D : Setting R}


lemma Canvas.extend_steps (C : Canvas D) (f : D.plaques.simple →L[ℂ] ℂ) :
    ∃ g : C.space →L[ℂ] ℂ, ∀ x, g (C.embark x) = f x := by
  let k : D.plaques.simple →L[ℂ] C.space := C.embark.mkContinuous 1 (fun _ => by rw [one_mul]; rfl)
  have i : Isometry k := Isometry.of_dist_eq (fun _ _ => rfl)
  exact ⟨f.extend k, fun _ => f.extend_eq (show DenseRange k from C.embark_dense) i.isUniformInducing _⟩

namespace Ordnance.ChartBook
variable {u : Ultrafilter b.Spot}

/-- Tends along u for any price representative. -/
def Now (u : Ultrafilter b.Spot) (x : b.Prices) (c : ℂ) :=
  ∀ f : b.Spot → ℂ, (f : b.Prices) = x → Tendsto f u (𝓝 c)

lemma Now.unique {x c d} (h : Now u x c) (k : Now u x d) : c = d := by
  induction x using Germ.inductionOn
  exact tendsto_nhds_unique (h _ rfl) (k _ rfl)

variable (high : (u : Filter b.Spot) ≤ b.season)
include high

lemma now_of {f : b.Spot → ℂ} {c} (h : Tendsto f u (𝓝 c)) :
    Now u f c := fun _ e => h.congr' ((Germ.coe_eq.mp e.symm).filter_mono high)

lemma Now.add {x y c d} (h : Now u x c) (k : Now u y d) :
    Now u (x + y) (c + d) := by
  induction x using Germ.inductionOn
  induction y using Germ.inductionOn
  exact now_of high ((h _ rfl).add (k _ rfl))

lemma Now.smul {x c} (h : Now u x c) (a : ℂ) : Now u (a • x) (a • c) := by
  induction x using Germ.inductionOn
  exact now_of high (tendsto_const_nhds.smul (h _ rfl))

lemma now_bounded {f : b.Spot → ℂ} {K}
    (h : ∀ᶠ s in (u : Filter b.Spot), ‖f s‖ ≤ K) :
    ∃ c, Now u f c ∧ ‖c‖ ≤ K := by
  obtain ⟨c,hc,t⟩ := (isCompact_closedBall (0:ℂ) K).ultrafilter_le_nhds
    (f := u.map f) (by
      apply le_principal_iff.mpr
      exact h.mono fun x hx => (show f x ∈ Metric.closedBall (0:ℂ) K by simpa))
  exact ⟨_,now_of high t, by simpa using hc⟩


omit high

/-- Asymptotic evaluator for order j: bounded caps (separately at
each aperture), on sufficiently high rigs. -/
structure Closing (j : ℕ) (u : Ultrafilter b.Spot) : Prop where
  high : (u : Filter b.Spot) ≤ b.season
  /-- Need caps at every sufficiently small aperture needed by the recipe. -/
  bounded (t : RateTag) (ht : t.j = j) (r : ℝ) (hr : 0 < r) :
    ∃ M, ∀ᶠ s in (u : Filter b.Spot), s.meter.Cap t r M

/-- Rate estimate for evaluating uniform limits against asymptotic
meters. Explicit quantification of the cap. -/
def FitsEnd (u : Ultrafilter b.Spot) {C : Canvas D}
    (f : C.space → ℂ) (t : RateTag) (r K : ℝ) :=
  ∀ M, (∀ᶠ s in (u : Filter b.Spot), s.meter.Cap t r M) →
    ∀ z, ‖f z‖ ≤ K * M * ‖z‖

include high
lemma finale {t : RateTag} {r K : ℝ} {M}
    (hu : ∀ᶠ s in (u : Filter b.Spot), s.meter.Cap t r M)
    (C : Canvas D) (p : D.plaques.simple →ₗ[ℂ] b.Prices)
    (bound : ∀ z (f : b.Spot → ℂ), p z = f →
      ∀ᶠ s in b.season, ∀ B, s.meter.Cap t r B → ‖f s‖ ≤ K * B * ‖z‖) :
    ∃ f : C.space →L[ℂ] ℂ, (∀ z, Now u (p z) (f (C.embark z))) ∧ FitsEnd (C:=C) u f t r K := by
  have k B (h : ∀ᶠ s in (u : Filter b.Spot), s.meter.Cap t r B) z :
      ∃ c, Now u (p z) c ∧ ‖c‖ ≤ K*B*‖z‖ := by
    generalize e : p z = v
    induction v using Germ.inductionOn with
    | _ f =>
      refine now_bounded high ?_
      filter_upwards [h,(bound z f e).filter_mono high] with s g j using j B g
  choose f now bd using k M hu
  let l : D.plaques.simple →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun x y => (now _).unique (by rw [map_add]; exact (now x).add high (now y))
      map_smul' := fun a x => (now _).unique (by rw [map_smul]; exact (now x).smul high a) }
  obtain ⟨z,hz⟩ := C.extend_steps (l.mkContinuous _ bd)
  refine ⟨z, fun x => by rw [hz]; exact now x, ?_⟩
  intro B h y
  refine C.embark_dense.induction_on y
      (isClosed_le z.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro x
  obtain ⟨_,hx,bx⟩ := k B h x
  rw [hz]
  rw [hx.unique (now x)] at bx
  exact bx

end Ordnance.ChartBook
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
