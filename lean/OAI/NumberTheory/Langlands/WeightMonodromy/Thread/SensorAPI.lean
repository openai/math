module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorRaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic

/-!
# Raw panel and sensor API

The main formula here gives squared distance in the seam metric,
via exact energy of joint sensors sharing a fresh alphabet.
See `SensorLaw.metric`.

For comparing sensors with different readings, or products
of sensors, see the general criterion `SensorLaw.convex`.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Filter

variable {K : Type} [Field K] {T : Thermal K}

structure SensorLaw (M : Model T) : Prop where
  /- ## Panels in general -/
  price {A} (x y : Panel T A) (J : ℝ) (i : Index) (w : T.Sample i) :
    T.price x.raw y.raw J i w = (i.s : EReal) * x.net y J i w
  gate {A B} {x : Panel T A} (hx : x.Valid M) (e : A.Gate B) :
    (x.gate e).Valid M ∧
    (x.gate e).pt M = M.sys.act (gate (replica.gate e)) (x.pt M)
  prod {A B} {x : Panel T A} {y : Panel T B} (hx : x.Valid M) (hy : y.Valid M) :
    (x.prod y).Valid M ∧
    (x.prod y).pt M = M.sys.act
      ((joinIso _ _).trans (Thread.gate (replica.mul A B))) (M.sys.mul (x.pt M) (y.pt M))
  /-- Compare three pairs of panels, even on three different labels.

  If the *single-copy* net bill of the first pair
  is bounded by a convex combination of those of the other two pairs,
  so is the squared distance in the LMS.

  We even allow a constant error `D`, which may have either sign. In the raw bill,
  this is scaled by the inverse double gap length. -/
  convex {A B C} {x y : Panel T A} {x₁ y₁ : Panel T B} {x₂ y₂ : Panel T C}
      (hx : x.Valid M) (hy : y.Valid M)
      (hx₁ : x₁.Valid M) (hy₁ : y₁.Valid M)
      (hx₂ : x₂.Valid M) (hy₂ : y₂.Valid M)
      {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, ∀ᶠ i in omega.f, ∀ w,
        x.net y J i w ≤
          (a : EReal) * x₁.net y₁ J i w + (b : EReal) * x₂.net y₂ J i w +
          ↑((D+ε)/(2*i.s*J))) :
    dist (x.pt M) (y.pt M) ^ 2 ≤
      a * dist (x₁.pt M) (y₁.pt M) ^ 2 + b * dist (x₂.pt M) (y₂.pt M) ^ 2 + D

  /- ## Sensors -/
  valid {ι : Type} [Fintype ι] (L : Lab finiteKit) {y : T.Tag → ι → L → K}
      {q} (hy : T.Fresh q y) (B : Body) {f : ι → ℂ → ℝ}
      (hf : ∀ i, ∃ a, Band a (q*a) (f i)) :
    (T.sensor L B f y).Valid M
  metric {ι : Type} [Fintype ι] (L : Lab finiteKit) {y : T.Tag → ι → L → K}
      {q} (hy : T.Fresh q y) (B C : Body) {f g : ι → ℂ → ℝ}
      (h : ∀ i, ∃ a, Band a (q*a) (f i) ∧ Band a (q*a) (g i)) :
    dist ((T.sensor L B f y).pt M) ((T.sensor L C g y).pt M) ^ 2 =
      logCard L * B.energy C + ∑ i, excessEnergy B C (f i) (g i)
  body_zero (L : Lab finiteKit) : (T.body L 0).pt M = 0

class SensorAPI : Prop where
  law : ∀ {K : Type} [Field K] {T : Thermal K} (M : Model T), SensorLaw M

alias Model.sensorLaw := SensorAPI.law

namespace SensorLaw

variable {M : Model T} (h : SensorLaw M)
include h

lemma body_valid (L : Lab finiteKit) (B : Body) : (T.body L B).Valid M := by
  have hy : T.Fresh 2 (fun _ (_ : Empty) (_ : L) => 0) := fun _ _ => .empty
  simpa using h.valid L hy B (f := fun _ => 0) (fun i => i.elim)

lemma body_metric (L : Lab finiteKit) (B C : Body) :
    dist ((T.body L B).pt M) ((T.body L C).pt M) ^ 2 =
      logCard L * B.energy C := by
  have hy : T.Fresh 2 (fun _ (_ : Empty) (_ : L) => 0) := fun _ _ => .empty
  simpa using h.metric L hy B C (f := fun _ => 0) (g := fun _ => 0) (fun i => i.elim)

lemma validOne (L : Lab finiteKit) {y : T.Tag → L → K}
    {q} (hy : T.Slot q y) (B : Body) {f : ℂ → ℝ} {a : ℝ} (hf : Band a (q*a) f) :
    (T.sensorOne L B f y).Valid M :=
  h.valid L hy B (fun _ => ⟨_, hf⟩)

lemma metricOne (L : Lab finiteKit) {y : T.Tag → L → K}
    {q} (hy : T.Slot q y) (B C : Body) {f g : ℂ → ℝ} {a : ℝ}
    (hf : Band a (q*a) f) (hg : Band a (q*a) g) :
    dist ((T.sensorOne L B f y).pt M) ((T.sensorOne L C g y).pt M) ^ 2 =
      logCard L * B.energy C + excessEnergy B C f g := by
  simpa [Thermal.sensorOne] using h.metric L hy B C (f := fun _ => f) (g := fun _ => g)
    (fun _ => ⟨_, hf, hg⟩)

end SensorLaw
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
