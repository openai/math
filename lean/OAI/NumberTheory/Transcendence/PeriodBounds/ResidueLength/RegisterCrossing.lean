module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric

/-!
# Crossing of two registers — paths

For *Arithmetic estimates* F4. Geodesic condition expressed relationally so
that it implies also consistency at the joint.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Crossing

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-- Squared speed `q`. -/
def Stroke {X : Type*} [MetricSpace X] (p : ℝ → X → Prop) (q : ℝ) : Prop :=
  ∀ ⦃h h' : ℝ⦄ ⦃x y : X⦄, p h x → p h' y → dist x y ^ 2 = (h - h') ^ 2 * q

variable {R : Type*} [GateSystem R] {W : R → Type*} [Wires W] {X Y : R}

/-- Path one, in register order `X,Y`. Gate `f` expresses
the change from `X,P` to `X,Y`. -/
def high (tile : ℝ → ℝ → W X) (f : X ◇ X ⇝ X ◇ X)
    (a b c h : ℝ) (x : W (X ◇ X)) : Prop :=
  (a ≤ h ∧ h ≤ c ∧ x = tile a h ⊠ tile b c) ∨
    (c ≤ h ∧ x = run f (tile a c ⊠ tile b h))

/-- Path two. Here we list registers in order `Y,X`;
gate `f` changes from `Y,P` to `Y,X`. -/
def low (tile : ℝ → ℝ → W X) (f : X ◇ X ⇝ X ◇ X)
    (a c d h : ℝ) (x : W (X ◇ X)) : Prop :=
  (a ≤ h ∧ h ≤ d ∧ x = tile h d ⊠ tile a c) ∨
    (h ≤ a ∧ x = run f (tile a d ⊠ tile h c))

/-- Product of paths. -/
def duet (p : ℝ → W X → Prop) (r : ℝ → W Y → Prop)
    (h : ℝ) (z : W (X ◇ Y)) : Prop :=
  ∃ x y, p h x ∧ r h y ∧ z = x ⊠ y

theorem Stroke.duet
    [∀ A, MetricSpace (W A)] [IsometricGates W] [Nice W]
    {p : ℝ → W X → Prop} {r : ℝ → W Y → Prop} {s t : ℝ}
    (hp : Stroke p s) (hr : Stroke r t) :
    Stroke (duet p r) (s + t) := by
  rintro h h' _ _ ⟨x,y,hx,hy,rfl⟩ ⟨x',y',hx',hy',rfl⟩
  rw [sq_pack, hp hx hx', hr hy hy', mul_add]

end OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
