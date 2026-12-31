module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chime

/-! Preliminary kernels. Low interface. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT
variable [Serre.Available.{0}]

namespace Chest

variable {I : Type} {B : Machine I} {p : Lamps B} {U : UFrame I}
    {d : WheelDial U p} {A : Type} {a : Batch B.N} (x : Chest A d a)

/-- Preliminary piece kernel. -/
def K0 (j : ℚ) (m : A) : Sb x.cash :=
  Classical.epsilon fun S => ∀ g : (x.vault.ports a).Good U,
    (lamp U p).sub S =
      g.sq.push (x.cabin.icon.push (d.get (x.prism.film.ker j d.W m)))

lemma K0_image (g : (x.vault.ports a).Good U) (j : ℚ) (m : A) :
    (lamp U p).sub (x.K0 j m) =
      g.sq.push (x.cabin.icon.push (d.get (x.prism.film.ker j d.W m))) := by
  have h : ∃ S : Sb x.cash, ∀ w : (x.vault.ports a).Good U,
      (lamp U p).sub S =
        w.sq.push (x.cabin.icon.push (d.get (x.prism.film.ker j d.W m))) := by
    obtain ⟨S,e⟩ := (light_sat U (bulbs p)).sub_surj x.cash
      (g.sq.push (x.cabin.icon.push (d.get (x.prism.film.ker j d.W m))))
    exact ⟨S, fun _ => e⟩
  exact Classical.epsilon_spec h g

end Chest

class Strike : Prop where
  assembly
    {I : Type} {B : Machine I} {p : Lamps B} {U : UFrame I} (ci : U.CI)
    {d : WheelDial U p}
    {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {b : Pane.Law}
    {j : ℚ} (ok : b.ok j) {a : Batch B.N} {x : Chest A d a}
    (live : x.Live) (view : x.prism.film.View μ b) (Ω : A) :
    Assembly Ω (x.K0 j) (fun m => μ m * d.W * b.B j) (x.beta Ω j)

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
