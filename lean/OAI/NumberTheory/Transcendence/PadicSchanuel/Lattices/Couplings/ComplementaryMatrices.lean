module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Teleportation
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm

/-!
# Tensor bounds for complementary outputs

The output matrix is integral for the nonarchimedean norm. The tensor bound
uses a rescaling at a single site.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.Cross

open ThermalPrice Tensor
open scoped Classical
variable {X A : Type}

/-- Two modes: transmit to the hub or prepare a tensor. -/
def shuttleₚ (M : Matrix X A ℂ) (v : A) : Matrix (X × A) (Bool × A) ℂ :=
  Matrix.of fun x b =>
    if b.1 then (if b.2 = v then M x.1 x.2 else 0)
    else if x.2 = v then M x.1 b.2 else 0

lemma shuttle_opₚ [UltrametricAbsoluteValue ℂ] {M : Matrix X A ℂ} (h : EntrywiseNormBound M 1) (v : A) :
    EntrywiseNormBound (shuttleₚ M v) 1 := by
  refine ⟨zero_le_one, fun i j => ?_⟩
  rw [shuttleₚ, Matrix.of_apply]
  split_ifs <;> simp [h.2]

lemma shuttle_tpₚ [Fintype X] [Nonempty X] (m : PortLayout) (p : Plane)
    {M : Matrix X m.port ℂ} {a : ℝ} (h : TP (m.scene p X) (vec M) a) (v : m.port) :
    TP ((m.scene p X).prod (control m)) (vec (shuttleₚ M v)) (a + 2 * m.rad) := by
  let f (b : Bool) : ℂ := if b then (atten X : ℂ)⁻¹ else 1
  have loc : ((m.scene p X).prod (control m)).At (wall 0) (fun i => f i.2.1) :=
    fun _ _ r => congrArg f (r.2.1 rfl)
  have t := loc.tp.mul (shuttle_tp m p h v)
  rw [zero_add] at t
  refine t.congr ?_
  rintro ⟨i, b, j⟩
  cases b
  · simp [vec, shuttle, shuttleₚ, f]
  · have he : (atten X : ℂ) ≠ 0 := by exact_mod_cast (atten_pos X).ne'
    by_cases e : j = v <;> simp [vec, shuttle, shuttleₚ, f, e, he]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.Cross
