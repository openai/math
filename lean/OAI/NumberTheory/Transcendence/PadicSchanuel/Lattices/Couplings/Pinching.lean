module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.DualFrames
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.TensorNormBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.ComplementaryMatrices
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Polydisc
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Pinching

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# Norm and cost bounds at complementary outputs

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Pinching`.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Classical

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

/-- The old `remote` writes the conjugate resource to its output;
here we want to write any given resource. -/
abbrev remoteₚ (g : Gen (X ⊕ Y)) (z : ℂ) : Dst g := remote g.shadow z

variable [HasFullValueGroup] {m : PortLayout} {a : ℝ} [Fintype X] [Fintype Y]
variable (x : ValuedDualFrame m (X ⊕ Y) a) (v : m.port)

local notation "g" => x.gen
local notation "g'" => x.flip.gen
local notation "mask" =>
  (@id (ℂ → Matrix (X ⊕ Y) x.gen.portLayout.port ℂ) (bar x.flip.gen.shadow))
local notation "transported" => (@id (ℂ → Dst x.gen) (remoteₚ x.flip.gen))

lemma route_rawₚ (z : ℂ) :
    raw g * (shuttleₚ (mask z) v)ᵀ = z • signal g v := by
  have h' (i j) :
      ∑ k, (g).mat i k * conj ((g').shadow.mat j k) = if j = i then 1 else 0 := by
    simp only [Gen.shadow, Matrix.map_apply, starRingEnd_self_apply]
    simpa [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ i] using!
      congr_fun (congr_fun x.eq i) j
  ext ⟨i, t⟩ ⟨j, w⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases i with
  | none => simp [raw, signal]
  | some i =>
    by_cases ht : t = fun _ => false
    swap
    · simp [raw, signal, ht]
    by_cases hw : w = v
    swap
    · simp [raw, shuttleₚ, signal, ht, hw]
    simp [raw, shuttleₚ, signal, ht, hw, bar]
    simp_rw [mul_left_comm _ (phase _ _), ← Finset.mul_sum, h']
    split
    · subst j; simp [phase]
    · simp

lemma route_vacₚ (z : ℂ) :
    vac g v * (shuttleₚ (mask z) v)ᵀ = transported z := by
  change vac x.flip.gen.shadow v * (shuttleₚ (bar x.flip.gen.shadow z) v)ᵀ =
    remote x.flip.gen.shadow z
  ext u w
  by_cases hu : u = (none, fun _ => true) <;>
    simp [vac, hu, Matrix.mul_apply, remote]
  simp [shuttleₚ]

variable [Nonempty (X ⊕ Y)]

lemma bar_okₚ {k : ℝ} {z : ℂ} (hz : ν z = 1)
    (s : Side) (hk : 0 < k) :
    TP ((m.scene (s.hub k) (X ⊕ Y)).prod (control m))
      (vec (shuttleₚ (mask z) v)) (price g a k) ∧
    EntrywiseNormBound (shuttleₚ (mask z) v) 1 := by
  let D : Matrix (X ⊕ Y) (X ⊕ Y) ℂ := diagonal (phase z)
  have d : EntrywiseNormBound D 1 :=
    .diagonal _ zero_le_one (by rintro (i | i) <;> simp [phase, hz])
  have eq : mask z = D * (g').mat := by
    ext; simp [D, bar, Gen.shadow]
  rw [eq]
  let r := x.weft.turn D d
  exact ⟨shuttle_tpₚ _ _ (r.tp s hk) v, shuttle_opₚ r.op v⟩

variable (b : ValuedVolumeData)

/-- Choose amplitudes so the input price ≤ 1 uniformly under relative phase.
Then after transmission and deletion of the overlapping sector,
the output costs only the kernel price with no additional cost. -/
lemma exchangeₚ {k : ℝ} (p : Plane) (hk : 0 < k) (c d : ℂ)
    (low : ∀ u : ℂ, ν u = ν c →
      b.price.ρ (input g p) (u • vec (raw g) + d • vec (vac g v)) ≤ 1) :
    b.price.ρ (output g p (b.flip.hub k))
      (c • vec (signal g v) + d • vec (transported 0)) ≤
      2 ^ price g a k := by
  let f z := c • vec (signal g v) + d • vec (transported z)
  refine b.price.disk _ (f := f) ?_ ?_
  · intro i
    refine ⟨f 0 i, f 1 i - f 0 i, fun z => ?_⟩
    obtain ⟨u, i, w⟩ := i
    cases i <;> simp [f, vec, remoteₚ, remote, bar, phase, mul_left_comm]
  · intro z hz
    let M := (c/z) • raw g + d • vac g v
    have eq : f z = vec (M * (shuttleₚ (mask z) v)ᵀ) := by
      unfold M
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, route_rawₚ,
        route_vacₚ, smul_smul, div_mul_cancel₀ _ (by intro h; simp [h] at hz)]
      rfl
    obtain ⟨tp, op⟩ := bar_okₚ x v hz b.side.flip hk
    rw [eq]
    refine (b.price.kernel_right (tp_transpose tp) op.transpose _ M).trans ?_
    rw [Real.one_rpow, mul_one]
    exact (mul_le_of_le_one_right (by positivity) (low (c/z) (by simp [hz])))

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
