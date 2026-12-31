module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Stage
import OAI.NumberTheory.Langlands.MGL.SimpleBin
import OAI.NumberTheory.Langlands.MGL.LastRowTop
import OAI.NumberTheory.Langlands.MatrixGroupScale
import OAI.NumberTheory.Langlands.LocalScale

/-!
# Row volume and geometric inputs
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n m a b c : ℕ} {ψ : AddCharacter K}

open _root_.MeasureTheory

variable [LocalFld K] [IsUltrametricDist K]

omit [LocalFld K] [IsUltrametricDist K] in
public theorem simpleRad : SimpleRad K where
  simple := by
    rintro (_|a) b _ h ha hb X
    · omega
    simpa [eLast_succ] using simpleSum_rad₂ h X (Fin.last a) ⟨0,hb⟩ rfl rfl

public theorem geometry : Nonempty (Geometry K) := by
  constructor
  borelize K
  let μ (m) : Measure (Row m K) := Measure.addHaar
  have hi {m} (Φ : tests m K) : Integrable Φ.val (μ m) :=
    (tests_lc Φ).continuous.integrable_of_hasCompactSupport Φ.property.2
  let vol {m} : Distn m K := {
    toFun := fun Φ => ∫ x, Φ.val x ∂μ m
    map_add' := fun Φ Ψ => integral_add (hi Φ) (hi Ψ)
    map_smul' := fun c Φ => integral_smul c Φ.val }
  refine ⟨isOpenMap_lastRow, fun _ => exists_lastRow, vol, ?_, ?_⟩
  · intro m s hc ho ne
    change ∫ x, s.indicator (fun _ => (1:ℂ)) x ∂μ m ≠ 0
    rw [integral_indicator_const _ ho.measurableSet]
    exact smul_ne_zero (ENNReal.toReal_pos (ho.measure_pos _ ne).ne' hc.measure_lt_top.ne).ne' one_ne_zero
  · intro m g Φ
    have h : nu 1 g = (detNorm g : ℂ) := by
      rw [nu, LocalChar.coe_normPow, one_mul, ← Complex.ofReal_exp,
        Real.exp_log (LocalChar.modulus_pos ..)]
      rfl
    rw [nu_neg, h, ← Complex.ofReal_inv, ← Complex.real_smul]
    exact (jacobian_vecMul (μ m) g).integral Φ.val

end OAI.RepresentationTheory.Langlands.Mirabolic
