module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.IsometricTargets

/-!
# Mixing finite families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u
variable {X : Type u} {G : Type*} {B : G → Form X}

def mingle (B : G → Form X) : Form X :=
  ⟨fun f z => (∑' i, (B i).beta f z) / Nat.card G⟩

variable [MetricSpace X]

/-- Direct precomposition. -/
def before (C : Form X) (a : X → X) : Form X := ⟨fun f => C.beta (a ∘ f)⟩

omit [MetricSpace X] in
lemma before_eq (C : Form X) (a : X → X) :
    before C a = drawn C a 1 := by simp [before,drawn]

variable [Finite G] [Nonempty G]

lemma mingle_local (h : ∀ i, (B i).Local) : (mingle B).Local := by
  let := Fintype.ofFinite G
  have hc : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  constructor
  · intro _ _ hs hf
    simp only [mingle, tsum_fintype]
    exact (Finset.aemeasurable_fun_sum _ fun i _ => (h i).aemeasurable hs hf).div_const _
  · intro _ _ hs hf
    filter_upwards [ae_all_iff.mpr fun i => (h i).le hs hf] with z hz
    simp only [mingle, tsum_fintype, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    refine (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum fun i _ => hz i).trans ?_)
    simp [Nat.card_eq_fintype_card, mul_comm]
  · intro _ _ _ _ _ hs ht m he hd hf eq
    filter_upwards [ae_all_iff.mpr fun i => (h i).natural hs ht m he hd hf eq] with z hz
    simp only [mingle, tsum_fintype, hz, ← Finset.sum_mul]
    ring

variable [Space X] [CompleteSpace X] [Nonempty X] [CuspComparison.{u}]

omit [Nonempty G] in
lemma signed_mingle (h : ∀ i, (B i).Local)
    {ι : Type} [Finite ι] (M : Mesh ι) {f : ι → ℂ → X} {L}
    (hf : FaceLip L f) :
    signed (mingle B) M f = (∑' i, signed (B i) M f) / Nat.card G := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite ι
  simp only [signed, Form.total, mingle, tsum_fintype, integral_div]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => (as_faces (h i)).integral (hf j)),
    ← Finset.mul_sum, mul_div_assoc]

variable [WSpace X]

lemma Coin.mingle (h : ∀ i, Coin (B i)) : Coin (mingle B) := by
  have l := fun i => (h i).toLocal
  refine ⟨mingle_local l, ⟨(as_faces (mingle_local l)).bound, ?_⟩⟩
  intro _ _ _ _ _ _ M _ _ hp F f _ hf hF
  let := Fintype.ofFinite G
  have eq (i) : signed (B i) M f = _ := (h i).closed hp F hf hF
  change signed _ M f = _
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [signed_mingle l M hf]
  simp [tsum_fintype, eq, Nat.card_eq_fintype_card]
  apply (div_eq_iff hc).mpr
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
