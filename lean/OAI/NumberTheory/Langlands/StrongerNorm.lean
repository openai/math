module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Spaces for lower semicontinuous stronger norms

Given a possibly infinite norm on a normed space, dominating the ordinary
norm, we make the space of elements on which the stronger norm is finite.
When the original space is complete and the stronger norm lower
semicontinuous, the new space is complete.

Used to build spaces of Schatten operators.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A lower semicontinuous, stronger, extended norm. -/
structure StrongerNorm where
  gauge : E → ℝ≥0∞
  enorm_le (x : E) : ‖x‖ₑ ≤ gauge x
  add_le (x y : E) : gauge (x + y) ≤ gauge x + gauge y
  smul (a : 𝕜) (x : E) : gauge (a • x) = ‖a‖ₑ * gauge x
  lsc : LowerSemicontinuous gauge

namespace StrongerNorm

variable {𝕜 E} (p : StrongerNorm 𝕜 E)

@[simp] theorem zero : p.gauge 0 = 0 := by simpa using p.smul (0 : 𝕜) 0

@[simp] theorem neg (x : E) : p.gauge (-x) = p.gauge x := by
  simpa using p.smul (-1 : 𝕜) x

variable {x y : E}

theorem add_finite (hx : p.gauge x < ⊤) (hy : p.gauge y < ⊤) :
    p.gauge (x + y) < ⊤ :=
  (p.add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)

theorem neg_finite (hx : p.gauge x < ⊤) : p.gauge (-x) < ⊤ := by rwa [neg]

theorem sub_finite (hx : p.gauge x < ⊤) (hy : p.gauge y < ⊤) :
    p.gauge (x - y) < ⊤ := by
  rw [sub_eq_add_neg]
  exact p.add_finite hx (p.neg_finite hy)

theorem smul_finite (a : 𝕜) (hx : p.gauge x < ⊤) : p.gauge (a • x) < ⊤ := by
  rw [p.smul]
  exact ENNReal.mul_lt_top enorm_lt_top hx

theorem norm_le (hx : p.gauge x < ⊤) : ‖x‖ ≤ (p.gauge x).toReal := by
  simpa using ENNReal.toReal_mono hx.ne (p.enorm_le x)

/-- The space of elements with finite gauge, normed by the gauge. -/
@[ext]
structure Space where
  val : E
  finite : p.gauge val < ⊤

namespace Space

variable {p}

theorem val_injective : Function.Injective (val : p.Space → E) := fun _ _ h => Space.ext h

instance : Zero p.Space := ⟨⟨0, by simp⟩⟩
instance : Add p.Space := ⟨fun x y => ⟨_, p.add_finite x.finite y.finite⟩⟩
instance : Neg p.Space := ⟨fun x => ⟨_, p.neg_finite x.finite⟩⟩
instance : Sub p.Space := ⟨fun x y => ⟨_, p.sub_finite x.finite y.finite⟩⟩
instance : SMul 𝕜 p.Space := ⟨fun a x => ⟨_, p.smul_finite a x.finite⟩⟩
instance : SMul ℕ p.Space :=
  ⟨fun n x => ⟨n • x.val, by simpa only [Nat.cast_smul_eq_nsmul] using p.smul_finite n x.finite⟩⟩
instance : SMul ℤ p.Space :=
  ⟨fun n x => ⟨n • x.val, by simpa only [Int.cast_smul_eq_zsmul] using p.smul_finite n x.finite⟩⟩

@[simp] theorem val_zero : (0 : p.Space).val = 0 := rfl
@[simp] theorem val_add (x y : p.Space) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : p.Space) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : p.Space) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_smul (a : 𝕜) (x : p.Space) : (a • x).val = a • x.val := rfl
@[simp] theorem val_nsmul (n : ℕ) (x : p.Space) : (n • x).val = n • x.val := rfl
@[simp] theorem val_zsmul (n : ℤ) (x : p.Space) : (n • x).val = n • x.val := rfl

instance : AddCommGroup p.Space :=
  val_injective.addCommGroup val val_zero val_add val_neg val_sub (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module 𝕜 p.Space :=
  Function.Injective.module 𝕜 ⟨⟨val, val_zero⟩, val_add⟩ val_injective val_smul

/-- The gauge as an additive group norm. -/
def groupNorm (p : StrongerNorm 𝕜 E) : AddGroupNorm p.Space where
  toFun x := (p.gauge x.val).toReal
  map_zero' := by simp
  neg' x := by simp
  add_le' x y := by
    rw [← ENNReal.toReal_add x.finite.ne y.finite.ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨x.finite, y.finite⟩).ne (p.add_le _ _)
  eq_zero_of_map_eq_zero' x h := by
    exact Space.ext (norm_le_zero_iff.mp ((p.norm_le x.finite).trans_eq h))

instance : NormedAddCommGroup p.Space := (groupNorm p).toNormedAddCommGroup

theorem norm_eq (x : p.Space) : ‖x‖ = (p.gauge x.val).toReal := rfl

theorem enorm_eq (x : p.Space) : ‖x‖ₑ = p.gauge x.val := by
  rw [← ofReal_norm, norm_eq, ENNReal.ofReal_toReal x.finite.ne]

theorem norm_val_le (x : p.Space) : ‖x.val‖ ≤ ‖x‖ := p.norm_le x.finite

instance : NormedSpace 𝕜 p.Space where
  norm_smul_le a x := by simp [norm_eq, p.smul, ENNReal.toReal_mul]

end Space

/-- The inclusion into the ambient space. -/
def valL : p.Space →L[𝕜] E :=
  LinearMap.mkContinuous ⟨⟨_, Space.val_add⟩, Space.val_smul⟩ 1 (by
    intro x; rw [one_mul]; exact x.norm_val_le)

@[simp] theorem valL_apply (x : p.Space) : p.valL x = x.val := rfl

@[simp] theorem Space.val_sum {p : StrongerNorm 𝕜 E} {ι : Type*} (s : Finset ι) (f : ι → p.Space) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum p.valL f s

instance [CompleteSpace E] : CompleteSpace p.Space := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (p.valL.uniformContinuous.comp_cauchySeq hu)
  have key (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, p.gauge ((u n).val - x) ≤ ENNReal.ofReal ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn =>
      (p.lsc.isClosed_preimage _).mem_of_tendsto (tendsto_const_nhds.sub hx) ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    change p.gauge (u n - u m).val ≤ _
    rw [← Space.enorm_eq, ← ofReal_norm, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hN n hn m hm).le
  have hfin : p.gauge x < ⊤ := by
    obtain ⟨N, hN⟩ := key 1 one_pos
    have := p.sub_finite (u N).finite ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top)
    simpa using this
  refine ⟨⟨x, hfin⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := key _ (half_pos hε)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le, dist_eq_norm, ofReal_norm, Space.enorm_eq]
  exact hN n hn

end StrongerNorm
end OAI.NumberTheory.Langlands
