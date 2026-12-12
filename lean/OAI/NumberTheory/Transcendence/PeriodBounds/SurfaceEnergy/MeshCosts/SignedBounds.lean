module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds

/-!
# Totals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

variable {ι : Type} [Finite ι] {X : Type u} [MetricSpace X] {B : Form X}

lemma mesh_eq (B : Form X) (M : Mesh ι) (g) (f) :
    B.meshJ M g f = MeshGluing.charge g f + signed B M f := by
  let := Fintype.ofFinite ι
  simp [Form.meshJ, MeshGluing.charge, signed, tsum_fintype, Form.faceJ, Mesh.sign, ite_mul, Finset.sum_add_distrib]

omit [Finite ι] in
lemma sign_abs (M : Mesh ι) (i) : |M.sign i| = 1 := by
  unfold Mesh.sign
  split <;> simp

variable [CuspComparison.{u}] [Space X] [CompleteSpace X] [Nonempty X]

lemma signed_bound (h : B.Local) (M : Mesh ι) {f : ι → ℂ → X} {L}
    (hf : FaceLip L f) :
    |signed B M f| ≤ ∑' i, mapArea (f i) patch := by
  let := Fintype.ofFinite ι
  rw [signed, tsum_fintype, tsum_fintype]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, sign_abs, one_mul]
  exact (as_drop h).bound ⟨_,hf i⟩

lemma as_faces (h : B.Local) : Faces B where
  integral hf := (as_drop h).integrable ⟨_,hf⟩
  bound hf := (as_drop h).bound ⟨_,hf⟩
  range {ι} _ M {g f _} hg hf := by
    let := Fintype.ofFinite ι
    have r (i) := (as_drop h).range ⟨_,hf i⟩ (M.neg i) (smooth_iff.mp hg i)
    rw [Form.meshJ, tsum_fintype, tsum_fintype, Finset.mul_sum]
    exact ⟨Finset.sum_nonneg fun i _ => (r i).1, Finset.sum_le_sum fun i _ => (r i).2⟩

variable [WSpace X] [DiskSpace X] [PureSpace X]

omit [CuspComparison.{u}] in
lemma Coin.accept [MeshGluing.Principle.{u}] (h : Coin B)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (hp : M.Realizes g p)
    (F : S → X) {f : ι → ℂ → X} {L}
    (hf : FaceLip L f) (hF : ∀ i, EqOn (F ∘ p i) (f i) patch) :
    ENNReal.ofReal (B.meshJ M g f) = SurfaceEnergy.cost F := by
  rw [mesh_eq,
    show signed B M f = _ from h.closed hp F hf hF,
    add_sub_cancel, ENNReal.ofReal_toReal (MeshGluing.Principle.law hp hp hf hF hF).finite]

omit [CuspComparison.{u}] in
lemma minted [Letters.{u}] [Mint.{u}] (X : Type u) [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] :
    ∃ B : Form X, Coin B := by
  obtain ⟨b,h⟩ := Letters.get X
  obtain ⟨B,h',_⟩ := Mint.make h
  exact ⟨B,h'⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
