module

public import OAI.RepresentationTheory.Langlands.SCusp.Hess.Hessenberg
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.RepresentationTheory.Langlands.SCusp.Hess.Duality
import OAI.RepresentationTheory.Langlands.SCusp.Hess.Localize
import OAI.LieTheory.Langlands.OpenUnits

/-!
# Stationary character on a Hessenberg slice
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Hess

open NumberTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure MGL

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K
variable {L : Type} [AddCommGroup L] [TopologicalSpace L]

/-- The additive chart on a compact open subgroup. -/
public structure Chart (H : Subgroup (MGL n K)) (t : L →ₜ+ Mat) : Prop where
  compact : IsCompact (H : Set (MGL n K))
  op : IsOpen (H : Set (MGL n K))
  inwards (x : L) : ∃ g ∈ H, g.val = 1 + t x
  outwards (g : MGL n K) : g ∈ H → ∃ x, g.val = 1 + t x

variable (W : MGL n K → ℂ)

open Classical in
/-- Extend W composed with inverse by zero onto the space of matrices. -/
public def fromInv (Y : Mat) : ℂ :=
  if h : IsUnit Y then W h.unit⁻¹ else 0

public lemma fromInv_val (y : MGL n K) : fromInv W y.val = W y⁻¹ := by
  rw [fromInv, dite_eq_left y.isUnit, show y.isUnit.unit = y from Units.ext rfl]

public lemma unit_of_fromInv_ne {Y : Mat} (h : fromInv W Y ≠ 0) : IsUnit Y := by
  by_contra hn
  exact h (by rw [fromInv, dite_eq_right hn])

variable {W} [NeZero n] {ψ : AddCharacter K}

private def modulate (ψ : AddCharacter K) (W : MGL n K → ℂ) (B : K → ℂ) (Y : Mat) :=
  fromInv W Y * B (Y 0 0) * ψ (Y.trace - Y 0 0)

private lemma arm_modulate (hw : ψ.IsWhittaker W) (B : K → ℂ)
    (r : Fin n → K) (u : unip n K) :
    modulate ψ W B (arm r * u.val.val) = fromInv W (arm r) * B (r 0) := by
  rw [modulate, trace_arm_mul, arm_corner, add_sub_cancel_left]
  have key (Y : Mat) :
      fromInv W (Y * u.val.val) * ψ.whit u = fromInv W Y := by
    by_cases h : IsUnit Y
    · obtain ⟨y,rfl⟩ := h
      rw [← Units.val_mul, fromInv_val, fromInv_val, mul_inv_rev]
      rw [mul_comm, ← hw, mul_inv_cancel_left]
    · have hu : ¬ IsUnit (Y * u.val.val) := by
        intro hu
        apply h
        simpa [mul_assoc] using hu.mul (u.val⁻¹).isUnit
      rw [fromInv, dite_eq_right hu, zero_mul, fromInv, dite_eq_right h]
  rw [mul_right_comm, ← AddCharacter.whit_apply, key]

private def cell (H : Subgroup (MGL n K)) (y : MGL n K) : Set Mat :=
  {Y | ∃ h ∈ H, (h*y).val = Y}

variable [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure (Fin n → K)) [μ.IsAddHaarMeasure]
  {H : Subgroup (MGL n K)} {t : L →ₜ+ Matrix (Fin n) (Fin n) K}

private def I (F : Mat → ℂ) : ℂ :=
  ∫ u, (∫ r, F (arm r * u.val.val) ∂μ) ∂(unipHaar n (addHaar : Measure K))

omit [NeZero n] in
private lemma local_int (ho : IsOpen (H : Set (MGL n K))) (hc : IsCompact (H : Set (MGL n K)))
    {F : Mat → ℂ} {f : (Fin n → K) → ℂ}
    (he : ∀ r (u : unip n K), F (arm r * u.val.val) = f r)
    (hv : ∀ r, f r ≠ 0 → IsUnit (arm r))
    (hi : Integrable f μ) (hne : ∫ r, f r ∂μ ≠ 0) :
    ∃ r, ∃ (y : MGL n K), f r ≠ 0 ∧ y.val = arm r ∧ I μ ((cell H y).indicator F) ≠ 0 := by
  classical
  have emb : MeasurableEmbedding (fun g : MGL n K => g.val) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  obtain ⟨p,hp,ep⟩ := emb.exists_measurable_extend measurable_id (fun _ => inferInstance)
  let φ r := p (arm r)
  have eg (r) (hr : f r ≠ 0) : (φ r).val = arm r := by
    obtain ⟨g,hg⟩ := hv r hr
    unfold φ
    rw [← hg, show p _ = g from congrFun ep g]
  have : LocallyCompactSpace (unip n K) :=
    (Blocks.ones n).isClosed_unipotent.locallyCompactSpace
  have : SecondCountableTopology (unip n K) :=
    Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
  obtain ⟨r,hfr,h⟩ := localize H (unip n K) ho hc
    (Blocks.ones n).isClosed_unipotent (unipHaar n (addHaar : Measure K))
    (show Measurable φ from hp.comp continuous_arm.measurable) hi hne
  refine ⟨r,φ r,hfr,eg _ hfr,?_⟩
  refine ne_of_eq_of_ne ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun u =>
    integral_congr_ae (Filter.Eventually.of_forall fun s => ?_))
  by_cases hs : f s = 0
  · simp [Set.indicator, he, hs]
  have mem : arm s * u.val.val ∈ cell H (φ r) ↔
      φ s * u.val * (φ r)⁻¹ ∈ H := by
    rw [← eg _ hs, ← Units.val_mul]
    constructor
    · rintro ⟨g,hg,eq⟩
      rw [← Units.ext eq, mul_inv_cancel_right]
      exact hg
    · exact fun h => ⟨_, h, by simp⟩
  simp [Set.indicator, mem, he]

private lemma stationary {F : Mat → ℂ}
    (chart : Chart H t)
    (y : MGL n K) (hne : I μ ((cell H y).indicator F) ≠ 0)
    (x : L) (hΔ : ∀ i j : Fin n, j < i → (t x * y.val) i j = 0)
    {a b : ℂ}
    (hmult : ∀ Y ∈ cell H y, a * F (Y + t x * y.val) = b * F Y) :
    a = b := by
  let C := cell H y
  have add (l : L) : ∀ Y ∈ C, Y + t l * y.val ∈ C := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨z,ez⟩ := chart.outwards g hg
    obtain ⟨h,hh,eh⟩ := chart.inwards (z+l)
    exact ⟨h,hh,by simp [ez, eh, ← add_assoc, add_mul]⟩
  let f := C.indicator F
  have he (Y) : a * f (Y + t x * y.val) = b * f Y := by
    by_cases hY : Y ∈ C
    · simpa only [f, Set.indicator_of_mem hY, Set.indicator_of_mem (add x Y hY)] using hmult Y hY
    · have hn : _ ∉ C := mt (add (-x) (Y + t x * y.val)) (by simpa)
      simp [f, hY, hn]
  apply mul_right_cancel₀ hne
  change a * I μ f = b * I μ f
  unfold I
  nth_rw 1 [← integral_translate μ _ f _ hΔ]
  simp_rw [← integral_const_mul, he]

omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
private lemma cell_character (chart : Chart H t)
    (χ : AddChar L ℂ)
    (hχ : ∀ g x (h : MGL n K), h.val = 1 + t x → W (g * h) = χ x * W g)
    (y : MGL n K) (x : L) :
    ∀ Y ∈ cell H y,
      χ x * fromInv W (Y + t x * y.val) = fromInv W Y := by
  rintro _ ⟨h,hh,rfl⟩
  obtain ⟨z,ez⟩ := chart.outwards h hh
  obtain ⟨h',_,he⟩ := chart.inwards (z+x)
  have eq : (h*y).val + t x * y.val = (h'*y).val := by
    simp [ez, he, add_mul, ← add_assoc]
  rw [eq, fromInv_val, fromInv_val, mul_inv_rev, mul_inv_rev]
  have hh₁ := hχ (y⁻¹ * h⁻¹) z h ez
  have hh₂ := hχ (y⁻¹ * h'⁻¹) (z+x) h' he
  rw [inv_mul_cancel_right] at hh₁ hh₂
  rw [hh₁, χ.map_add_eq_mul, mul_assoc] at hh₂
  exact mul_left_cancel₀ (χ.val_isUnit _).ne_zero hh₂.symm

/-- From a nonzero Hessenberg integral, extract an actual matrix
frequency of the occurring character, with determinant of the
same absolute value as one on the support of the inversion test.

The hypothesis on B will come from B being the Fourier transform
of a function supported close to 1. -/
public theorem extract [CompactSpace L] (chart : Chart H t)
    (hψ : ψ ≠ 1) (hw : ψ.IsWhittaker W)
    (χ : AddChar L ℂ) (hc : IsLocallyConstant χ)
    (hχ : ∀ g x (h : MGL n K), h.val = 1 + t x → W (g * h) = χ x * W g)
    (B : K → ℂ) (hb : ∀ c, (∀ z, ‖z‖ < 1 → ψ (z*c) = 1) →
      ∀ a, B (a+c) = B a * ψ c)
    (hi : Integrable (fun r => fromInv W (arm r) * B (r 0)) μ)
    (hne : (∫ r, fromInv W (arm r) * B (r 0) ∂μ) ≠ 0) :
    ∃ (y : MGL n K) (Z : Mat), W y⁻¹ ≠ 0 ∧ ‖Z.det‖ = ‖y.val.det‖ ∧
      ∀ x, χ x = ψ ((t x * Z).trace) := by
  obtain ⟨r,y,hfr,ey,h⟩ :=
    local_int μ chart.op chart.compact (f := fun r => fromInv W (arm r) * B (r 0))
      (arm_modulate hw B) (fun _ hr => unit_of_fromInv_ne W (left_ne_zero_of_mul hr)) hi hne
  have hy : W y⁻¹ ≠ 0 := by
    rw [← fromInv_val W y, ey]
    exact left_ne_zero_of_mul hfr
  refine ⟨y, ?_⟩
  suffices ∃ Z : Mat, ‖Z.det‖ = ‖y.val.det‖ ∧ ∀ x, χ x = ψ ((t x * Z).trace) from
    ⟨_,hy,this.choose_spec⟩
  apply triangular_duality hψ t χ hc
  intro x hΔ hdiag
  apply stationary μ chart y h x hΔ
  intro Y hY
  have he (a b c d : K) : ψ d * ψ (a+b-(c+d)) = ψ (a-c) * ψ b := by
    rw [← ψ.map_add, ← ψ.map_add, show d+(a+b-(c+d)) = a-c+b by abel]
  unfold modulate
  rw [← mul_assoc, ← mul_assoc, cell_character chart χ hχ y x Y hY, Matrix.add_apply,
    Matrix.trace_add, hb _ (hdiag 0), ← mul_assoc, mul_assoc _ ((ψ _ : Circle) : ℂ),
    ← Circle.coe_mul, he, Circle.coe_mul]
  ring

end OAI.RepresentationTheory.Langlands.SCusp.Hess
