module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.LocalTest
public import OAI.NumberTheory.Langlands.AutCore

/-!
# Spectral decomposition against unitary central character

To project a prescribed family to a cusp representation, pass to the centered
quotient and back. This allows working with a single discrete decomposition (the
centered one).

For pu:globalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open Analysis.Langlands Langlands

open _root_.MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

variable (F n) in
/-- Consequences needed of cuspidal discrete decomposition. -/
structure Frame where
  I : Type
  π : I → UCusp F n
  centered i : (π i).Centered
  proj i : (G → ℂ) → (π i).rep
  add i {φ ψ} (hφ : MGL.IsAutoL2 φ) (hψ : MGL.IsAutoL2 ψ) :
    proj i (φ + ψ) = proj i φ + proj i ψ
  smul i {φ} (hφ : MGL.IsAutoL2 φ) (c : ℂ) : proj i (c • φ) = c • proj i φ
  right i {φ} (hφ : MGL.IsAutoL2 φ) (c : ℂ) g :
    proj i (fun x ↦ c * φ (x*g)) = c • (π i).rep.ρ g (proj i φ)
  corr {φ} (hφ : MGL.IsAutoL2 φ) (hc : MGL.IsCuspidal φ) g :
    HasSum (fun i ↦ ⟪proj i φ, (π i).rep.ρ g (proj i φ)⟫_ℂ) (MGL.l2Corr φ g)

lemma Frame.exists_proj_ne_zero [(MGL.autoMeasure n F).IsOpenPosMeasure]
    (D : Frame F n) {φ} (hφ : MGL.IsAutoL2 φ) (hc : MGL.IsCuspidal φ)
    (hne : φ 1 ≠ 0) : ∃ i, D.proj i φ ≠ 0 := by
  by_contra! h
  have E := D.corr hφ hc 1
  simp only [h, inner_zero_left] at E
  have e := E.unique hasSum_zero
  simp only [MGL.l2Corr, mul_one, Complex.conj_mul', ← Complex.ofReal_pow,
    integral_complex_ofReal, Complex.ofReal_eq_zero] at e
  have hi : Integrable (fun x ↦ ‖φ x‖ ^ 2) (MGL.autoMeasure n F) := by
    simpa using hφ.memLp.integrable_norm_rpow (by simp) (by simp)
  exact (integral_pos_of_integrable_nonneg_nonzero (hφ.continuous.norm.pow 2) hi
    (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).ne' e

variable {T : Finset (FinPlace F)} {χ : HeckeChar F}

variable (T χ) in
structure Projection (φ : G → ℂ) where
  π : UCusp F n
  proj : (G → ℂ) → π.rep
  add {f g} (hf : Form T χ f) (hg : Form T χ g) : proj (f + g) = proj f + proj g
  smul {f} (hf : Form T χ f) (c : ℂ) : proj (c • f) = c • proj f
  right {f} (hf : Form T χ f) g : proj (fun x ↦ f (x*g)) = π.rep.ρ g (proj f)
  ne_zero : proj φ ≠ 0

variable (hm : ∀ x, IdeleClass.modulus F (IdeleClass.mk F x) = Idele.modulus F x)

include hm in
lemma exists_shift (hχ : χ.IsUnitary) [NeZero n] :
    ∃ η : HeckeChar F, η.IsUnitary ∧ ∀ t,
      η (MGL.classDet n F (MGL.split n F t)) = χ.onIdele (MGL.splitUnit n F t) := by
  let v := χ.onIdele.comp (MGL.splitUnit n F)
  refine ⟨(v.comp logEquiv).comp (IdeleClass.modulus F), fun _ ↦ hχ _, fun t ↦ ?_⟩
  change v (logEquiv (IdeleClass.modulus F (MGL.classDet n F (MGL.split n F t)))) = v t
  rw [MGL.classDet_apply, hm]
  change v (MGL.logDet (MGL.split n F t)) = v t
  rw [MGL.logDet_split]

/-- Negative twist to pass to the centered quotient. -/
def center (η : HeckeChar F) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f x := (η (MGL.classDet n F x) : ℂ)⁻¹ * f x
  map_add' _ _ := funext fun _ ↦ mul_add ..
  map_smul' _ _ := funext fun _ ↦ mul_left_comm ..

lemma center_right (η : HeckeChar F) (f : G → ℂ) (g : G) :
    center η (fun x ↦ f (x*g)) =
      fun x ↦ (η (MGL.classDet n F g) : ℂ) * center η f (x*g) := by
  funext x
  simp only [center, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Units.val_mul]
  rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ (η _).ne_zero]

lemma cuspidal_center (η : HeckeChar F) {f : G → ℂ} (hc : MGL.IsCuspidal f) :
    MGL.IsCuspidal (center η f) := by
  have e : center η f = fun g ↦ (η⁻¹ (MGL.classDet n F g) : ℂ) * f g :=
    funext fun g ↦ by rw [ContinuousMonoidHom.inv_apply, Units.val_inv_eq_inv_val]; rfl
  rw [e]
  exact hc.twist η⁻¹

variable [IsFiniteMeasure (MGL.autoMeasure n F)]

lemma auto_center (η : HeckeChar F) (hu : η.IsUnitary)
    (h : ∀ t, η (MGL.classDet n F (MGL.split n F t)) = χ.onIdele (MGL.splitUnit n F t))
    {f : G → ℂ} (hf : Form T χ f) : MGL.IsAutoL2 (center η f) := by
  let D := MGL.classDet n F
  have hc : Continuous (center η f) :=
    ((Units.continuous_val.comp (η.continuous.comp D.continuous)).inv₀
      (fun x ↦ (η (D x)).ne_zero)).mul hf.cont
  refine ⟨hc, fun a g ↦ ?_, fun t g ↦ ?_, ?_⟩
  · simp only [center, LinearMap.coe_mk, AddHom.coe_mk, hf.rat,
      map_mul, MGL.classDet_rat, one_mul]
  · have e : f (MGL.split n F t * g) = (χ.onIdele (MGL.splitUnit n F t) : ℂ) * f g := by
      rw [MGL.split_commute]
      exact hf.center (MGL.splitUnit n F t) g
    simp only [center, LinearMap.coe_mk, AddHom.coe_mk, e, map_mul, h, Units.val_mul]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (χ.onIdele _).ne_zero]
  · obtain ⟨C, hC⟩ := hf.bdd
    refine MemLp.of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun g ↦ ?_)
    change ‖(η (D g) : ℂ)⁻¹ * f g‖ ≤ _
    rw [norm_mul, norm_inv, hu, inv_one, one_mul]
    exact hC g

variable [(MGL.autoMeasure n F).IsOpenPosMeasure] [NeZero n]

include hm in
lemma exists_projection
    (htwist : ∀ (π : UCusp F n) (η : HeckeChar F) (hu : η.IsUnitary),
      (π.rep.twist (η.comp (MGL.classDet n F))).IsIso (π.twist η hu).rep)
    (D : Frame F n) (hχ : χ.IsUnitary)
    {φ : G → ℂ} (hf : Form T χ φ) (hc : MGL.IsCuspidal φ) (hne : φ 1 ≠ 0) :
    Nonempty (Projection T χ φ) := by
  obtain ⟨η, hu, hη⟩ := exists_shift (n := n) hm hχ
  obtain ⟨i, hi⟩ := D.exists_proj_ne_zero (auto_center η hu hη hf) (cuspidal_center η hc)
    (mul_ne_zero (inv_ne_zero (η _).ne_zero) hne)
  obtain ⟨e, he⟩ := htwist (D.π i) η hu
  refine ⟨{
    π := (D.π i).twist η hu
    proj f := e (D.proj i (center η f))
    add := ?_
    smul := ?_
    right := ?_
    ne_zero := (map_ne_zero_iff e e.injective).mpr hi
  }⟩
  · intro f g hf hg
    rw [map_add, D.add i (auto_center η hu hη hf) (auto_center η hu hη hg)]
    exact map_add e _ _
  · intro f hf c
    rw [map_smul, D.smul i (auto_center η hu hη hf)]
    exact map_smul e _ _
  · intro f hf g
    rw [center_right, D.right i (auto_center η hu hη hf)]
    exact he g _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
