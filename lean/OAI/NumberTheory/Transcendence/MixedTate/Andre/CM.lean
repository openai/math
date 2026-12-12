module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Tensor
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI
public import OAI.NumberTheory.Transcendence.Exponential.CM.Transport
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Matrix MatrixApprox NumberField Exponential Siegel

/-- A single natural operation on homology, indexed by period matrices. -/
structure SiegelAction where
  χ : ℂˣ
  M {g : ℕ} (τ : Mat g) : Matrix (Idx g) (Idx g) ℂ
  unit {g} {τ : Mat g} : IsSiegel τ → IsArithmetic τ → IsUnit (M τ)
  compatible {g g'} {τ : Mat g} {τ' : Mat g'} :
    IsSiegel τ → IsArithmetic τ → IsSiegel τ' → IsArithmetic τ' →
    CMType.Compatible (C τ) (C τ') (M τ) (M τ')
  polarization {g} {τ : Mat g} :
    IsSiegel τ → IsArithmetic τ →
    (M τ)ᵀ * J (Fin g) ℂ * M τ = (χ : ℂ) • J (Fin g) ℂ

namespace SiegelAction

structure Transfer (f : SiegelAction) : Prop where
  transfer {E : Type} [Field E] [NumberField E] {g d : ℕ} (D : Loc g)
    (x : (Fin d → Idx g) → E) (σ : E →+* ℂ) (a : ℂ)
    (pure : ∀ φ : E →+* ℂ, ∃ w : ℂ, ∀ τ ∈ loc D,
      dtp d (cx (C τ)) *ᵥ (φ ∘ x) = w • (φ ∘ x))
    (dense : loc D ⊆ closure {τ ∈ loc D | IsArithmetic τ ∧
      tp d (f.M τ) *ᵥ (σ ∘ x) = a • (σ ∘ x)}) :
    ∀ τ ∈ loc D, IsArithmetic τ →
      tp d (f.M τ) *ᵥ (σ ∘ x) = a • (σ ∘ x)

variable {g d : ℕ} {τ : Mat g}

lemma rat_J {K : Type*} [Field K] [CharZero K] :
    (J (Fin g) ℚ).map Rat.cast = J (Fin g) K :=
  map_J _ (Rat.castHom K)

lemma polarizes_J (h : IsSiegel τ) : CMType.Polarizes (C τ) (J (Fin g) ℚ) := by
  rw [CMType.polarizes_iff_real, rat_J]
  exact ⟨J_transpose .., h.valid.2⟩

/-! ## Pure eigenvectors -/

variable {f : SiegelAction}
variable {E : Type} [Field E]

structure Eigen (f : SiegelAction) (σ : E →+* ℂ) (ν : CMType E → ℂˣ) : Prop where
  eigen {g : ℕ} {τ : Mat g} {p : CMType E} {v : Idx g → E} :
    IsSiegel τ → IsArithmetic τ → p.Pure (C τ) v →
    f.M τ *ᵥ (σ ∘ v) = (ν p : ℂ) • (σ ∘ v)

variable {σ : E →+* ℂ} {ν : CMType E → ℂˣ}

section Weights
variable [NumberField E] [IsCMField E] [CMArithmetic] [RealizeType]

lemma pure_exists (p : CMType E) :
    ∃ (g : ℕ) (τ : Mat g) (v : Idx g → E),
      IsSiegel τ ∧ IsArithmetic τ ∧ v ≠ 0 ∧ p.Pure (C τ) v := by
  obtain ⟨g, τ, v, h, ne, pure, -, cm⟩ := RealizeType.realize p
  exact ⟨_, τ, v, h, CMArithmetic.arithmetic _ h cm, ne, pure⟩

lemma exists_eigen (f : SiegelAction) (σ : E →+* ℂ) : ∃ ν, Eigen f σ ν := by
  choose g τ v h ha ne pure using fun p : CMType E => pure_exists p
  choose ν e using fun p =>
    (f.compatible (h p) (ha p) (h p) (ha p)).exists_eigen (pure p) (polarizes_J (h p)) σ
  have ne' (p) : ν p ≠ 0 := by
    intro hz
    apply CMType.comp_ne_zero σ (ne p)
    apply mulVec_injective_of_isUnit (f.unit (h p) (ha p))
    rw [e, hz, zero_smul, mulVec_zero]
  refine ⟨fun p => Units.mk0 _ (ne' p), ⟨?_⟩⟩
  intro g' τ' p v' h' ha' pure'
  exact (f.compatible (h p) (ha p) h' ha').transfer_eigen
    (pure p) (ne p) (polarizes_J (h p)) pure' (e p)

lemma Eigen.pol (e : Eigen f σ ν) (p : CMType E) : ν p * ν pᶜ = f.χ := by
  obtain ⟨g, τ, v, h, ha, ne, pure⟩ := pure_exists p
  have nz := pure.pairing_ne ne (polarizes_J h) σ
  rw [rat_J] at nz
  have ec := e.eigen h ha pure.conj
  rw [show σ ∘ (IsCMField.complexConj E ∘ v) = star (σ ∘ v) from
    funext fun i => IsCMField.complexEmbedding_complexConj E σ (v i)] at ec
  have rel := congrArg (star (σ ∘ v) ⬝ᵥ · *ᵥ (σ ∘ v)) (f.polarization h ha)
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ec, e.eigen h ha pure, mulVec_smul, smul_mulVec, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at rel
  exact Units.ext (mul_right_cancel₀ nz rel)

end Weights

/-! ## Rectangle law -/

private lemma map_bivector (σ : E →+* ℂ) (v w : Idx g → E) :
    (bivector v w).map σ = bivector (σ ∘ v) (σ ∘ w) := by
  ext
  simp [bivector, vecMulVec]

variable [NumberField E] [IsCMField E]

lemma Eigen.rectPoint [CMArithmetic] (e : Eigen f σ ν)
    {x : Matrix (Idx g) (Idx g) E} {p q : CMType E}
    (h : IsSiegel τ) (hr : RectPoint x p q τ) :
    IsArithmetic τ ∧ tp 2 (f.M τ) *ᵥ (σ ∘ vec2 x) =
      ((ν p : ℂ) * (ν q : ℂ)) • (σ ∘ vec2 x) := by
  have ha := CMArithmetic.arithmetic E h hr.1
  refine ⟨ha, ?_⟩
  rw [show σ ∘ vec2 x = vec2 (x.map σ) from rfl, tp_vec2, ← map_smul]
  congr 1
  obtain ⟨v, w, hv, hw, rfl⟩ := hr.2
  rw [map_bivector]
  simp only [bivector, mul_sub, sub_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  simp only [e.eigen h ha hv, e.eigen h ha hw, smul_vecMulVec, vecMulVec_smul, smul_smul, smul_sub,
    mul_comm (ν q : ℂ) (ν p : ℂ)]

lemma Eigen.rect [CMArithmetic] [RectFamily] (e : Eigen f σ ν) (t : Transfer f)
    (p q r s : CMType E) (h : p.delta + q.delta = r.delta + s.delta) :
    ν p * ν q = ν r * ν s := by
  obtain ⟨g, D, x, ne, neD, h₁, h₂, hp⟩ := RectFamily.rectangle p q r s h
  obtain ⟨τ, hτ, hr⟩ := (neD.mono h₂).of_closure
  obtain ⟨ha, h₃⟩ := e.rectPoint hτ.1 hr
  have nx : σ ∘ vec2 x ≠ 0 :=
    CMType.comp_ne_zero σ ((map_ne_zero_iff vec2 vec2_injective).mpr ne)
  apply Units.ext
  apply smul_left_injective ℂ nx
  simp only [Units.val_mul]
  rw [← h₃]
  symm
  apply t.transfer D (vec2 x) σ _ _ _ τ hτ ha
  · intro φ
    refine ⟨p.weight φ + q.weight φ, fun τ' hτ' => ?_⟩
    rw [show φ ∘ vec2 x = vec2 (x.map φ) from rfl, dtp_vec2, ← map_smul]
    exact congrArg vec2 (hp τ' hτ' φ)
  · refine h₁.trans (closure_mono ?_)
    rintro z ⟨hz, hzr⟩
    exact ⟨hz, e.rectPoint hz.1 hzr⟩

section Balance
variable [CMArithmetic] [RectFamily] [RealizeType]

lemma Eigen.balanced (e : Eigen f σ ν) (t : Transfer f) (p : Fin d → CMType E)
    (h : ∀ φ, ∑ i, (p i).weight φ = 0) :
    d / 2 + d / 2 = d ∧ ∏ i, (ν (p i) : ℂ) = (f.χ : ℂ) ^ (d / 2) := by
  have hz (φ) : 2 * (∑ i, (p i).delta φ) = d := by
    specialize h φ
    simp only [CMType.weight_eq, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at h
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right Complex.I_ne_zero)
  have hs : ∑ i, (p i).delta = (d / 2) • (1 : (E →+* ℂ) → ℤ) := by
    ext φ
    rw [Finset.sum_apply, Pi.smul_apply, Pi.one_apply, nsmul_one]
    specialize hz φ
    omega
  obtain ⟨L, hl, hl1⟩ := CMType.linearize σ (fun p => Additive.ofMul (ν p))
    (Additive.ofMul f.χ) (fun p => congrArg Additive.ofMul (e.pol p)) <|
    fun _ _ _ _ _ _ _ _ h' => congrArg Additive.ofMul (e.rect t _ _ _ _ h')
  have eq := congrArg L hs
  rw [map_sum, map_nsmul, hl1] at eq
  simp only [hl] at eq
  refine ⟨by specialize hz σ; omega, ?_⟩
  simpa using congrArg (fun x => (x.toMul : ℂ)) eq

end Balance

/-! ## CM point -/

omit [IsCMField E] in
private lemma map_pair (σ : E →+* ℂ) (x : (Fin d → Idx g) → ℚ)
    (v : Fin d → Idx g → E) :
    σ ((Rat.cast ∘ x) ⬝ᵥ tp d (J (Fin g) E) *ᵥ piKVec v) =
      (Rat.cast ∘ x) ⬝ᵥ tp d (J (Fin g) ℂ) *ᵥ piKVec (fun i => σ ∘ v i) := by
  rw [σ.map_dotProduct, show σ ∘ Rat.cast ∘ x = Rat.cast ∘ x by ext; simp]
  congr 1
  funext i
  rw [Function.comp_apply, σ.map_mulVec, ← tp_map, map_J, piKVec_map]

omit [IsCMField E] in
lemma pure_span [IsGalois ℚ E] (cm : IsCM τ E) (σ : E →+* ℂ) :
    Submodule.span ℂ
      {v | ∃ p : CMType E, ∃ u, p.Pure (C τ) u ∧ v = σ ∘ u} = ⊤ := by
  apply top_unique
  rw [← cm]
  apply Submodule.span_mono
  rintro _ ⟨p, u, φ, pure, rfl⟩
  let := σ.toAlgebra
  let l := (φ.toRatAlgHom.restrictNormal E).toRingHom
  exact ⟨_, _, pure.pull l, funext fun i =>
    (φ.toRatAlgHom.restrictNormal_commutes E (u i)).symm⟩

variable [CMArithmetic] [RectFamily] [RealizeType]

private lemma atCM [IsGalois ℚ E] (t : Transfer f) (cm : IsCM τ E) (σ : E →+* ℂ)
    (h : IsSiegel τ) (x : (Fin d → Idx g) → ℚ)
    (hx : dtp d (cx (C τ)) *ᵥ (Rat.cast ∘ x) = 0) :
    tp d (f.M τ) *ᵥ (Rat.cast ∘ x) = (f.χ : ℂ) ^ (d / 2) • (Rat.cast ∘ x) := by
  have ha := CMArithmetic.arithmetic E h cm
  obtain ⟨ν, e⟩ := exists_eigen f σ
  have hJ : IsUnit (J (Fin g) ℂ) := (isUnit_iff_isUnit_det _).mpr (isUnit_det_J ..)
  apply tp_pair_ext hJ (pure_span cm σ)
  intro u hu
  choose p v hp hv using hu
  rw [funext hv, smul_dotProduct, smul_eq_mul]
  have he := tp_eigen d (fun i => e.eigen h ha (hp i))
  apply mul_left_cancel₀ (show (∏ i, (ν (p i) : ℂ)) ≠ 0 from
    Finset.prod_ne_zero_iff.mpr fun i _ => Units.ne_zero _)
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← he, tp_pair (f.polarization h ha),
    ← map_pair]
  by_cases hz : (Rat.cast ∘ x) ⬝ᵥ tp d (J (Fin g) E) *ᵥ piKVec v = 0
  · rw [hz, map_zero, mul_zero, mul_zero, mul_zero]
  have skew := (polarizes_J h).skew
  rw [rat_J] at skew
  obtain ⟨hd, hν⟩ := e.balanced t p fun φ => by
    rw [← neg_zero]
    exact dtp_opposite skew (hx.trans (zero_smul ..).symm)
      (dtp_eigen d (fun i => hp i φ))
      (by rw [← map_pair]; exact (map_ne_zero φ).mpr hz)
  rw [hν, ← mul_assoc, ← pow_add, hd]

end SiegelAction

/-! ## Rational tensor stabilizer -/

variable {d : ℕ}

section
variable {n R S : Type*} [DecidableEq n] [CommSemiring R]

lemma slot_apply_of_eq (i : Fin d) (A : Matrix n n R)
    {x y : Fin d → n} (h : ∀ j, j ≠ i → x j = y j) :
    slot i A x y = A (x i) (y i) := by
  rw [slot_apply, piKronecker_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ ne; simp [ne, h j ne]
  · simp

lemma slot_apply_of_ne (i : Fin d) (A : Matrix n n R)
    {x y : Fin d → n} (h : ¬∀ j, j ≠ i → x j = y j) :
    slot i A x y = 0 := by
  push Not at h
  obtain ⟨j, hj, ne⟩ := h
  rw [slot_apply, piKronecker_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, one_apply, ne])

lemma dtp_map_additive [CommSemiring S] {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S]
    (d : ℕ) (A : Matrix n n R) (φ : F) : dtp d (A.map φ) = (dtp d A).map φ := by
  ext x y
  simp only [dtp_apply, Matrix.sum_apply, Matrix.map_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [slot_apply_of_eq i _ h, slot_apply_of_eq i _ h]; rfl
  · rw [slot_apply_of_ne i _ h, slot_apply_of_ne i _ h, map_zero]

end

variable {g : ℕ}

private lemma coeff_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (x : n → ℚ) (φ : Module.Dual ℚ ℝ) (i : m) :
    (coeffMat φ A *ᵥ (Rat.cast ∘ x)) i = φ ((A *ᵥ (Rat.cast ∘ x)) i) := by
  simp only [mulVec, dotProduct, Function.comp_apply, map_sum, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, mul_comm (A i j), ← Rat.smul_def (x j) (A i j), map_smul, smul_eq_mul, Rat.cast_mul]
  rfl

/-- The slice preserving a rational tensor. -/
private def stabilizer (x : (Fin d → Idx g) → ℚ) : Loc g where
  L := {
    carrier := {A | InfSp A ∧ dtp d A *ᵥ (Rat.cast ∘ x) = 0}
    zero_mem' := ⟨.zero, by rw [map_zero, zero_mulVec]⟩
    add_mem' ha hb := ⟨ha.1.add hb.1, by rw [map_add, add_mulVec, ha.2, hb.2, add_zero]⟩
    smul_mem' c _ ha := ⟨ha.1.smul c, by rw [map_smul, smul_mulVec, ha.2, smul_zero]⟩
  }
  bracket_closed _ _ ha hb := ⟨ha.1.bracket hb.1, by
    rw [dtp_bracket, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha.2, hb.2,
      mulVec_zero, mulVec_zero, sub_zero]⟩
  infSp _ ha := ha.1
  rational := definedOver (K := ℚ) fun A ha φ =>
    ⟨ha.1.coeffMat φ, by
      rw [show dtp d (coeffMat φ A) = coeffMat φ (dtp d A) by
        rw [coeffMat, dtp_map, dtp_map_additive]
        rfl]
      funext i
      rw [coeff_mulVec, ha.2, Pi.zero_apply, map_zero, Rat.cast_zero]⟩

private lemma mem_stabilizer {τ : Mat g} (h : IsSiegel τ) (x : (Fin d → Idx g) → ℚ) :
    τ ∈ loc (stabilizer x) ↔
      dtp d (cx (C τ)) *ᵥ (Rat.cast ∘ x) = 0 := by
  change IsSiegel τ ∧ InfSp (C τ) ∧ dtp d (C τ) *ᵥ (Rat.cast ∘ x) = 0 ↔ _
  rw [and_iff_right h, and_iff_right h.infSp]
  rw [show dtp d (cx (C τ)) = cx (dtp d (C τ)) from dtp_map d _ Complex.ofRealHom,
    show Rat.cast ∘ x = Complex.ofReal ∘ Rat.cast ∘ x by ext; simp,
    ← cx_mulVec]
  simp [funext_iff]

namespace SiegelAction

variable [CMDensity] [CMArithmetic] [RectFamily] [RealizeType]

/-- On rational tensors annihilated by infinitesimal rotations, the
action is dictated by degree and similitude factor. -/
theorem Transfer.hodge {f : SiegelAction} (t : Transfer f) {τ : Mat g}
    (h : IsSiegel τ) (ha : IsArithmetic τ)
    (x : (Fin d → Idx g) → ℚ)
    (hx : dtp d (cx (C τ)) *ᵥ (Rat.cast ∘ x) = 0) :
    tp d (f.M τ) *ᵥ (Rat.cast ∘ x) = (f.χ : ℂ) ^ (d / 2) • (Rat.cast ∘ x) := by
  apply t.transfer (stabilizer x) x (Rat.castHom ℂ) _ _ _ τ ((mem_stabilizer h x).mpr hx) ha
  · intro φ
    obtain rfl : φ = Rat.castHom ℂ := Subsingleton.elim ..
    refine ⟨0, fun τ' h' => ?_⟩
    rw [zero_smul]
    exact (mem_stabilizer h'.1 x).mp h'
  · refine (CMDensity.density _).trans (closure_mono ?_)
    rintro τ' ⟨h', E, hn, hcm, hgal, cm⟩
    exact ⟨h', CMArithmetic.arithmetic E h'.1 cm,
      atCM t cm (algebraMap E ℂ) h'.1 x ((mem_stabilizer h'.1 x).mp h')⟩

end SiegelAction
end OAI.NumberTheory.Transcendence.MixedTate.Andre
