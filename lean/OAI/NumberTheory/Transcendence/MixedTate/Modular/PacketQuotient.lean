module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Calibration
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-!
# Abstract quotient construction

Given holomorphic and antiholomorphic tests on a system satisfying
some compatibility constraints, and rational vectors realizing the
period lattice, construct the quotient with witness of the period-lattice
description. Keep track of spanning by the selected rational vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Matrix Groups CongruenceSubgroup
open Function (Surjective Injective)
open scoped MatrixGroups

variable {O : Orbit} {m : ℕ} {I : Type} [Fintype I]

/-- Matrix with rows subject to coefficient-wise descent up to
projective factor: it becomes rational after left multiplication
by the inverse of some square submatrix. -/
private lemma descend (R : Matrix O I ℂ)
    (hs : Surjective R.mulVec)
    (hg : ∀ (σ : Gal(ℂ/ℚ)) (f : O),
      ∃ a : ℂ, twist σ.toRingEquiv (R f) = a • R (O.gal σ f)) :
    ∃ (A : GL O ℂ) (p : Matrix O I ℂ), IsRationalPoint ℚ p ∧
      DetectsEmbeddings O A.val ∧ A.val * p = R := by
  obtain ⟨e,he⟩ := minj_exists_rows_unit (minj_transpose.mpr hs)
  have hA : IsUnit (R.submatrix id e) := by
    rw [isUnit_iff_isUnit_det, ← det_transpose]
    exact (isUnit_iff_isUnit_det _).mp he
  let A : GL O ℂ := hA.unit
  let p := (A⁻¹).val * R
  have hp : A.val * p = R := gl_mul_inv_cancel_left ..
  refine ⟨A,p,?_,⟨((isUnit_iff_isUnit_det _).mp hA).ne_zero, ?_⟩,hp⟩
  · intro σ _
    let s : Gal(ℂ/ℚ) := { σ with commutes' := Fixes.rat σ }
    apply mat_cancel_left (minj_gl (twist σ A))
    change twist σ A.val * _ = twist σ A.val * _
    rw [← twist_matrix_mul, hp]
    ext f i
    obtain ⟨a,ha⟩ := hg s f
    have e' : twist σ (A.val f) = a • A.val (O.gal s f) :=
      funext fun j => congrFun ha (e j)
    change twist s.toRingEquiv (R f) i = (twist σ (A.val f) ᵥ* p) i
    rw [ha,e',smul_vecMul, ← hp]
    rfl
  · intro σ f
    obtain ⟨a,ha⟩ := hg σ f
    refine ⟨a,?_,fun i => congrFun ha (e i)⟩
    rintro rfl
    rw [zero_smul, ← twist_zero σ.toRingEquiv] at ha
    obtain ⟨x,hx⟩ := hs 1
    have : R f ⬝ᵥ x = 1 := congrFun hx f
    rw [twist_injective _ ha, zero_dotProduct] at this
    exact zero_ne_one this

variable [DecidableEq I]

/-- Raw tests on an ambient archimedean system. -/
structure QuotientInput (O : Orbit) (m : ℕ) (U : RSys ⊥ HT I)
    (Γ : Subgroup SL(2,ℤ)) where
  t : Matrix O I ℂ
  d : Matrix O I ℂ
  rational : IsRationalPoint ℚ (U.jump conjGal)
  flip : t * (U.jump conjGal).val = d
  unflip : d * (U.jump conjGal).val = t
  real (f : O) : twist conjGal (t f) = ((-1 : ℂ) ^ (m+1)) • d (O.bar f)
  hol (x) : t * (U.T x).val = hodgeChar (holType m) x • t
  anti (x) : d * (U.T x).val = hodgeChar (holType m).swap x • d
  jump (σ : GalC) (f : O) (x) : (t *ᵥ x) f = 0 → (d *ᵥ x) f = 0 →
    (t *ᵥ ((U.jump σ).val *ᵥ x)) f = 0 ∧ (d *ᵥ ((U.jump σ).val *ᵥ x)) f = 0
  gal (σ : Gal(ℂ/ℚ)) (f : O) :
    ∃ a b : ℂ, twist σ.toRingEquiv (t f) = a • t (O.gal σ f) + b • d (O.gal σ f)
  mu (σ : Gal(ℂ/ℚ)) (f : O) :
    let r := tau^(m+1) • (t * (U.P⁻¹).val)
    twist σ.toRingEquiv (r f) = r (O.gal σ f)
  subgroup : Γ ≤ Gamma1 O.level
  cycles : SL(2,ℤ) → I → ℂ
  rat (γ) : IsRationalPoint ℚ (cycles γ)
  periods (γ) : t *ᵥ cycles γ = O.vector γ
  span (u v : O → ℂ) : ∃ x ∈ Submodule.span ℂ (cycles '' Γ), t *ᵥ x = u ∧ d *ᵥ x = v

omit [DecidableEq I] in
private theorem twistRow {J K : Type} (σ : GalC) (A : Matrix J I ℂ) (B : Matrix I K ℂ) (i : J) :
    twist σ ((A * B) i) = twist σ (A i) ᵥ* twist σ B :=
  congrArg (fun m => m i) (twist_matrix_mul σ A B)

omit [DecidableEq I] in
private theorem rowCancel {J : Type} [Fintype J] {A : Matrix I J ℂ}
    (h : Surjective A.mulVec) : Injective (fun v => v ᵥ* A) :=
  fun _ _ e => minj_transpose.mpr h (by simpa [mulVec_transpose] using e)

namespace QuotientInput
variable {U : RSys ⊥ HT I} {Γ : Subgroup SL(2,ℤ)} (B : QuotientInput O m U Γ)

private theorem gal' (σ : Gal(ℂ/ℚ)) (f : O) :
    ∃ a b : ℂ, twist σ.toRingEquiv (B.t f) = a • B.t (O.gal σ f) + b • B.d (O.gal σ f) ∧
      twist σ.toRingEquiv (B.d f) = a • B.d (O.gal σ f) + b • B.t (O.gal σ f) := by
  obtain ⟨a,b,h⟩ := B.gal σ f
  refine ⟨a,b,h,?_⟩
  conv_lhs => rw [← B.flip, twistRow, B.rational.gl_val _ (.rat _), h, add_vecMul,
    smul_vecMul, smul_vecMul]
  rw [show B.t _ ᵥ* _ = _ from congrArg (fun m => m (O.gal σ f)) B.flip,
      show B.d _ ᵥ* _ = _ from congrArg (fun m => m (O.gal σ f)) B.unflip]

private def plus : Matrix O I ℂ := (2⁻¹ : ℂ) • (B.t + B.d)
private def minus : Matrix O I ℂ := (2⁻¹ : ℂ) • (B.t - B.d)

private theorem span_sign (u v : O → ℂ) :
    ∃ x ∈ Submodule.span ℂ (B.cycles '' Γ), B.plus *ᵥ x = u ∧ B.minus *ᵥ x = v := by
  obtain ⟨x,hx,hu,hv⟩ := B.span (u+v) (u-v)
  refine ⟨x,hx,?_,?_⟩
  · rw [plus,smul_mulVec,add_mulVec,hu,hv]; module
  · rw [minus,smul_mulVec,sub_mulVec,hu,hv]; module

structure Split where
  p : Matrix O.Ax I ℂ
  rat : IsRationalPoint ℚ p
  T : Matrix O O.Ax ℂ
  t : T * p = B.t
  d : (T * O.c.val) * p = B.d
  left : DetectsEmbeddings O (T.submatrix id Sum.inl)
  right : DetectsEmbeddings O (T.submatrix id Sum.inr)

private theorem split : Nonempty (Split B) := by
  have hp : Surjective B.plus.mulVec :=
    fun x => by obtain ⟨y,-,h,-⟩ := B.span_sign x x; exact ⟨y,h⟩
  have hm : Surjective B.minus.mulVec :=
    fun x => by obtain ⟨y,-,-,h⟩ := B.span_sign x x; exact ⟨y,h⟩
  have half (σ : GalC) : twist σ (2⁻¹ : ℂ) = 2⁻¹ :=
    show σ _ = _ from by rw [map_inv₀,map_ofNat]
  obtain ⟨P,p,rp,dp,ep⟩ := descend _ hp (fun σ f => by
    obtain ⟨a,b,e,e'⟩ := B.gal' σ f
    refine ⟨a+b,?_⟩
    have eplus (f) : B.plus f = (2⁻¹ : ℂ) • (B.t f + B.d f) := rfl
    rw [eplus,eplus,twist_smul,half,twist_add,e,e']; module)
  obtain ⟨Q,q,rq,dq,eq⟩ := descend _ hm (fun σ f => by
    obtain ⟨a,b,e,e'⟩ := B.gal' σ f
    refine ⟨a-b,?_⟩
    have eminus (f) : B.minus f = (2⁻¹ : ℂ) • (B.t f - B.d f) := rfl
    rw [eminus,eminus,twist_smul,half,twist_sub,e,e']; module)
  refine ⟨⟨fromRows p q,rp.fromRows rq,fromCols P.val Q.val,?_,?_,dp,dq⟩⟩
  · rw [fromCols_mul_fromRows,ep,eq,plus,minus]; module
  · rw [Orbit.c, glSum_val, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp [ep,eq,plus,minus]; module

namespace Split
variable {B} (s : Split B)

private theorem detect {x y} (ht : s.T *ᵥ x = s.T *ᵥ y)
    (hd : (s.T * O.c.val) *ᵥ x = (s.T * O.c.val) *ᵥ y) : x = y := by
  refine (LinearMap.injective_iff_surjective
    (f := (fromRows s.T (s.T * O.c.val)).mulVecLin)).mpr ?_ ?_
  · intro a
    obtain ⟨z,-,hu,hv⟩ := B.span (a ∘ Sum.inl) (a ∘ Sum.inr)
    refine ⟨s.p *ᵥ z, ?_⟩
    rw [mulVecLin_apply, fromRows_mulVec, mulVec_mulVec, mulVec_mulVec, s.t,s.d,hu,hv]
    funext i; cases i <;> rfl
  · rw [mulVecLin_apply, mulVecLin_apply, fromRows_mulVec, fromRows_mulVec,ht,hd]

private theorem lift (x) : ∃ y ∈ Submodule.span ℂ (B.cycles '' Γ), s.p *ᵥ y = x := by
  obtain ⟨y,hy,hu,hv⟩ := B.span (s.T *ᵥ x) ((s.T * O.c.val) *ᵥ x)
  exact ⟨y,hy,s.detect (by rw [mulVec_mulVec,s.t,hu]) (by rw [mulVec_mulVec,s.d,hv])⟩

private theorem surj : Surjective s.p.mulVec :=
  fun x => by obtain ⟨y,-,e⟩ := s.lift x; exact ⟨y,e⟩

private theorem ker (x) :
    x ∈ s.p.mulVecLin.ker ↔ B.t *ᵥ x = 0 ∧ B.d *ᵥ x = 0 := by
  rw [LinearMap.mem_ker,mulVecLin_apply, ← s.t, ← s.d]
  constructor
  · intro h
    rw [← mulVec_mulVec, ← mulVec_mulVec, h,mulVec_zero,mulVec_zero]
    exact ⟨rfl,rfl⟩
  · rintro ⟨ht,hd⟩
    apply s.detect
    · rw [mulVec_mulVec, ht, mulVec_zero]
    · rw [mulVec_mulVec, hd, mulVec_zero]

private theorem epi : ∃ V, U.IsHom V s.p :=
  RSys.exists_epi_gen s.rat s.surj (by
    rintro (t|⟨σ,hσ⟩) x hx <;>
      obtain ⟨ht,hd⟩ := (s.ker x).mp hx
    · suffices B.t *ᵥ ((U.T t).val *ᵥ x) = 0 ∧ B.d *ᵥ ((U.T t).val *ᵥ x) = 0 from (s.ker _).mpr this
      rw [mulVec_mulVec,mulVec_mulVec,B.hol,B.anti,smul_mulVec,smul_mulVec,ht,hd]
      simp
    · have h (f) := B.jump σ f x (congrFun ht f) (congrFun hd f)
      exact (s.ker _).mpr ⟨funext fun f => (h f).1, funext fun f => (h f).2⟩)

private theorem lattice [Γ.FiniteIndex] :
    Set.range (fun v : O.Ax → ℚ => s.T *ᵥ fun j => (v j : ℂ)) = O.lattice := by
  let f : (O.Ax → ℚ) →ₗ[ℚ] (O → ℂ) := {
    toFun := fun v => s.T *ᵥ vecMap (algebraMap ℚ ℂ) v
    map_add' := by simp [mulVec_add]
    map_smul' := by intro c x; rw [map_smulₛₗ, mulVec_smul, IsScalarTower.algebraMap_smul]; rfl }
  have h (γ) : ∃ v, vecMap (algebraMap ℚ ℂ) v = s.p *ᵥ B.cycles γ ∧ f v = O.vector γ := by
    obtain ⟨v,hv⟩ := isRationalPoint_vec_iff.mp (s.rat.mulVec (B.rat γ))
    exact ⟨v,hv, by change s.T *ᵥ _ = _; rw [hv, mulVec_mulVec, s.t, B.periods]⟩
  suffices f.range = O.lattice from congrArg SetLike.coe this
  refine le_antisymm ?_ (O.lattice_le f.range Γ fun γ _ => by
    obtain ⟨v,-,e⟩ := h γ; exact ⟨v,e⟩)
  rintro _ ⟨v,rfl⟩
  change v ∈ O.lattice.comap f
  rw [← vecMap_mem_vecSpan_iff (algebraMap ℚ ℂ)]
  obtain ⟨y,hy,e⟩ := s.lift (vecMap (algebraMap ℚ ℂ) v)
  rw [← e]
  refine (Submodule.span_le (p :=
    (vecSpan _ (O.lattice.comap f)).comap s.p.mulVecLin)).mpr ?_ hy
  rintro _ ⟨γ,hγ,rfl⟩
  obtain ⟨w,hw,ef⟩ := h γ
  rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, ← hw]
  rw [vecMap_mem_vecSpan_iff, Submodule.mem_comap, ef]
  exact O.vector_mem γ (B.subgroup hγ)

variable {V : RSys ⊥ HT O.Ax} (h : U.IsHom V s.p)
include h

private theorem jmp (σ) (x) :
    s.T *ᵥ (V.jump σ).val *ᵥ s.p *ᵥ x = B.t *ᵥ (U.jump σ).val *ᵥ x ∧
    (s.T * O.c.val) *ᵥ (V.jump σ).val *ᵥ s.p *ᵥ x = B.d *ᵥ (U.jump σ).val *ᵥ x := by
  rw [mulVec_mulVec _ (V.jump σ).val, ← h.jump_comm (.bot σ), ← mulVec_mulVec,
    ← s.t, ← s.d]
  constructor <;> simp only [mulVec_mulVec, Matrix.mul_assoc]

private theorem jump_conj : V.jump conjGal = O.c := by
  apply Units.ext
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨y,rfl⟩ := s.surj x
  apply s.detect
  · rw [(s.jmp h conjGal y).1, mulVec_mulVec,B.flip, mulVec_mulVec, mulVec_mulVec,s.d]
  · rw [(s.jmp h conjGal y).2, mulVec_mulVec,B.unflip, ← mulVec_mulVec]
    have e (z) : O.c.val *ᵥ O.c.val *ᵥ z = z := by
      funext i
      cases i <;> simp [Orbit.c_mulVec]
    rw [e, mulVec_mulVec,s.t]

private def witness [Γ.FiniteIndex] : PureWitness O m V where
  test := s.T
  lattice := s.lattice
  real f := by
    have e := B.real f
    rw [← s.t, twistRow, s.rat _ (.rat _), ← s.d] at e
    apply rowCancel s.surj
    beta_reduce
    rw [smul_vecMul]
    exact e
  hol x := mat_cancel_right s.surj (by
    rw [Matrix.mul_assoc, ← h.comm, ← Matrix.mul_assoc, Matrix.smul_mul,s.t,B.hol])
  anti x := mat_cancel_right s.surj (by
    rw [Matrix.mul_assoc, ← h.comm, ← Matrix.mul_assoc, Matrix.smul_mul,s.d,B.anti])
  splitPlus := s.left
  splitMinus := s.right
  jump_conj := s.jump_conj h
  jump_plane σ f y := by
    obtain ⟨x,rfl⟩ := s.surj y
    rw [(s.jmp h σ x).1,(s.jmp h σ x).2,mulVec_mulVec,mulVec_mulVec,s.t,s.d]
    exact B.jump σ f x

private theorem mu [Γ.FiniteIndex] : (s.witness h).MuModel := by
  intro σ f
  let r := (s.witness h).dR
  suffices twist σ.toRingEquiv (r f) = r (O.gal σ f) from fun i => congrFun this i
  have e : r * U.dR V s.p = tau^(m+1) • (B.t * (U.P⁻¹).val) := by
    change (tau^(m+1) • (s.T * (V.P⁻¹).val)) * _ = _
    rw [RSys.dR, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc s.T, gl_inv_mul_cancel_left,
      s.t]
  apply rowCancel ((U.msurj_dR V).mpr s.surj)
  have g := B.mu σ f
  dsimp only at g
  rw [← e, twistRow, h.rat_dR _ (.bot _)] at g
  exact g

end Split

/-- The period-lattice quotient, with the tests exactly prescribed. -/
theorem quotient [Γ.FiniteIndex] :
    ∃ (V : RSys ⊥ HT O.Ax) (p : Matrix O.Ax I ℂ) (W : PureWitness O m V),
      U.IsHom V p ∧ W.test * p = B.t ∧ W.MuModel ∧
      ∀ y, ∃ x ∈ Submodule.span ℂ (B.cycles '' Γ), p *ᵥ x = y := by
  obtain ⟨s⟩ := B.split
  obtain ⟨V,h⟩ := s.epi
  exact ⟨V,s.p,s.witness h,h,s.t,s.mu h,s.lift⟩

end QuotientInput
end OAI.NumberTheory.Transcendence.MixedTate.Modular
