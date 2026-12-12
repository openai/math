module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Polar
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational

/-!
# Rectangles of CM types via paired spectral frames

We realize one diagonal of the rectangle by a polar frame. Use as
Lie slice the centralizer of the associated field action. The determinant
(bivector) of the frame has constant type along the slice. At each point,
either diagonal can be realized *over ℂ at each embedding* with prescribed
determinant. Approximate such frames simultaneously over the CM field.

More precisely:

* The centralizer preserves a family of two-dimensional blocks
  (`RectData.plane`, indexed by embeddings).
* `T` transports the spectral decomposition at the center to that
  at any point, preserving blocks. Hence `wedge_identity`.
* For each diagonal, first choose a vector of desired type in each
  block using `T`. Take its `partner`, orthogonal and normalized
  for prescribed wedge. By `wedge_identity` the partner has correct type.
  We get a polar frame representing our point (`exists_frame`).
* Approximate the first vector family by a single vector over E in
  all embeddings. Its partner follows automatically; the new polar
  frame gives a CM point in the slice (`density`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Module NumberField Filter Topology
open Complex (I)
open scoped Classical ComplexOrder

section Bivector

variable {m n K L : Type*} [Field K] [Field L]

lemma map_bivector (σ : K →+* L) (v w : n → K) :
    (bivector v w).map σ = bivector (σ ∘ v) (σ ∘ w) := by
  ext; simp [bivector, vecMulVec]

lemma bivector_comb (v w : n → K) (a b c d : K) :
    bivector (a • v + b • w) (c • v + d • w) = (a*d - b*c) • bivector v w := by
  ext; simp [bivector, vecMulVec]; ring

lemma bivector_zero_right (v : n → K) : bivector v 0 = 0 := by ext; simp [bivector]

lemma bivector_mulVec_pair [Fintype n] (A : Matrix m n K) (v w : n → K) :
    bivector (A *ᵥ v) (A *ᵥ w) = A * bivector v w * Aᵀ := by
  simp [bivector, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

lemma bivector_eigen_add [Fintype n] {A : Matrix n n K} {v w : n → K} {a b : K}
    (hv : A *ᵥ v = a • v) (hw : A *ᵥ w = b • w) :
    A * bivector v w + bivector v w * Aᵀ = (a+b) • bivector v w := by
  simp [bivector, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
    hv, hw, smul_vecMulVec, vecMulVec_smul, add_smul, smul_sub]
  abel

lemma bivector_eigen_mul [Fintype n] {A : Matrix n n K} {v w : n → K} {a b : K}
    (hv : A *ᵥ v = a • v) (hw : A *ᵥ w = b • w) :
    A * bivector v w * Aᵀ = (a*b) • bivector v w := by
  rw [← bivector_mulVec_pair, hv, hw]
  simpa using bivector_comb v w a 0 0 b

end Bivector

variable {g : ℕ}
local notation "𝓙" => Matrix.J (Fin g) ℂ

section Partner

lemma contract_bivector (v w a : Idx g → ℂ) :
    bivector v w *ᵥ 𝓙 *ᵥ star a = (-jp a w) • v + jp a v • w := by
  have he (x) : x ⬝ᵥ 𝓙 *ᵥ star a = -jp a x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
    rfl
  simp [-mulVec_mulVec, bivector, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, he]

lemma bivector_ne_zero {v w : Idx g → ℂ} (h : jp v w = 0) (hv : jp v v ≠ 0)
    (hw : w ≠ 0) : bivector v w ≠ 0 := by
  intro he
  have := contract_bivector v w v
  rw [he, zero_mulVec, h, neg_zero, zero_smul, zero_add] at this
  exact smul_ne_zero hv hw this.symm

/-- Canonical partner orthogonal to a with given wedge, via contraction. -/
def partner (v w a : Idx g → ℂ) :=
  (-jp a w / jp a a) • v + (jp a v / jp a a) • w

lemma partner_orth (v w a : Idx g → ℂ) : jp a (partner v w a) = 0 := by
  rw [partner, jp_add_right, jp_smul_right, jp_smul_right]
  ring

variable {v w a : Idx g → ℂ}

lemma partner_wedge {r s : ℂ} (h : a = r • v + s • w) (hne : jp a a ≠ 0) :
    bivector a (partner v w a) = bivector v w := by
  have e : r * jp a v + s * jp a w = jp a a := by
    rw [← jp_smul_right, ← jp_smul_right, ← jp_add_right, ← h]
  rw [partner]
  conv_lhs => enter [1]; rw [h]
  rw [bivector_comb, ← mul_div_assoc, ← mul_div_assoc, ← sub_div,
    mul_neg, sub_neg_eq_add, e, div_self hne, one_smul]

lemma partner_eigen {R : EndMat g} (hR : InfSp R)
    {r s : ℂ} (hr : star r = -r) (ha : cx R *ᵥ a = r • a)
    (hb : cx R * bivector v w + bivector v w * (cx R)ᵀ = (r+s) • bivector v w) :
    cx R *ᵥ partner v w a = s • partner v w a := by
  let l := 𝓙 *ᵥ star a
  have heJ : (cx R)ᵀ * 𝓙 = -(𝓙 * cx R) := by
    rw [← cx_J, ← cx_transpose, ← cx_mul, infSp_iff.mp hR, cx_neg, cx_mul]
  have hel : (cx R)ᵀ *ᵥ l = r • l := by
    unfold l
    rw [mulVec_mulVec, heJ, neg_mulVec, ← mulVec_mulVec,
      ← star_mulVec_cx, ha, star_smul, hr, mulVec_smul, neg_smul, neg_neg]
  have he := congrArg (· *ᵥ l) hb
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hel, mulVec_smul,
    add_smul, add_comm (r • _), add_left_inj] at he
  have hp : partner v w a = (jp a a)⁻¹ • (bivector v w *ᵥ l) := by
    rw [partner, contract_bivector, smul_add,
      smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]
  rw [hp, mulVec_smul, he, smul_comm]

lemma partner_star (v w a : Idx g → ℂ) :
    partner (star v) (star w) (star a) = star (partner v w a) := by
  simp [partner, jp_star, star_smul]

lemma continuousAt_partner (v w : Idx g → ℂ) (hne : jp a a ≠ 0) :
    ContinuousAt (partner v w) a := by
  have hc := continuousAt_jp (t := a) continuousAt_id continuousAt_id
  exact (((continuousAt_jp continuousAt_id continuousAt_const).neg.div hc hne).smul
    continuousAt_const).add (((continuousAt_jp continuousAt_id continuousAt_const).div
      hc hne).smul continuousAt_const)

end Partner

variable {E : Type} [Field E] [NumberField E]

lemma partner_cm [IsCMField E] (v w a : Idx g → E) :
    ∃ b, ∀ σ : E →+* ℂ, σ ∘ b = partner (σ ∘ v) (σ ∘ w) (σ ∘ a) := by
  refine ⟨(-jpCM a w / jpCM a a) • v + (jpCM a v / jpCM a a) • w, fun σ => ?_⟩
  ext; simp [partner, map_jpCM]

structure RectData (E : Type) [Field E] [NumberField E] (g : ℕ) where
  p : Bool → CMType E
  u : Bool → Idx g → E
  f : E → Matrix (Idx g) (Idx g) ℚ
  polar : PolarCM p u
  action : ∀ r i (σ : E →+* ℂ), cx (rx (f r)) *ᵥ (σ ∘ u i) = σ r • (σ ∘ u i)

namespace RectData

variable (d : RectData E g)

abbrev slice := centralizer d.f

def plane (σ : E →+* ℂ) : Submodule ℂ (Idx g → ℂ) where
  carrier := {x | ∀ r, cx (rx (d.f r)) *ᵥ x = σ r • x}
  zero_mem' := fun _ => by simp
  add_mem' hx hy r := by rw [mulVec_add, hx r, hy r, smul_add]
  smul_mem' c _ hx r := by rw [mulVec_smul, hx r, smul_comm c]

abbrev v (σ : E →+* ℂ) := σ ∘ d.u false
abbrev w (σ : E →+* ℂ) := σ ∘ d.u true
abbrev wedge (σ) := bivector (d.v σ) (d.w σ)
abbrev x := bivector (d.u false) (d.u true)

lemma col_mem (i) (σ) : σ ∘ d.u i ∈ d.plane σ := fun r => d.action r i σ
lemma v_mem (σ) : d.v σ ∈ d.plane σ := d.col_mem _ _
lemma w_mem (σ) : d.w σ ∈ d.plane σ := d.col_mem _ _

lemma wedge_ne (σ) : d.wedge σ ≠ 0 :=
  bivector_ne_zero (d.polar.orth (show (false, σ) ≠ (true, σ) by simp))
    (d.polar.jp_ne (false, σ)) (d.polar.nonzero (true, σ))

lemma x_ne : d.x ≠ 0 := by
  intro he
  let σ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  apply d.wedge_ne σ
  rw [show d.wedge σ = d.x.map σ from (map_bivector _ _ _).symm, he]
  ext; simp

def cf (a z : Idx g → ℂ) := jp z a / jp z z

lemma cf_star (a z : Idx g → ℂ) : cf (star a) (star z) = star (cf a z) := by
  simp [cf, jp_star]

variable {σ σ' : E →+* ℂ} {a b : Idx g → ℂ}

lemma coord_action (a) (i σ) (r) :
    d.polar.basis.coord (i, σ) (cx (rx (d.f r)) *ᵥ a) =
      σ r * d.polar.basis.coord (i, σ) a := by
  have he : (d.polar.basis.coord (i, σ)).comp (cx (rx (d.f r))).mulVecLin =
      σ r • d.polar.basis.coord (i, σ) := by
    apply d.polar.basis.ext
    rintro ⟨j, τ⟩
    have hb : cx (rx (d.f r)) *ᵥ d.polar.basis (j, τ) = τ r • d.polar.basis (j, τ) := by
      rw [d.polar.basis_apply]
      exact d.action r j τ
    rw [LinearMap.comp_apply, mulVecLin_apply, hb, _root_.map_smul]
    simp [Finsupp.single_apply]
    aesop
  exact LinearMap.congr_fun he a

lemma coord_zero (ha : a ∈ d.plane σ) (h : σ' ≠ σ) (i) :
    d.polar.basis.coord (i, σ') a = 0 := by
  by_contra hn
  apply h
  ext r
  have he := d.coord_action a i σ' r
  rw [ha r, _root_.map_smul, smul_eq_mul] at he
  exact mul_right_cancel₀ hn he.symm

lemma expand (ha : a ∈ d.plane σ) :
    a = cf a (d.v σ) • d.v σ + cf a (d.w σ) • d.w σ := by
  have hx (i) : ∑ τ : E →+* ℂ, d.polar.basis.repr a (i, τ) • d.polar.basis (i, τ) =
      cf a (σ ∘ d.u i) • (σ ∘ d.u i) := by
    rw [Finset.sum_eq_single σ]
    · rw [d.polar.coeff_eq, d.polar.basis_apply]
      rfl
    · intro τ _ hne
      have hz : d.polar.basis.repr a (i, τ) = 0 := d.coord_zero ha hne i
      rw [hz, zero_smul]
    · simp
  have he := d.polar.basis.sum_repr a
  rw [Fintype.sum_prod_type, Fintype.sum_bool, hx, hx, add_comm] at he
  exact he.symm

lemma jp_zero (ha : a ∈ d.plane σ) (hb : b ∈ d.plane σ') (h : σ ≠ σ') : jp a b = 0 := by
  have he (i) : jp (σ ∘ d.u i) b = 0 := by
    have hz : d.polar.basis.repr b (i, σ) = 0 := d.coord_zero hb h i
    rw [d.polar.coeff_eq, div_eq_zero_iff] at hz
    exact hz.resolve_right (d.polar.jp_ne _)
  rw [d.expand ha, jp_add_left, jp_smul_left, jp_smul_left,
    show jp (d.v σ) _ = 0 from he _, show jp (d.w σ) _ = 0 from he _, mul_zero, mul_zero,
    add_zero]

variable {t : Bool → CMType E} {τ : Mat g}

lemma loc_of_frame {v : Slots Bool E → Idx g → ℂ} (h : Polar (weights t) v)
    (hm : ∀ i σ, v (i, σ) ∈ d.plane σ) :
    polarPoint (weights t) v ∈ loc d.slice := by
  refine ⟨h.isSiegel, h.isSiegel.infSp, fun r => ?_⟩
  apply cx_injective
  rw [cx_mul, cx_mul]
  apply h.ext_mat
  rintro ⟨i, σ⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hm i σ r, mulVec_smul, h.pure, mulVec_smul, hm i σ r,
    smul_comm]

abbrev center := pointCM d.p d.u

lemma center_mem : d.center ∈ loc d.slice :=
  d.loc_of_frame d.polar (fun i σ => d.col_mem i σ)

/-! ## Transport in the slice -/

def T (τ) := cx (C τ + C d.center)

lemma T_unit (h : τ ∈ loc d.slice) : IsUnit (d.T τ) := by
  have hu := h.1.valid.add_unit d.center_mem.1.valid
  exact IsUnit.of_mul_eq_one (cx ↑(hu.unit⁻¹)) (by rw [T, ← cx_mul, hu.mul_val_inv, cx_one])

def vec (τ : Mat g) (i : Bool) (σ : E →+* ℂ) := d.T τ *ᵥ (σ ∘ d.u i)

lemma vec_ne (h : τ ∈ loc d.slice) (i σ) : d.vec τ i σ ≠ 0 := by
  intro he
  apply d.polar.nonzero (i, σ)
  apply mulVec_injective_of_isUnit (d.T_unit h)
  rw [mulVec_zero]
  exact he

lemma vec_mem (h : τ ∈ loc d.slice) (i σ) : d.vec τ i σ ∈ d.plane σ := by
  intro r
  have hsum := d.slice.L.add_mem h.2 d.center_mem.2
  rw [vec, T, mulVec_mulVec, ← cx_mul, ← (hsum.2 r).eq, cx_mul, ← mulVec_mulVec,
    d.action, mulVec_smul]

lemma vec_eigen (h : τ ∈ loc d.slice) (i σ) :
    cx (C τ) *ᵥ d.vec τ i σ = (d.p i).weight σ • d.vec τ i σ := by
  have he : cx (C τ) * d.T τ = d.T τ * cx (C d.center) := by
    rw [T, ← cx_mul, ← cx_mul, Matrix.mul_add, Matrix.add_mul, h.1.C_sq,
      d.center_mem.1.C_sq, add_comm]
  have hp := d.polar.pure_type i σ
  rw [vec, mulVec_mulVec, he, ← mulVec_mulVec, hp, mulVec_smul]

lemma wedge_identity (h : τ ∈ loc d.slice) (σ) :
    cx (C τ) * d.wedge σ + d.wedge σ * (cx (C τ))ᵀ =
      ((d.p false).weight σ + (d.p true).weight σ) • d.wedge σ := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, bivector (d.vec τ false σ) (d.vec τ true σ) = r • d.wedge σ := by
    rw [d.expand (d.vec_mem h false σ), d.expand (d.vec_mem h true σ)]
    exact ⟨_, bivector_comb _ _ _ _ _ _⟩
  have hu := d.T_unit h
  have hr0 : r ≠ 0 := by
    intro he
    rw [he, zero_smul, vec, vec, bivector_mulVec_pair] at hr
    apply d.wedge_ne σ
    apply hu.mul_left_cancel
    apply ((isUnit_transpose _).mpr hu).mul_right_cancel
    rw [Matrix.mul_zero, Matrix.zero_mul]
    exact hr
  have he := bivector_eigen_add (d.vec_eigen h false σ) (d.vec_eigen h true σ)
  rw [hr, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm _ r] at he
  exact smul_right_injective _ hr0 he

lemma vec_star (τ) (i σ) : d.vec τ i (star σ) = star (d.vec τ i σ) := by
  rw [vec, vec, T, star_mulVec_cx]
  rfl

/-! ## Real and approximating frames -/

def MatchDiagonal (t : Bool → CMType E) : Prop :=
  (d.p false).delta + (d.p true).delta = (t false).delta + (t true).delta

lemma reorder (ht : d.MatchDiagonal t) :
    ∃ i : (E →+* ℂ) → Bool,
      (∀ σ, i (star σ) = i σ) ∧
      ∀ σ, (d.p (i σ)).weight σ = (t false).weight σ := by
  refine ⟨fun σ => if (d.p false).delta σ = (t false).delta σ then false else true,
    fun σ => by simp, fun σ => ?_⟩
  rw [CMType.weight_eq, CMType.weight_eq]
  have he := congrFun ht σ
  rw [Pi.add_apply, Pi.add_apply] at he
  have hb (p : CMType E) : p.delta σ = 0 ∨ p.delta σ = 1 := by
    unfold CMType.delta; split <;> simp
  dsimp only
  split
  · rename_i he'; rw [he']
  · rw [show (d.p true).delta σ = (t false).delta σ from by
      have h1 := hb (d.p false)
      have h2 := hb (d.p true)
      have h3 := hb (t false)
      have h4 := hb (t true)
      omega]

variable {z : (E →+* ℂ) → Idx g → ℂ}

def frame (z : (E →+* ℂ) → Idx g → ℂ) : Slots Bool E → Idx g → ℂ
  | (false, σ) => z σ
  | (true, σ) => partner (d.v σ) (d.w σ) (z σ)

def pt (t : Bool → CMType E) (z : (E →+* ℂ) → Idx g → ℂ) :=
  polarPoint (weights t) (d.frame z)

lemma frame_mem (hm : ∀ σ, z σ ∈ d.plane σ) (i σ) : d.frame z (i, σ) ∈ d.plane σ := by
  cases i
  · exact hm σ
  · exact (d.plane σ).add_mem ((d.plane σ).smul_mem _ (d.v_mem σ))
      ((d.plane σ).smul_mem _ (d.w_mem σ))

lemma frame_polar (hm : ∀ σ, z σ ∈ d.plane σ)
    (hc : ∀ σ, z (star σ) = star (z σ))
    (hs : ∀ i, 0 < (weights t i * jp (d.frame z i) (d.frame z i)).re) :
    Polar (weights t) (d.frame z) where
  card := d.polar.card
  sign := hs
  wt := by intro; unfold weights CMType.weight; split <;> simp
  conj := by
    rintro ⟨i, σ⟩
    refine ⟨(i, star σ), ?_, by simp [weights]⟩
    cases i
    · exact hc σ
    · rw [frame, frame, hc]
      exact partner_star _ _ _
  orth := by
    rintro ⟨i, σ⟩ ⟨j, σ'⟩ hne
    by_cases he : σ = σ'
    · subst σ'
      cases i <;> cases j
      · exact (hne rfl).elim
      · exact partner_orth _ _ _
      · rw [jp_swap, frame, frame, partner_orth, star_zero, neg_zero]
      · exact (hne rfl).elim
    · exact d.jp_zero (d.frame_mem hm _ _) (d.frame_mem hm _ _) he

lemma frame_wedge (hm : z σ ∈ d.plane σ) (hne : jp (z σ) (z σ) ≠ 0) :
    bivector (d.frame z (false, σ)) (d.frame z (true, σ)) = d.wedge σ :=
  partner_wedge (d.expand hm) hne

lemma exists_frame (ht : d.MatchDiagonal t) (h : τ ∈ loc d.slice) :
    ∃ z, (∀ σ, z σ ∈ d.plane σ) ∧ (∀ σ, z (star σ) = star (z σ)) ∧
      Polar (weights t) (d.frame z) ∧ d.pt t z = τ := by
  obtain ⟨i, ic, ie⟩ := d.reorder ht
  let z := fun σ => d.vec τ (i σ) σ
  have hm (σ) : z σ ∈ d.plane σ := d.vec_mem h _ _
  have hc (σ) : z (star σ) = star (z σ) := by unfold z; rw [ic, d.vec_star]
  have hf (σ) : cx (C τ) *ᵥ z σ = (t false).weight σ • z σ := by
    rw [← ie]
    exact d.vec_eigen h _ _
  have he (j) : cx (C τ) *ᵥ d.frame z j = weights t j • d.frame z j := by
    obtain ⟨_ | _, σ⟩ := j
    · exact hf σ
    · rw [frame]
      apply partner_eigen h.1.infSp _ (hf σ)
      · have hw := d.wedge_identity h σ
        have hr := congrFun (CMType.weight_rectangle ht) σ
        rw [Pi.add_apply, Pi.add_apply] at hr
        rw [hr] at hw
        exact hw
      · simp
  have hz (σ) : z σ ≠ 0 := d.vec_ne h _ _
  have hn (j) : d.frame z j ≠ 0 := by
    obtain ⟨_ | _, σ⟩ := j
    · exact hz σ
    · have hp := jp_positive (hz σ) h.1.H_pos (hf σ)
      have hj : jp (z σ) (z σ) ≠ 0 := fun hj => by simp [hj] at hp
      intro hz'
      apply d.wedge_ne σ
      rw [← d.frame_wedge (hm σ) hj, hz', bivector_zero_right]
  have hpol := d.frame_polar (t := t) hm hc
    (fun j => (Complex.pos_iff.mp (jp_positive (hn j) h.1.H_pos (he j))).1)
  exact ⟨z, hm, hc, hpol, hpol.eq h.1 he⟩

lemma approx_first (hm : ∀ σ, z σ ∈ d.plane σ) (hc : ∀ σ, z (star σ) = star (z σ)) :
    z ∈ closure {z' | (∀ σ, z' σ ∈ d.plane σ) ∧ ∃ a, ∀ σ : E →+* ℂ, z' σ = σ ∘ a} := by
  have hf := approx_embeddings (x := fun σ => cf (z σ) (d.v σ))
    (fun σ => by rw [hc]; exact cf_star _ _)
  have hg := approx_embeddings (x := fun σ => cf (z σ) (d.w σ))
    (fun σ => by rw [hc]; exact cf_star _ _)
  rw [funext (fun σ => d.expand (hm σ))]
  apply map_mem_closure₂ (f := fun x y σ => x σ • d.v σ + y σ • d.w σ) _ hf hg
  · rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
    refine ⟨fun σ => (d.plane σ).add_mem ((d.plane σ).smul_mem _ (d.v_mem _))
      ((d.plane σ).smul_mem _ (d.w_mem _)),
      r • d.u false + s • d.u true, fun σ => ?_⟩
    ext; simp [v, w]
  · unfold Function.uncurry
    fun_prop

lemma continuous_frame (hp : Polar (weights t) (d.frame z)) :
    ContinuousAt d.frame z := by
  rw [continuousAt_pi]
  rintro ⟨_ | _, σ⟩
  · exact (continuous_apply σ).continuousAt
  · have hn : jp (z σ) (z σ) ≠ 0 := hp.jp_ne (false, σ)
    exact (continuousAt_partner _ _ hn).comp (x := z) (f := fun w => w σ)
      (continuous_apply σ).continuousAt

lemma rect_of_frame [IsCMField E]
    (hp : Polar (weights t) (d.frame z)) (hm : ∀ σ, z σ ∈ d.plane σ)
    {a : Idx g → E} (ha : ∀ σ : E →+* ℂ, z σ = σ ∘ a) :
    RectPoint d.x (t false) (t true) (d.pt t z) := by
  obtain ⟨b, hb⟩ := partner_cm (d.u false) (d.u true) a
  let u' : Bool → Idx g → E := fun i => if i then b else a
  have he : embCols u' = d.frame z := by
    funext ⟨i, σ⟩
    cases i
    · exact (ha σ).symm
    · rw [frame, ha]
      exact hb σ
  have hpol : PolarCM t u' := by rwa [PolarCM, he]
  rw [pt, ← he]
  refine ⟨hpol.isCM, _, _, hpol.pure_type false, hpol.pure_type true, ?_⟩
  let σ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  apply Matrix.map_injective σ.injective
  dsimp only
  rw [x, map_bivector, map_bivector]
  change bivector (embCols u' (false, σ)) (embCols u' (true, σ)) = _
  rw [he]
  exact d.frame_wedge (hm σ) (hp.jp_ne (false, σ))

lemma density [IsCMField E] (ht : d.MatchDiagonal t) :
    loc d.slice ⊆ closure {τ ∈ loc d.slice | RectPoint d.x (t false) (t true) τ} := by
  intro τ h
  obtain ⟨z, hm, hc, hp, rfl⟩ := d.exists_frame ht h
  have hf := d.continuous_frame hp
  have hs : ∀ᶠ z' in 𝓝 z, ∀ i, 0 < (weights t i * jp (d.frame z' i) (d.frame z' i)).re := by
    rw [eventually_all]
    intro i
    have hi := continuousAt_pi.mp hf i
    have hi' : ContinuousAt
        (fun z' => (weights t i * jp (d.frame z' i) (d.frame z' i)).re) z :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (continuousAt_jp hi hi))
    exact hi' (Ioi_mem_nhds (hp.sign i))
  have hpt : ContinuousAt (d.pt t) z := hp.continuousAt.comp hf
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨z', ⟨hs', hu'⟩, hm', a, ha⟩ := mem_closure_iff_nhds.mp (d.approx_first hm hc) _
    (hs.and (show ∀ᶠ z' in 𝓝 z, d.pt t z' ∈ U from hpt hU))
  have hp' := d.frame_polar hm' (fun σ => by rw [ha, ha]; rfl) hs'
  exact ⟨_, hu', d.loc_of_frame hp' (d.frame_mem hm'), d.rect_of_frame hp' hm' ha⟩

end RectData

theorem RectFamily.assemblyStep : RectFamily where
  rectangle {E} _ _ _ p q r s h := by
    let t := fun i : Bool => if i then q else p
    let t' := fun i : Bool => if i then s else r
    obtain ⟨g, u, hu⟩ := exists_polar_cm t
    obtain ⟨f, hf⟩ := hu.exists_action
    have he (a) : cx (rx (f a)) = cq (f a) := by ext; simp [cx, rx, cq]
    let d : RectData E g := ⟨t, u, f, hu, fun a i σ => by rw [he]; exact hf a i σ⟩
    refine ⟨g, d.slice, d.x, d.x_ne, ⟨_, d.center_mem⟩,
      d.density (t := t) rfl, d.density (t := t') h, ?_⟩
    intro τ hτ σ
    rw [RectData.x, map_bivector]
    exact d.wedge_identity hτ σ

end OAI.NumberTheory.Transcendence.Exponential.Siegel
