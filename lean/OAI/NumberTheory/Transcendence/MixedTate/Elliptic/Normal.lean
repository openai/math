module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PeriodSpec
import OAI.NumberTheory.Transcendence.Shared.Exchange

/-! # Passing between a normal form for period matrices and modular triples -/

open Matrix UpperHalfPlane AlgebraicGeometry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Groups

/-- Standard matrix of periods. -/
def standard (τ : ℍ) (w u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![w, τ * w; u, τ * u - tatePeriod / w]

structure Normal (A : AGp (Sp qbar)) (τ : ℍ) where
  /-- An algebraic tangent. -/
  v : A.ratLie
  v_ne_zero : v ≠ 0
  /-- Period and quasi period for horizontal lattice direction. -/
  w : ℂ
  u : ℂ
  w_ne_zero : w ≠ 0
  horiz : w • A.extend fiber v ∈ A.lattice fiber
  vert : ((τ : ℂ) * w) • A.extend fiber v ∈ A.lattice fiber
  deriv : ∃ a ∈ qbar, ∃ b ∈ qbar, a ≠ 0 ∧
    j' τ = a * w^2 / tatePeriod ∧
    j'' τ = j' τ * ((b * w^2 - 2 * u * w) / tatePeriod)
  normal : ∀ X : HSys (Fin 2), A.Realizes X →
    ∃ L R : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, L i j ∈ qbar) ∧ (∀ i j, R i j ∈ qbar) ∧
      X.P.val = L * standard τ w u * R

class NormalTheory : Prop where
  normal {A} : EllipticCurve A → NonCM A →
    ∀ τ, j τ = jInvariant A → Nonempty (Normal A τ)

namespace Normal

variable {A : AGp (Sp qbar)} {X : HSys (Fin 2)} {τ : ℍ}
variable {F : IntermediateField qbar ℂ}

private lemma incl {a : ℂ} (ha : a ∈ qbar) : a ∈ F :=
  F.algebraMap_mem ⟨a,ha⟩

section
variable {R : Type*} [SetLike R ℂ] [SubfieldClass R ℂ] {F : R}
variable {x y : Matrix (Fin 2) (Fin 2) ℂ}

private lemma det_mem (hx : ∀ i j, x i j ∈ F) : x.det ∈ F := by
  rw [det_fin_two]
  exact sub_mem (mul_mem (hx _ _) (hx _ _)) (mul_mem (hx _ _) (hx _ _))

private lemma mul_mem' (hx : ∀ i j, x i j ∈ F) (hy : ∀ i j, y i j ∈ F) :
    ∀ i j, (x * y) i j ∈ F :=
  by
    intro i j
    rw [Matrix.mul_apply]
    exact sum_mem (fun _ _ => mul_mem (hx _ _) (hy _ _))

private lemma inv_mem' (hx : ∀ i j, x i j ∈ F) : ∀ i j, x⁻¹ i j ∈ F := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  refine mul_mem (inv_mem (det_mem hx)) ?_
  fin_cases i <;> fin_cases j <;> simp [hx, neg_mem_iff]

end

variable (p : Normal A τ)

include p

lemma det (hr : A.Realizes X) :
    ∃ c ∈ qbar, c ≠ 0 ∧ X.P.val.det = c * tatePeriod := by
  obtain ⟨L,R,hL,hR,e⟩ := p.normal X hr
  let c := -(L.det * R.det)
  refine ⟨c, neg_mem (mul_mem (det_mem hL) (det_mem hR)), ?_⟩
  have h : X.P.val.det = c * tatePeriod := by
    rw [e, det_mul, det_mul]
    simp [standard, det_fin_two, c]
    field_simp [p.w_ne_zero]
    ring
  exact ⟨left_ne_zero_of_mul (h ▸ X.P.det_ne_zero), h⟩

lemma field_iff (hr : A.Realizes X) :
    matrixField qbar X.P ≤ F ↔
      tatePeriod ∈ F ∧ (τ : ℂ) ∈ F ∧ p.w ∈ F ∧ p.u ∈ F := by
  rw [matrixField_le_iff]
  obtain ⟨L,R,hL,hR,e⟩ := p.normal X hr
  have l : ∀ i j, L i j ∈ F := fun i j => incl (hL i j)
  have r : ∀ i j, R i j ∈ F := fun i j => incl (hR i j)
  constructor
  · intro h
    obtain ⟨c,hc,hc',ec⟩ := p.det hr
    refine ⟨?_,?_⟩
    · rw [← mul_div_cancel_left₀ tatePeriod hc', ← ec]
      exact F.div_mem (det_mem h) (incl hc)
    · have det := X.P.det_ne_zero
      rw [e, det_mul, det_mul, mul_ne_zero_iff, mul_ne_zero_iff] at det
      have mem : ∀ i j, standard τ p.w p.u i j ∈ F := by
        have eq : standard τ p.w p.u = L⁻¹ * X.P.val * R⁻¹ := by
          rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det.1.1), one_mul,
            Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det.2), mul_one]
        rw [eq]
        exact mul_mem' (mul_mem' (inv_mem' l) h) (inv_mem' r)
      refine ⟨?_, mem 0 0, mem 1 0⟩
      rw [← mul_div_cancel_right₀ (τ : ℂ) p.w_ne_zero]
      exact F.div_mem (mem 0 1) (mem 0 0)
  · rintro ⟨ht,htau,hw,hu⟩
    change ∀ i j, X.P.val i j ∈ F
    rw [e]
    refine mul_mem' (mul_mem' l ?_) r
    intro i j
    fin_cases i <;> fin_cases j
    · exact hw
    · exact F.mul_mem htau hw
    · exact hu
    · exact F.sub_mem (F.mul_mem htau hu) (F.div_mem ht hw)

lemma triple (hr : A.Realizes X) :
    (τ : ℂ) ∈ matrixField qbar X.P ∧
    j' τ ∈ matrixField qbar X.P ∧ j'' τ ∈ matrixField qbar X.P := by
  let F := matrixField qbar X.P
  obtain ⟨a,ha,b,hb,_,dj,ddj⟩ := p.deriv
  obtain ⟨ht,htau,hw,hu⟩ := (p.field_iff hr).mp le_rfl
  have h : j' τ ∈ F := by rw [dj]; exact F.div_mem (F.mul_mem (incl ha) (pow_mem hw _)) ht
  rw [ddj]
  exact ⟨htau,h,F.mul_mem h (F.div_mem (F.sub_mem
    (F.mul_mem (incl hb) (pow_mem hw _))
    (F.mul_mem (F.mul_mem (ofNat_mem ..) hu) hw)) ht)⟩

lemma le_of_triple (hr : A.Realizes X) (ht : tatePeriod ∈ F)
    (root : ∀ x : ℂ, x ^ 2 ∈ F → x ∈ F)
    (htau : (τ : ℂ) ∈ F) (hdj : j' τ ∈ F) (hddj : j'' τ ∈ F) :
    matrixField qbar X.P ≤ F := by
  obtain ⟨a,ha,b,hb,hna,dj,ddj⟩ := p.deriv
  have ws : p.w ^ 2 = j' τ * tatePeriod / a := by rw [dj]; field_simp
  have hwn := p.w_ne_zero
  have djn : j' τ ≠ 0 := by rw [dj]; exact div_ne_zero (mul_ne_zero hna (pow_ne_zero _ hwn)) tatePeriod_ne_zero
  have uv : p.u = (b * p.w ^ 2 - j'' τ * tatePeriod / j' τ) / (2 * p.w) := by
    rw [ddj]
    field_simp
    ring
  have hw := root p.w (ws.symm ▸ F.div_mem (F.mul_mem hdj ht) (incl ha))
  refine (p.field_iff hr).mpr ⟨ht,htau,hw,?_⟩
  rw [uv]
  exact F.div_mem (F.sub_mem (F.mul_mem (incl hb) (pow_mem hw _))
    (F.div_mem (F.mul_mem hddj ht) hdj)) (F.mul_mem (ofNat_mem ..) hw)

lemma le_of_pair (hA : EllipticCurve A) (hr : A.Realizes X) (ht : tatePeriod ∈ F)
    {z : Fin 2 → ℂ} (hz : PeriodPair A z)
    (zf : ∀ i, z i ∈ F) (hu : p.u ∈ F) :
    matrixField qbar X.P ≤ F := by
  obtain ⟨v,_,b,hb⟩ := hz
  have top : qbar ∙ p.v = (⊤ : Submodule qbar A.ratLie) :=
    (finrank_eq_one_iff_of_nonzero _ p.v_ne_zero).mp hA.2
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (show v ∈ qbar ∙ p.v by simp [top])
  have mem (x : ℂ) (hx : x • A.extend fiber p.v ∈ A.lattice fiber) : x ∈ F := by
    let y : A.latticeQ fiber := ⟨_, AGp.lattice_le_latticeQ hx⟩
    have hy : x = ∑ i, (b.repr y i : ℂ) * (z i * c) := by
      apply smul_left_injective ℂ ((map_ne_zero_iff _ (A.extend_injective fiber)).mpr p.v_ne_zero)
      dsimp only
      rw [Finset.sum_smul]
      change y.val = _
      conv => lhs; rw [← b.sum_repr y]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hb, AGp.extend_sp_smul,
        mul_smul, Rat.cast_smul_eq_qsmul]
      rfl
    rw [hy]
    exact F.sum_mem fun _ _ => F.mul_mem (SubfieldClass.ratCast_mem ..) (F.mul_mem (zf _) (incl c.prop))
  have hw := mem p.w p.horiz
  refine (p.field_iff hr).mpr ⟨ht,?_,hw,hu⟩
  rw [← mul_div_cancel_right₀ (τ : ℂ) p.w_ne_zero]
  exact F.div_mem (mem _ p.vert) hw

end Normal

/-- Three entries per matrix: upper left, upper right and lower left. -/
def three {ι : Type} (Q : ι → GL (Fin 2) ℂ) : ι × Fin 3 → ℂ :=
  fun (i, k) => ![Q i 0 0, Q i 0 1, Q i 1 0] k

variable {ι : Type} [Finite ι] {A : ι → AGp (Sp qbar)} {τ : ι → ℍ}
variable {F : IntermediateField qbar ℂ}
variable {X : ι → HSys (Fin 2)}
variable (ai : AlgebraicIndependent F (three (fun i => (X i).P)))
include ai

private lemma transfer {z : ι × Fin 3 → ℂ}
    (h : ∀ E : IntermediateField qbar ℂ, F ≤ E → (∀ x : ℂ, x ^ 2 ∈ E → x ∈ E) →
      (∀ i, z i ∈ E) → ∀ i, matrixField qbar (X i).P ≤ E) :
    AlgebraicIndependent F z := by
  apply exchange_ai ai
  let L := IntermediateField.adjoin F (Set.range z)
  let E := ((algebraicClosure L ℂ).restrictScalars F).restrictScalars qbar
  have sub : ∀ {x : ℂ}, x ∈ L → x ∈ E := fun {x} hx =>
    (algebraicClosure L ℂ).algebraMap_mem ⟨_,hx⟩
  have root (x : ℂ) (hx : x ^ 2 ∈ E) : x ∈ E :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide)
      (mem_algebraicClosure_iff.mp hx))
  specialize h E (fun x hx => sub (L.algebraMap_mem ⟨x,hx⟩)) root
    (fun i => sub (IntermediateField.subset_adjoin F _ (Set.mem_range_self i)))
  rintro ⟨i,k⟩
  apply mem_algebraicClosure_iff.mp
  apply h i
  fin_cases k
  · exact matrixField_mem qbar _ 0 0
  · exact matrixField_mem qbar _ 0 1
  · exact matrixField_mem qbar _ 1 0

variable (p : ∀ i, Normal (A i) (τ i))
variable (hr : ∀ i, (A i).Realizes (X i))
variable (ht : tatePeriod ∈ F)
include p hr ht

lemma ai_triples : AlgebraicIndependent F (triples τ) :=
  transfer ai fun _ le root hz i => (p i).le_of_triple (hr i) (le ht) root
    (hz (i,0)) (hz (i,1)) (hz (i,2))

lemma ai_pair (hA : ∀ i, EllipticCurve (A i))
    {z : ι → Fin 2 → ℂ} (hz : ∀ i, PeriodPair (A i) (z i)) :
    AlgebraicIndependent F (Function.uncurry z) := by
  let y : ι × Fin 3 → ℂ := fun (i, k) => Fin.lastCases (p i).u (z i) k
  have hy : AlgebraicIndependent F y :=
    transfer ai fun _ le _ hy i => (p i).le_of_pair (hA i) (hr i) (le ht) (hz i)
      (fun k => by simpa [y] using hy (i,k.castSucc))
      (hy (i,Fin.last 2))
  have : Function.uncurry z = y ∘ Prod.map id Fin.castSucc := by
    funext ⟨i,k⟩
    simp [y]
  rw [this]
  exact hy.comp _ (Function.injective_id.prodMap (Fin.castSucc_injective 2))

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
