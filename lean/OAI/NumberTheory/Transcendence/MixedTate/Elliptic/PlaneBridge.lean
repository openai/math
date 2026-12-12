module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Independence
public import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! # From elliptic curves to independent planes -/

open CategoryTheory Matrix AlgebraicGeometry Complex

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open AGp Groups

variable {A : AGp (Sp qbar)} {X : HSys (Fin 2)} {f : A.Frame (Fin 2)}

private lemma eigen [RealizationTheory] (h : f.Model X) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (∀ t : HT, (X.T t⁻¹).val *ᵥ v = (t.1 : ℂ) • v) ∧
      (∀ t : HT, (X.T t⁻¹).val *ᵥ star v = (t.2 : ℂ) • star v) ∧
      (Matrix.of fun i k => ![v i, star (v i)] k).det ≠ 0 := by
  let j := f.mark.J.map Complex.ofReal
  have jj : j * j = -1 := by
    change f.mark.J.map ofRealHom * f.mark.J.map ofRealHom = _
    rw [← Matrix.map_mul, Mark.J_sq, Matrix.map_neg, Matrix.map_one]
    all_goals simp
  let e : Fin 2 → ℂ := Pi.single 0 1
  let v := e - I • (j *ᵥ e)
  have w : star v = e + I • (j *ᵥ e) := by
    ext i; fin_cases i <;> simp [v,j,e]
  have plus : j *ᵥ v = I • v := by
    dsimp only [v]
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec, jj, smul_sub, smul_smul, I_mul_I,
      neg_mulVec, one_mulVec, smul_neg, neg_one_smul]
    abel
  have minus : j *ᵥ star v = (-I) • star v := by
    rw [w]
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, jj, smul_add, smul_smul, neg_mul,
      I_mul_I, neg_neg, neg_mulVec, one_mulVec, smul_neg, neg_smul, one_smul]
    abel
  refine ⟨v,?_,?_,?_,?_⟩
  · intro h
    simpa [v,e,j] using congr_arg re (congrFun h 0)
  · intro t
    rw [h.rotation, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, plus, smul_smul, ← add_smul]
    congr 1
    simp
    field_simp
    ring
  · intro t
    rw [h.rotation, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, minus, smul_smul, ← add_smul]
    congr 1
    simp
    field_simp
    ring
  · have hn : f.mark.J 1 0 ≠ 0 := by
      intro eq
      have d := congr_fun (congr_fun f.mark.J_sq 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, eq] at d
      nlinarith
    rw [det_fin_two]
    convert show 2 * I * (f.mark.J 1 0 : ℂ) ≠ 0 by simp [hn] using 1
    simp [v,e,j]
    ring

private lemma torus_det [RealizationTheory] (h : A.Realizes X) (t : HT) :
    (X.T t).det = gl1 (hTate.T t) := by
  obtain ⟨v,_,hp,hm,hdet⟩ := eigen h.choose_spec
  obtain ⟨t,rfl⟩ := inv_surjective t
  let V := Matrix.of fun i k => ![v i, star (v i)] k
  let d := ![(t.1 : ℂ), (t.2 : ℂ)]
  have diag : (X.T t⁻¹).val * V = V * diagonal d := by
    ext i k
    rw [mul_diagonal, mul_comm]
    fin_cases k
    · exact congrFun (hp t) i
    · exact congrFun (hm t) i
  rw [gl1_hTate_T]
  apply Units.ext
  apply mul_right_cancel₀ hdet
  rw [GeneralLinearGroup.val_det_apply, ← det_mul, diag, det_mul, det_diagonal, mul_comm]
  simp [d,V,Fin.prod_univ_two,mul_comm]

private noncomputable def jtor : HT :=
  (Units.mk0 (-I) (by simp),Units.mk0 I I_ne_zero)

private lemma jtor_val [RealizationTheory] (h : f.Model X) :
    (X.T jtor).val = f.mark.J.map ofReal := by
  rw [h.rotation]
  have h₀ : ((jtor.1 : ℂ)⁻¹ + (jtor.2 : ℂ)⁻¹) / 2 = 0 := by simp [jtor]
  have h₁ : ((jtor.1 : ℂ)⁻¹ - (jtor.2 : ℂ)⁻¹) / (2*I) = 1 := by
    simp [jtor]
    field_simp
    ring
  rw [h₀,h₁,one_smul,zero_smul,zero_add]

public lemma PlaneBridge.assemblyStep [ExpTheory] [HomTheory] [RealizationTheory] :
    PlaneBridge where
  realizes ha := ha.1.exists_realizes (by simp [ha.2])
  motivic _ hr := hr.isOneMotivic
  torus _ _ hr := torus_det hr
  plane {ι} {A} ha X hr := by
    choose f hf using hr
    constructor
    · refine ⟨Inv.inv,inv_surjective,fun i => ?_⟩
      obtain ⟨v,hv,hp,hm,_⟩ := eigen (hf i)
      exact ⟨v,hv,hp,hm⟩
    intro i j P hp hc hn
    obtain ⟨Q,rfl⟩ := isRationalPoint_matrix_iff_range.mp hp
    have J : Q.map Rat.cast * (f i).mark.J = (f j).mark.J * Q.map Rat.cast := by
      have h : (Q.map (Rat.cast : ℚ → ℝ)).map ofRealHom = Q.map (algebraMap ℚ ℂ) := by
        ext; simp
      specialize hc jtor
      rw [jtor_val (hf i), jtor_val (hf j)] at hc
      apply Matrix.map_injective ofRealHom.injective
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, h]
      exact hc
    obtain ⟨n,hpos,g,hg⟩ := Mark.exists_hom_nsmul _ _ (f i).av (f j).av Q J
    have e : i = j := by
      by_contra hne
      have e : g = 0 := by_contra fun h => ha.2.2 hne ⟨g,h⟩
      rw [e,d_zero] at hg
      have := hg.unique_matrix (Mark.rep_zero ..)
      have : Q = 0 := by
        rw [← Nat.cast_smul_eq_nsmul ℚ] at this
        exact (smul_eq_zero.mp this).resolve_left (by positivity)
      exact hn (by simp [this])
    subst j
    obtain ⟨m,he⟩ := ha.2.1 i g
    rw [he,d_intCast] at hg
    have e := hg.unique_matrix ((f i).mark.rep_id.zsmul m)
    have ee : Q = ((m : ℚ) / n) • 1 := by
      rw [div_eq_inv_mul,mul_smul, ← inv_smul_smul₀ (show (n : ℚ) ≠ 0 from by positivity) Q,
        Nat.cast_smul_eq_nsmul,e,Int.cast_smul_eq_zsmul]
    refine ⟨rfl,m / (n : ℂ),?_⟩
    ext a b
    by_cases h : a = b <;> simp [ee,h]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
