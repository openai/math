module

public import OAI.NumberTheory.Langlands.LatticeModifications.Royal
public import OAI.NumberTheory.Langlands.Euler.Fee

/-!
# Sheen of a royal writer under real pricing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Regalia

open Lab Euler MvPolynomial
open scoped ComplexConjugate

variable {ι σ : Type}

lemma map_diff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (a p : MvPolynomial σ R) :
    map φ (diff a p) = diff (map φ a) (map φ p) := by
  induction a using MvPolynomial.induction_on generalizing p with
  | C c =>
    rw [diff_C,map_C,diff_C,smul_eq_C_mul,map_mul,map_C,smul_eq_C_mul]
  | add a b ha hb =>
    simpa only [map_add,LinearMap.add_apply] using congrArg₂ (·+·) (ha p) (hb p)
  | mul_X a i h =>
    rw [map_mul (map φ),map_X,diff_mul,diff_mul,h,diff_X,diff_X,pderiv_map]

lemma eval_conj (x : σ → ℝ) (a : MvPolynomial σ ℂ) :
    eval (rc x) (map conj a) = conj (eval (rc x) a) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [map_C,eval_C,eval_C]
  | add a b h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X a i h => rw [map_mul,map_X,map_mul,h,eval_X,map_mul,map_mul,eval_X]; simp


/-- Reality can be tested on any determining set of real evaluations. -/
lemma conj_fixed {S : Set (σ → ℝ)} (h : Determining (rc '' S))
    (a : MvPolynomial σ ℂ)
    (r : ∀ x ∈ S, (eval (rc x) a).im = 0) :
    map conj a = a := by
  apply h.ext
  rintro _ ⟨x,hx,rfl⟩
  rw [eval_conj,Complex.conj_eq_iff_im]
  exact r x hx

variable [Finite σ] (p : Regalia ι) (u : ι → σ → ℝ) (d : σ → ℝ)

lemma conj_patch :
    map conj (p.patch u d) = p.patch u d := by
  have op_fixed (x : σ → ℝ) : map conj (op x) = op x := by
    let := Fintype.ofFinite σ
    simp only [op,dir_apply,map_sum,smul_eq_C_mul,map_mul,map_C,map_X,Complex.conj_ofReal]
  simp only [patch,form,map_sub,p.map_normal,map_zero,Function.comp_def,op_fixed]

lemma correction_real (a : MvPolynomial σ ℂ) (h : map conj a = a) :
    (p.correction u d a).im = 0 := by
  rw [← Complex.conj_eq_iff_im,correction,writer_apply, ← map_zero rc, ← eval_conj,
    map_diff,conj_patch,h]

open XP

def entry (v : ℝ) : MvPolynomial (Option σ) ℂ :=
  (v : ℂ) • p.patch (fun i => duo (u i) 0) (duo 0 (-1))

lemma eval_entry (v : ℝ) (a : MvPolynomial (Option σ) ℂ) :
    eval 0 (diff (p.entry u v) a) =
      v • p.correction (fun i => duo (u i) 0) (duo 0 (-1)) a := by
  rw [correction,writer_apply,entry,map_smul,LinearMap.smul_apply,eval_smul]
  rfl

lemma normal_entry {m : ℕ} (mono : p.Monic m) (pos : m ≠ 0) (v : ℝ) :
    NormalSymbol none (duo 0 1) m (-(v : ℂ)) (p.entry u v) := by
  let y : Option σ → ℂ := duo 0 1
  let f := feePart none y
  have h : f (rc (duo 0 (-1))) = -y := by simp [f,feePart]
  have k : rc (duo 0 (-1)) = -y := by simp [y]
  dsimp only [f,y] at h k
  rw [entry,patch,form]
  simp only [show op (σ := Option σ) = dir ∘ rc from rfl, Function.comp_apply]
  constructor
  · rfl
  · rw [map_smul,map_sub,← AlgHom.coe_toRingHom,map_normal,map_normal]
    simp only [map_zero,AlgHom.coe_toRingHom,pushDir_dir,LinearMap.sub_apply,h,
      LinearMap.id_apply]
    rw [k,sub_self,map_zero,sub_self,smul_zero]
  · have g (x : σ → ℝ) : f (rc (duo x 0)) = 0 := by simp [f,feePart]
    dsimp only [f,y] at g
    rw [map_smul,map_sub,← AlgHom.coe_toRingHom,map_normal,map_normal]
    simp only [Function.comp_def,map_zero,AlgHom.coe_toRingHom,pushDir_dir,g,h]
    change (v : ℂ) • (p.normal 0 0 - p.normal 0 (dir (-y))) = _
    rw [mono.normal_empty, mono.normal_empty, map_neg, neg_neg, neg_zero, zero_pow pos, zero_sub,
      smul_neg, neg_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Regalia
