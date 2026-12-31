module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Switch
public import OAI.NumberTheory.Langlands.RowsFrame
public import Mathlib.NumberTheory.NumberField.House
public import OAI.NumberTheory.Langlands.RegisterStripe

/-! Row and column vectors in the padded array. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
open ArithmeticGeometry.Langlands.Word _root_.NumberField Vertical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
namespace ArrayPair

open LinearAlgebra.Langlands

variable (A : ArrayPair F E)

def Mild (z : E) : Prop := ∀ q, ‖algebraMap E (A.s q).K z‖ ≤ 1

def wet (n : ℕ) (z : E) : A.Γ n := fun q => red _ (algebraMap E (A.s q).K z)

def fill (n : ℕ) (f : ∀ q, (A.s q).V n) (j : A.I) : A.Γ n :=
  fun q => Function.extend (A.seat q) (f q) 0 j

def row (n : ℕ) (g : AbsGal F) : A.I → A.Γ n :=
  A.fill n fun q => redVec _ ((A.s q).R.row g)

def col (n : ℕ) (g : AbsGal F) : A.I → A.Γ n :=
  A.fill n fun q => redVec _ ((A.s q).R.col g)

lemma fill_eq {n : ℕ} (f : ∀ q, (A.s q).V n) (q) (j) :
    A.fill n f (A.seat q j) q = f q j :=
  (A.seat q).injective.extend_apply _ _ _

lemma fill_miss {n : ℕ} (f : ∀ q, (A.s q).V n) {q j} (h : j ∉ Set.range (A.seat q)) :
    A.fill n f j q = 0 := by
  classical
  simp [fill, Function.extend, show ¬∃ i, A.seat q i = j from h]

lemma dot_fill {n} (f : ∀ q, (A.s q).V n) (x : A.I → A.Γ n) (q) :
    (A.fill n f ⬝ᵥ x) q = f q ⬝ᵥ fun j => x (A.seat q j) q := by
  rw [dotProduct, Finset.sum_apply]
  symm
  apply Fintype.sum_of_injective _ (A.seat q).injective
  · intro i hi; rw [Pi.mul_apply, A.fill_miss _ hi, zero_mul]
  · intro i; rw [Pi.mul_apply, A.fill_eq]

lemma dot_fills {n} (f f' : ∀ q, (A.s q).V n) (q) :
    (A.fill n f ⬝ᵥ A.fill n f') q = f q ⬝ᵥ f' q := by simp [dot_fill, fill_eq]

lemma primitive_fill {n} {f : ∀ q, (A.s q).V n} (h : ∀ q, PrimitiveVec (f q)) :
    PrimitiveVec (A.fill n f) := by
  choose g hg using h
  refine ⟨A.fill n g, funext fun q => ?_⟩
  rw [dot_fills, hg, Pi.one_apply]

lemma primitive_row (n : ℕ) (g : AbsGal F) : PrimitiveVec (A.row n g) :=
  A.primitive_fill fun q => (A.s q).R.primitive_row _ g

lemma primitive_col (n : ℕ) (g : AbsGal F) : PrimitiveVec (A.col n g) :=
  A.primitive_fill fun q => (A.s q).R.primitive_col _ g

lemma Congr.get {A} {n g g'} (h : ArrayPair.Congr (F := F) (E := E) A n g g') (q) :
    (A.s q).R.Congr n g g' := by cases q; exact h.1; exact h.2

lemma row_eq {n g g'} (h : A.Congr n g g') : A.row n g = A.row n g' :=
  congrArg (A.fill n) (funext fun q => ((h.get q).mono ((A.s q).prec_le _)).row)

lemma wheel_dot (h : A.Fits) {n} (a g : AbsGal F) (x : A.Box n) (u : Unit) :
    A.row n g ⬝ᵥ (A.wheel h n a x u) = A.row n (a*g) ⬝ᵥ x u := by
  funext q
  rw [row, row, dot_fill, dot_fill]
  change _ ⬝ᵥ A.out q (A.wheel h n a x) = _ ⬝ᵥ A.out q x
  rw [out_wheel, Rows.dot_roll]

lemma dot {n} (g t : AbsGal F) (q) :
    (A.row n g ⬝ᵥ A.col n t) q = red _ ((A.s q).R.coeff (g*t⁻¹)) := by
  rw [row, col, dot_fills, Rows.dot_red]

end ArrayPair

namespace Record

open ArithmeticGeometry.Langlands
open Real
variable {A : ArrayPair F E} (R : Record A)

lemma match_link {i y g t}
    (h : (A.board R.T).Linked R.c (R.n i) R.sample y t g) :
    ∃ z, A.row (R.n i) g ⬝ᵥ A.col (R.n i) t = A.wet (R.n i) z ∧ A.Mild z ∧
      Clears z (R.C * exp (R.β * R.c) * exp (R.β * y)) := by
  obtain ⟨v,hv,_,hy,σ,hσ,ha⟩ := h
  change |log v.q - y| ≤ R.c at hy
  change IsConj v.aFrob σ at hσ
  change A.Congr _ _ _ at ha
  obtain ⟨z,hl,hr,hz⟩ := (show Hit _ _ _ _ _ from hv).sample
  have e (q) : algebraMap E (A.s q).K z = (A.s q).R.coeff v.aFrob := by
    cases q; exact hl; exact hr
  refine ⟨z, ?_, fun q => by rw [e]; exact (A.s q).R.norm_coeff_le _, hz.mono ?_⟩
  · funext q
    rw [A.dot, ((ha.get q).mono ((A.s q).prec_le _)).coeff]
    obtain ⟨u,rfl⟩ := isConj_iff.mp hσ
    rw [Rows.coeff_comm, ← mul_assoc, inv_mul_cancel, one_mul, ← e]
    rfl
  · rw [mul_assoc, ← exp_add, ← mul_add,
      rpow_def_of_pos (by have := v.one_lt_q; positivity), mul_comm _ R.β]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (log v.q-y)]) R.β_nonneg))
      R.C_pos.le

private lemma basis_reindex {q} {f : (A.s q).ι → (A.s q).ι → (A.s q).K}
    (hf : ApproxBasis f R.k) (e : A.I ≃ (A.s q).ι) :
    ApproxBasis (fun j => f (e j) ∘ e) R.k := by
  classical
  have hn (v : (A.s q).ι → (A.s q).K) : ‖v ∘ e‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v (e i)
  refine ⟨fun j => (hn _).trans (hf.norm_le _), fun i => ?_⟩
  obtain ⟨v,hv,h⟩ := hf.dual (e i)
  refine ⟨_, (hn v).trans hv, fun j => ?_⟩
  change (∑ a, f (e j) (e a) * v (e a)) = _
  rw [e.sum_comp (fun a => f (e j) a * v a), ← dotProduct, h]
  simp

abbrev Slot (i) := (R.scene i).I

def mark (g : AbsGal F) (i : ℕ) (a : R.Slot i) := g * (R.scene i).t a

def xvec (g : AbsGal F) (i : ℕ) (a : R.Slot i) :=
  A.col (R.n i) (R.mark g i a)

def yvec (g : AbsGal F) (i : ℕ) (a : R.Slot i) :=
  A.row (R.n i) (R.mark g i a)

lemma coarse (q : Bool) (g : AbsGal F) (i : ℕ) (a : R.Slot i) :
    (A.s q).R.Congr (R.k + 1) (R.mark g i a) g := by
  have h : A.Congr (R.k + 1) ((R.scene i).t a) 1 := (R.scene i).coarse _
  simpa [mark] using (h.get q).mul_left g

private lemma framed {q} (v : ∀ _ : A.I, ∀ i, R.Slot i → A.I → (A.s q).Tape (R.n i))
    (f : (A.s q).ι → (A.s q).ι → (A.s q).K) (hf : ApproxBasis f R.k)
    (h : A.Full q)
    (hv : ∀ j i a, ∃ w : (A.s q).ι → (A.s q).K,
      (∀ b, v j i a (A.seat q b) = red _ (w b)) ∧
      dist w (f ((A.order h).symm j)) ≤
        (((resChar (A.s q).K).val : ℝ) ^ (R.k + 1))⁻¹) :
    R.S.Framed (fun _ => Unit) v := by
  let e := (A.order h).symm
  refine ⟨fun _ => R.k, ?_, .of_forall fun i => ⟨_, R.basis_reindex hf e, fun j a => ?_⟩⟩
  · simpa [R.rate] using R.slow.mul_const (R.k : ℝ)
  obtain ⟨w,hw,hd⟩ := hv j i a
  refine ⟨w ∘ e, ?_, le_trans ?_ hd⟩
  · funext k
    obtain ⟨b,rfl⟩ := e.symm.surjective k
    rw [redVec_apply, Function.comp_apply, Equiv.apply_symm_apply, ← hw]
    rfl
  · exact (dist_pi_le_iff dist_nonneg).mpr fun k => dist_le_pi_dist w _ (e k)

end Record

namespace ArrayPair
variable (A : ArrayPair F E)

def xkey {q} (h : A.Full q) (j : A.I) :=
  ((A.s q).R.frame ((A.order h).symm j))⁻¹

def ykey {q} (h : A.Full q) (g : AbsGal F) (j : A.I) :=
  g * (A.s q).R.frame ((A.order h).symm j)

end ArrayPair

namespace Record
variable {A : ArrayPair F E} (R : Record A) {q} (h : A.Full q)

lemma x_framed :
    R.S.Framed (fun _ => Unit) (fun j i a k => R.xvec (A.xkey h j) i a k q) :=
  R.framed _ _ (R.prep q) h fun j i a =>
    ⟨_, by intro b; rw [xvec, ArrayPair.col, A.fill_eq]; rfl,
      (R.coarse q (A.xkey h j) i a).col_dist⟩

lemma y_framed (g : AbsGal F) :
    R.S.Framed (fun _ => Unit) (fun j i a k => R.yvec (A.ykey h g j) i a k q) :=
  R.framed _ _ ((A.s q).R.row_frame_left g R.k) h fun j i a =>
    ⟨_, by intro b; rw [yvec, ArrayPair.row, A.fill_eq]; rfl,
      (R.coarse q (A.ykey h g j) i a).row_dist⟩

end Record
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
