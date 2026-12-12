module

public import OAI.NumberTheory.Transcendence.MixedTate.Joint.Kummer
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Kummer extension calculations
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups
open scoped TensorProduct

/-! ## Class label in k× ⊗ ℚ -/

lemma tatePeriod_mem_logSpace : tatePeriod ∈ logSpace := two_pi_I_mem_logSpace

def logTate : logSpace := ⟨tatePeriod, tatePeriod_mem_logSpace⟩

@[simp]
lemma logTate_val : logTate.val = tatePeriod := rfl

def logExp (z : logSpace) : (↥qbar)ˣ :=
  Units.mk0 ⟨Complex.exp z, z.2⟩ (Subtype.coe_ne_coe.mp (Complex.exp_ne_zero _))

lemma kummerClass_apply (z : logSpace) :
    kummerClass z = 1 ⊗ₜ[ℤ] Additive.ofMul (logExp z) := rfl

lemma logExp_surj : Function.Surjective logExp := by
  intro u
  have he := Complex.exp_log (show (u.val : ℂ) ≠ 0 from Subtype.coe_ne_coe.mpr u.ne_zero)
  exact ⟨⟨_, show Complex.exp _ ∈ qbar from he.symm ▸ u.val.property⟩, Units.ext (Subtype.ext he)⟩

lemma kummerClass_surjective : Function.Surjective kummerClass := by
  intro x
  induction x with
  | add x y hx hy =>
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    exact ⟨_, map_add _ z w⟩
  | tmul q u =>
    obtain ⟨z,hz⟩ := logExp_surj u.toMul
    exact ⟨q • z, by rw [map_smul, kummerClass_apply, hz, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]; rfl⟩

lemma kummerClass_logTate : kummerClass logTate = 0 := by
  have : logExp logTate = 1 := Units.ext (Subtype.ext Complex.exp_two_pi_mul_I)
  rw [kummerClass_apply, this]
  simp

lemma kummerClass_eq_zero (z : logSpace) :
    kummerClass z = 0 ↔ (z : ℂ) ∈ Submodule.span ℚ {tatePeriod} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    let f := TensorProduct.mk ℤ ℚ (Additive (↥qbar)ˣ) 1
    obtain ⟨c,hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ)
      (show f (Additive.ofMul (logExp z)) = f 0 by rw [map_zero]; exact h)
    change c.val • Additive.ofMul (logExp z) = c.val • 0 at hc
    rw [smul_zero] at hc
    have he : Complex.exp ((c.val : ℂ) * z) = 1 := by
      rw [Complex.exp_int_mul]
      have hu : logExp z ^ c.val = 1 := congr_arg Additive.toMul hc
      have ht := congr_arg (fun a => (a.val : ℂ)) hu
      rw [Units.val_zpow_eq_zpow_val] at ht
      exact ht
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
    refine ⟨(c.val : ℚ)⁻¹ * n, ?_⟩
    rw [Rat.smul_def]
    push_cast
    rw [mul_assoc, tatePeriod, ← hn, inv_mul_cancel_left₀]
    exact_mod_cast (nonZeroDivisors.ne_zero c.property)
  · rintro ⟨q,hq⟩
    rw [← show q • logTate = z from Subtype.ext hq,
      map_smul, kummerClass_logTate, smul_zero]

lemma kummerClass_eq (z w : logSpace) :
    kummerClass z = kummerClass w ↔ (z : ℂ) - w ∈ Submodule.span ℚ {tatePeriod} := by
  rw [← sub_eq_zero, ← map_sub, kummerClass_eq_zero]
  rfl

/-! ## Standard Kummer extensions -/

open TMatrix

lemma kummerIn_hom (z : ℂ) : hTate.IsHom (kummer z) kummerIn := by
  rw [← tate_one_toSys, kummer]
  apply isHom_of_period kummerIn
  · rw [isRationalPoint_matrix_iff]
    rintro i ⟨⟩ σ _
    fin_cases i
    · exact map_one σ
    · exact map_zero σ
  · rintro i ⟨⟩ h
    fin_cases i
    · exact False.elim (h rfl)
    · rfl
  · ext i ⟨⟩
    fin_cases i <;> simp [mul_apply, step_P, kummerIn, Fin.sum_univ_two]

lemma kummerOut_hom (z : ℂ) : (kummer z).IsHom (RSys.unit qbar HT) kummerOut := by
  rw [← tate_zero_toSys, kummer]
  apply isHom_of_period kummerOut
  · rw [isRationalPoint_matrix_iff]
    rintro ⟨⟩ i σ _
    fin_cases i
    · exact map_zero σ
    · exact map_one σ
  · rintro ⟨⟩ i h
    fin_cases i
    · rfl
    · exact False.elim (h rfl)
  · ext ⟨⟩ i
    fin_cases i <;> simp [mul_apply, step_P, kummerOut, Fin.sum_univ_two]

lemma kummerIn_zero (v : Unit → ℂ) : (kummerIn *ᵥ v) 0 = v () := by
  simp [mulVec, dotProduct, kummerIn]

lemma kummerIn_one (v : Unit → ℂ) : (kummerIn *ᵥ v) 1 = 0 := by
  simp [mulVec, dotProduct, kummerIn]

lemma kummerOut_apply (v : Fin 2 → ℂ) : (kummerOut *ᵥ v) () = v 1 := by
  simp [mulVec, dotProduct, kummerOut, Fin.sum_univ_two]

lemma kummer_standard (z : ℂ) : KummerExtension (kummer z) kummerIn kummerOut where
  sub := kummerIn_hom z
  proj := kummerOut_hom z
  monic x _ h := funext fun () => by rw [← kummerIn_zero x, h, kummerIn_zero]
  epic v := ⟨fun _ => v (), funext fun _ => kummerOut_apply _⟩
  exact_mid := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact LinearMap.mem_ker.mpr (funext fun _ =>
        (kummerOut_apply _).trans (kummerIn_one v))
    · intro v hv
      refine ⟨fun _ => v 0, funext fun i => ?_⟩
      fin_cases i
      · exact kummerIn_zero (fun _ => v 0)
      · exact (kummerIn_one (fun _ => v 0)).trans
          ((congrFun (LinearMap.mem_ker.mp hv) ()).symm.trans (kummerOut_apply v))

/-! ## Kummer morphisms -/

variable {z w : ℂ} {f : Matrix (Fin 2) (Fin 2) ℂ}

lemma kummer_morphism_tri (h : (kummer z).IsHom (kummer w) f) : f 1 0 = 0 := by
  unfold kummer at h
  exact shiftGE_of_isHom h (show (0:ℤ) - 1 < 0 from by decide)

lemma kummer_morphism_eq (h : (kummer z).IsHom (kummer w) f) :
    tatePeriod * f 0 1 + w * f 1 1 = f 0 0 * z := by
  unfold kummer at h
  have he := congr($((dR_eq_iff ..).mp (dR_of_isHom h)) 0 1)
  simpa [step_P, step_deg, mul_apply, Fin.sum_univ_two, shiftPart_apply] using he

lemma kummer_iso_log (h : (kummer z).IsHom (kummer w) f)
    (hi : Function.Bijective f.mulVec) (hw : w ∈ logSpace) : z ∈ logSpace := by
  have hn : f 0 0 ≠ 0 := by
    intro h0
    have : (Pi.single 0 1 : Fin 2 → ℂ) = 0 := hi.1 (by
      rw [mulVec_zero, mulVec_single_one]
      funext i
      fin_cases i
      · exact h0
      · exact kummer_morphism_tri h)
    simp at this
  obtain ⟨g,hg⟩ := isRationalPoint_matrix_iff_range.mp h.rat
  subst f
  have he := kummer_morphism_eq h
  rw [mul_comm tatePeriod, mul_comm w] at he
  simp only [Matrix.map_apply] at hn he
  apply (logSpace.smul_mem_iff (show g 0 0 ≠ 0 from ne_zero_of_map hn)).mp
  rw [Algebra.smul_def]
  rw [← he, ← Algebra.smul_def, ← Algebra.smul_def]
  exact logSpace.add_mem (logSpace.smul_mem _ tatePeriod_mem_logSpace)
    (logSpace.smul_mem _ hw)

lemma isKummer_iff :
    IsKummer (kummer z) kummerIn kummerOut w ↔
      z - w ∈ Submodule.span ℚ {tatePeriod} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨f,h,-,hi,hp⟩
    have h0 : f 0 0 = 1 := by
      simpa [mul_apply, kummerIn, Fin.sum_univ_two] using congr($hi 0 ())
    have h1 : f 1 1 = 1 := by
      simpa [mul_apply, kummerOut, Fin.sum_univ_two] using congr($hp () 1)
    have he := kummer_morphism_eq h
    rw [h0, h1, mul_one, one_mul] at he
    obtain ⟨q,hq⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h.rat 0 1)
    exact ⟨q, by rw [Algebra.smul_def, hq, mul_comm]; exact eq_sub_of_add_eq he⟩
  · rintro ⟨q,hq⟩
    rw [Rat.smul_def, mul_comm] at hq
    let f : Matrix (Fin 2) (Fin 2) ℂ := !![1, q; 0, 1]
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · unfold kummer
      apply isHom_of_period 1
      · rw [isRationalPoint_matrix_iff]
        rintro i j σ _
        change σ (f i j) = f i j
        fin_cases i <;> fin_cases j <;> simp [f]
      · exact ShiftHomog.one
      · rw [one_mul, step_P, step_P]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [f, mul_apply, Fin.sum_univ_two, hq]
    · have hu : IsUnit f := by
        rw [isUnit_iff_isUnit_det]
        simp [f]
      exact ⟨mulVec_injective_iff_isUnit.mpr hu, mulVec_surjective_iff_isUnit.mpr hu⟩
    · ext i ⟨⟩
      fin_cases i <;> simp [mul_apply, f, Fin.sum_univ_two, kummerIn]
    · ext ⟨⟩ i
      fin_cases i <;> simp [mul_apply, f, Fin.sum_univ_two, kummerOut]

lemma kummer_iso_iff (z w : logSpace) :
    IsKummer (kummer z) kummerIn kummerOut w ↔ kummerClass z = kummerClass w := by
  rw [isKummer_iff, kummerClass_eq]

/-! ## Baer diagram -/

private lemma row_subquotient {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    {X : HSys a} {Y : HSys b} {Z : HSys c} {f g}
    (hf : X.IsHom Y f) (hg : X.IsHom Z g)
    (hi : Function.Injective (fromRows f g).mulVec) :
    X.Subquotient (Y.sum Z) := by
  refine ⟨.of a, X, fromRows f g, 1, ⟨?_, ?_, ?_⟩, hi, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [isRationalPoint_matrix_iff]
    rintro (i|i) j
    · exact isRationalPoint_matrix_iff.mp hf.rat i j
    · exact isRationalPoint_matrix_iff.mp hg.rat i j
  · change IsRationalPoint qbar (X.dR (Y.sum Z) (fromRows f g))
    rw [RSys.dR, RSys.sum_P, glSum_val, fromBlocks_mul_fromRows, Matrix.zero_mul,
      Matrix.zero_mul, add_zero, zero_add, fromRows_mul, isRationalPoint_matrix_iff]
    rintro (i|i) j
    · exact isRationalPoint_matrix_iff.mp hf.rat_dR i j
    · exact isRationalPoint_matrix_iff.mp hg.rat_dR i j
  · intro t
    change fromRows f g * (X.T t).val = ((Y.sum Z).T t).val * fromRows f g
    rw [fromRows_mul, RSys.sum_T, glSum_val, fromBlocks_mul_fromRows, Matrix.zero_mul,
      Matrix.zero_mul, add_zero, zero_add, hf.comm, hg.comm]
  · exact isRationalPoint_one (X := Matrix a a ℂ)
  · change IsRationalPoint qbar (X.dR X 1)
    rw [RSys.dR, Matrix.mul_one, Units.mul_inv]
    exact isRationalPoint_one
  · exact fun _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  · exact fun v => ⟨v, one_mulVec v⟩

private lemma baer_injective :
    Function.Injective (fromRows (baerMap 1 0) (baerMap 0 1)).mulVec := by
  intro v w h
  rw [fromRows_mulVec, fromRows_mulVec] at h
  have h0 := congrFun h (.inl 0)
  have h1 := congrFun h (.inr 0)
  have h2 := congrFun h (.inl 1)
  simp [baerMap, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

set_option backward.isDefEq.respectTransparency false in
lemma kummer_baer (z w : ℂ) :
    ∃ Y : HSys (Fin 3), Y.Subquotient ((kummer z).sum (kummer w)) ∧
      ∀ r s : ℚ, Y.IsHom (kummer (r • z + s • w)) (baerMap r s) := by
  let p : TMatrix (Fin 3) :=
    ofMatrix ![1,1,0] !![tatePeriod, 0, z; 0, tatePeriod, w; 0, 0, 1] (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp)
  have h (r s : ℚ) : p.toSys.IsHom (kummer (r • z + s • w)) (baerMap r s) := by
    apply isHom_of_period (baerMap r s)
    · rw [isRationalPoint_matrix_iff]
      intro i j σ _
      change σ (baerMap _ _ i j) = baerMap _ _ i j
      fin_cases i <;> fin_cases j <;> simp [baerMap]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [p, step_deg, baerMap]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p, baerMap, mul_apply, step_P, Rat.smul_def, Fin.sum_univ_succ, mul_comm]
  exact ⟨p.toSys, row_subquotient (by simpa using h 1 0)
    (by simpa using h 0 1) baer_injective, h⟩

end OAI.NumberTheory.Transcendence.MixedTate
