module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify
public import OAI.Analysis.MatrixNorm.InversePair

/-!
# Label and wire laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

open Matrix
open OAI.Analysis.MatrixNorm (InversePair)

theorem RealifyLaw.of_prerequisites : RealifyLaw where
  det_realify := realify_det

namespace LabelAux
variable [ActLaw]
   [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma continuousAt_label (p : Matrix ι ι ℂ × ComplexState A t ι) (h : p.1.det ≠ 0) :
    ContinuousAt (Function.uncurry label) p := by
  let f (q : Matrix ι ι ℂ × ComplexState A t ι) := (realify q.1, q.2)
  have e : Function.uncurry label = (Function.uncurry act) ∘ f :=
    funext fun _ => rfl
  rw [e]
  exact (continuousAt_act (f p) (realify_det_ne h)).comp
    (((continuous_realify.comp continuous_fst).prodMk continuous_snd).continuousAt)

end LabelAux

theorem LabelLaw.of_prerequisites [ActLaw] : LabelLaw where
  label_one x := by rw [label, realify_one, act_one]
  label_mul hg hh x := by
    rw [label, realify_mul, act_mul (realify_det_ne hg) (realify_det_ne hh)]; rfl
  isometry_label hg := isometry_act (realify_det_ne hg)
  wMap_label hg := wMap_act (realify_det_ne hg)
  continuousAt_label := LabelAux.continuousAt_label
  localized_label hx _ hg := localized_act hx (realify_det_ne hg)
  length_label hx _ hg := by
    rw [label, length_act hx (realify_det_ne hg), realify_det, Real.norm_of_nonneg (sq_nonneg _),
      Real.log_pow]
    push_cast
    ring
  label_perm e x := by
    rw [label, realify_submatrix, realify_one]
    exact act_perm (e.prodCongr (Equiv.refl _)) x
  label_positive_scalar s x := by rw [label, realify_smul_real, realify_one, act_positive_scalar]

lemma LabelAux.real_pile {ι κ : Type} [DecidableEq κ] (g : κ → Matrix ι ι ℂ) :
    realify ((blockDiagonal g).submatrix Prod.swap Prod.swap) =
      Matrix.reindex (Equiv.prodAssoc κ ι Bool).symm (Equiv.prodAssoc κ ι Bool).symm
        ((blockDiagonal (fun i => realify (g i))).submatrix Prod.swap Prod.swap) := by
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩
  by_cases h : i = j
  · subst j; simp [realify]
  · cases a <;> cases b <;> simp [realify, blockDiagonal_apply, h]

theorem LabelBlockLaw.of_prerequisites [ActBlockLaw] : LabelBlockLaw where
  label_creindex hg e x := by
    rw [label, realify_reindex, creindex, act_reindex (realify_det_ne hg)]
    rfl
  label_ctensor hg hh x y := by
    rw [label, realify_fromBlocks, realify_zero, realify_zero, ctensor, act_reindex,
      act_tensor (realify_det_ne hg) (realify_det_ne hh)]
    · rfl
    rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero (realify_det_ne hg) (realify_det_ne hh)
  label_cpile hg x := by
    have hr i := realify_det_ne (hg i)
    rw [label, LabelAux.real_pile, cpile, act_reindex, act_pile hr]
    · rfl
    rw [← Equiv.coe_prodComm, det_submatrix_equiv_self, det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hr i

lemma LabelAux.bound {ι : Type} {g : Matrix ι ι ℂ} {r : ℝ}
    (h : ∀ i j, ‖g i j‖ ≤ r) : ∀ i j, ‖realify g i j‖ ≤ r := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  refine le_trans ?_ (h i j)
  cases a <;> cases b <;> simp [realify, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

lemma Moderate.toReal {ι : Type} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℂ} {K : ℝ}
    (h : Moderate K g) : Moderate K (realify g) :=
  ⟨realify_det_ne h.1, LabelAux.bound h.2.1,
    by rw [← realify_inv]; exact LabelAux.bound h.2.2⟩

theorem LabelModerateLaw.of_prerequisites [ModerateLaw] : LabelModerateLaw where
  label_close := by
    intro _ ι _ _ w a K
    obtain ⟨b,h⟩ := act_close (ι := ι × Bool) w a K
    exact ⟨b, fun hw _ _ hx _ hg => h hw hx hg.toReal⟩

theorem ContragredientLaw.of_prerequisites : ContragredientLaw where
  wire_eq_label x g := by
    rw [wire]
    congr <;> exact Subsingleton.elim ..

namespace WireAux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℂ}

lemma det_ne (hg : g.det ≠ 0) : g⁻¹ᵀ.det ≠ 0 := by simp [hg]

lemma moderate {K : ℝ} (hg : Moderate K g) : Moderate K g⁻¹ᵀ :=
  ⟨det_ne hg.1, fun i j => hg.2.2 j i, by
    rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ hg.1.isUnit]
    exact fun i j => hg.2.1 j i⟩

lemma perm (e : Equiv.Perm ι) :
    let p := (1 : Matrix ι ι ℂ).submatrix e.symm id
    p⁻¹ᵀ = p := by
  rw [← Equiv.coe_refl]
  dsimp only
  rw [(OAI.Analysis.MatrixNorm.InversePair.one.submatrix _ _).inv_eq, transpose_submatrix, transpose_one]

lemma scalar (s : ℝ) :
    ((Real.exp s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ᵀ =
      (Real.exp (-s) : ℂ) • 1 := by
  have h : (Real.exp s : ℂ) * Real.exp (-s) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [(OAI.Analysis.MatrixNorm.InversePair.one.smul h).inv_eq, transpose_smul, transpose_one]

lemma continuousAt_dual (h : g.det ≠ 0) :
    ContinuousAt (fun g => g⁻¹ᵀ) g := by
  have ct : Continuous (transpose : Matrix ι ι ℂ → _) := by fun_prop
  exact ct.continuousAt.comp (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h))

variable [ContragredientLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma wire_fun (g : Matrix ι ι ℂ) :
    wire g = (label g⁻¹ᵀ : ComplexState A t ι → _) := funext fun x => wire_eq_label x g

variable [LabelLaw]

lemma continuousAt_wire (p : Matrix ι ι ℂ × ComplexState A t ι) (h : p.1.det ≠ 0) :
    ContinuousAt (Function.uncurry wire) p := by
  let f (q : Matrix ι ι ℂ × ComplexState A t ι) := (q.1⁻¹ᵀ, q.2)
  have e : Function.uncurry wire = (Function.uncurry label) ∘ f :=
    funext fun _ => wire_eq_label _ _
  rw [e]
  exact (continuousAt_label (f p) (det_ne h)).comp
    (((continuousAt_dual h).comp continuousAt_fst).prodMk_nhds continuousAt_snd)

end WireAux

theorem WireLaw.of_prerequisites [ContragredientLaw] [LabelLaw] : WireLaw where
  wire_one x := by rw [wire_eq_label, inv_one, transpose_one, label_one]
  wire_mul hg hh x := by
    rw [wire_eq_label, wire_eq_label, wire_eq_label, Matrix.mul_inv_rev, transpose_mul,
      label_mul (WireAux.det_ne hg) (WireAux.det_ne hh)]
  isometry_wire hg := by rw [WireAux.wire_fun]; exact isometry_label (WireAux.det_ne hg)
  wMap_wire hg := by rw [WireAux.wire_fun]; exact wMap_label (WireAux.det_ne hg)
  continuousAt_wire p h := WireAux.continuousAt_wire p h
  localized_wire hx _ hg := by rw [wire_eq_label]; exact localized_label hx (WireAux.det_ne hg)
  length_wire hx _ hg := by
    rw [wire_eq_label, length_label hx (WireAux.det_ne hg), det_transpose, det_nonsing_inv,
      Ring.inverse_eq_inv', norm_inv, Real.log_inv, mul_neg, sub_neg_eq_add]
  wire_perm e x := by rw [wire_eq_label, WireAux.perm, label_perm]
  wire_positive_scalar s x := by rw [wire_eq_label, WireAux.scalar, label_positive_scalar]

theorem WireBlockLaw.of_prerequisites [ContragredientLaw] [LabelBlockLaw] : WireBlockLaw where
  wire_creindex hg e x := by
    rw [wire_eq_label, wire_eq_label, ((OAI.Analysis.MatrixNorm.InversePair.of_det hg.isUnit).reindex _ _).inv_eq,
      transpose_reindex, label_creindex (WireAux.det_ne hg)]
  wire_ctensor hg hh x y := by
    rw [wire_eq_label, wire_eq_label, wire_eq_label,
      ((OAI.Analysis.MatrixNorm.InversePair.of_det hg.isUnit).fromBlocks (OAI.Analysis.MatrixNorm.InversePair.of_det hh.isUnit)).inv_eq,
      fromBlocks_transpose, transpose_zero, transpose_zero,
      label_ctensor (WireAux.det_ne hg) (WireAux.det_ne hh)]
  wire_cpile hg x := by
    have h := OAI.Analysis.MatrixNorm.InversePair.blockDiagonal (fun i => OAI.Analysis.MatrixNorm.InversePair.of_det (hg i).isUnit)
    rw [wire_eq_label, ← Equiv.coe_prodComm, (h.submatrix _ _).inv_eq,
      transpose_submatrix, blockDiagonal_transpose, Equiv.coe_prodComm,
      label_cpile (fun i => WireAux.det_ne (hg i))]
    exact congrArg cpile (funext fun _ => (wire_eq_label ..).symm)

theorem WireModerateLaw.of_prerequisites [ContragredientLaw] [LabelModerateLaw] :
    WireModerateLaw where
  wire_close := by
    intro _ ι _ _ w a K
    obtain ⟨b,h⟩ := label_close (ι := ι) w a K
    exact ⟨b, fun hw _ _ hx _ hg => by rw [wire_eq_label]; exact h hw hx (WireAux.moderate hg)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
