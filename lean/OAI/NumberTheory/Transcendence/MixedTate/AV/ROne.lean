module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RSpec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.UVE

/-! One-motive comparison: existence, uniqueness, and formulas. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.OneMotive

open AGp Matrix Module Groups
open scoped TensorProduct

variable {M : OneMotive qbar} {n : Type}

namespace Frame

variable (f : M.Frame n) [Fintype n]

lemma vec_isBaseChange : IsBaseChange ℂ f.vec := by
  let g := f.B.toLinearMap.restrictScalars ℤ ∘ₗ TensorProduct.mk _ _ _ 1
  have h : IsBaseChange ℚ g := .of_equiv f.B (fun _ => rfl)
  let d := LinearMap.piMap (fun _ : n => Algebra.linearMap ℚ ℂ)
  have hd : IsBaseChange ℂ d := IsBaseChange.pi _ (fun _ : n => IsBaseChange.linearMap ℚ ℂ)
  have eq : f.vec = d.restrictScalars ℤ ∘ₗ g := by
    ext x i
    rfl
  rw [eq]
  exact h.comp hd

omit [Fintype n] in
@[simp] lemma star_vec (x : M.Lattice) : star (f.vec x) = f.vec x := by ext; simp [vec_apply]

variable [DecidableEq n]

lemma period_rat (v : n → ℚ) :
    f.period (fun i => (v i : ℂ)) = M.periodQ (f.B.symm v) := by
  conv_lhs =>
    rw [← (Pi.basisFun ℂ n).sum_repr (fun i => (v i : ℂ)), map_sum]
  simp only [period, Pi.basisFun_repr, Rat.cast_smul_eq_qsmul]
  conv_rhs => rw [← (Pi.basisFun ℚ n).sum_repr v]
  simp

@[simp] lemma period_vec (x : M.Lattice) : f.period (f.vec x) = x.log := by
  simpa using! f.period_rat (f.B (1 ⊗ₜ x))

variable [ExpTheory]

variable {f} in
lemma Model.lift {X : HSys n} (h : f.Model X) (x : M.Lattice) :
    f.dr (X.P.val *ᵥ f.vec x) = f.E.lift qbarPt x :=
  f.E.eq_lift x _ (by rw [h.proj, period_vec]) (h.exp x)

lemma model_iff {X : HSys n} :
    f.Model X ↔ X.T = hodgeAction f.W f.F ∧
      ∀ x : M.Lattice, f.dr (X.P.val *ᵥ f.vec x) = f.E.lift qbarPt x := by
  refine ⟨fun h => ⟨h.action, h.lift⟩, ?_⟩
  rintro ⟨hact, hlift⟩
  refine ⟨hact, fun v => ?_, fun x => by rw [hlift, VecExt.exp_lift]⟩
  induction v using f.vec_isBaseChange.inductionOn with
  | tmul => rw [hlift, VecExt.d_lift, period_vec]
  | smul => simp [mulVec_smul, *]
  | add => simp [mulVec_add, *]

variable {f} in
lemma Model.eq {X Y : HSys n} (h : f.Model X) (h' : f.Model Y) : X = Y := by
  apply RSys.ext _ (h.action.trans h'.action.symm)
  refine Units.ext (mulVec_injective (funext fun v => ?_))
  induction v using f.vec_isBaseChange.inductionOn with
  | tmul => apply f.dr.injective; rw [h.lift, h'.lift]
  | smul => simp [mulVec_smul, *]
  | add => simp [mulVec_add, *]

variable [UVETheory]

lemma existsUnique_model : ∃! X, f.Model X := by
  apply existsUnique_of_exists_of_unique _ (fun _ _ => Model.eq)
  have h := (f.univ.balanced qbarPt).isBaseChange
  let e := (f.vec_isBaseChange.equiv.symm.trans h.equiv).trans f.dr.symm
  obtain ⟨p,hp⟩ := (GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (n → ℂ))).surjective e
  have hp' : ∀ v, p.val *ᵥ v = e v := DFunLike.congr_fun hp
  refine ⟨⟨p, hodgeAction f.W f.F⟩, f.model_iff.mpr ⟨rfl, fun x => ?_⟩⟩
  dsimp only
  rw [hp']
  simp only [e, LinearEquiv.trans_apply, IsBaseChange.equiv_symm_apply, IsBaseChange.equiv_tmul,
    one_smul, LinearEquiv.apply_symm_apply]

end Frame

variable [ExpTheory]

lemma finrank_betti (M : OneMotive qbar) : finrank ℚ M.Betti = M.rank := by
  unfold Betti
  rw [finrank_baseChange, finrank_lat]

variable [UVETheory] [Fintype n]

lemma VecExt.Universal.exists_basis {E : M.VecExt} (h : E.Universal)
    (B : M.Betti ≃ₗ[ℚ] (n → ℚ)) :
    Nonempty (Basis n qbar E.total.ratLie) := by
  refine ⟨Basis.ofEquivFun (LinearEquiv.ofFinrankEq _ _ ?_)⟩
  rw [show finrank qbar E.total.ratLie = M.rank from h.dim qbarPt,
    ← finrank_betti, B.finrank_eq, finrank_pi, finrank_pi]

lemma frame_nonempty (hn : Fintype.card n = finrank ℚ M.Betti) :
    Nonempty (M.Frame n) := by
  let b : M.Betti ≃ₗ[ℚ] (n → ℚ) := .ofFinrankEq _ _ (by rw [finrank_pi, hn])
  obtain ⟨E,h⟩ := M.exists_universal qbarPt
  exact ⟨⟨E,h,b,(h.exists_basis b).some⟩⟩

end OAI.NumberTheory.Transcendence.OneMotive
