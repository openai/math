module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RDR

/-! Betti space of a negative motive. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.OneMotive

open AGp Matrix Groups
open scoped TensorProduct

variable (M : OneMotive qbar) [Subsingleton M.Y]

abbrev latticeIncl : M.G.lattice qbarPt ≃ₗ[ℤ] M.Lattice :=
  Lambda.inclEquiv ..

/-- Betti space in terms of absolute lattice. -/
def bettiLattice : M.Betti ≃ₗ[ℚ] M.G.latticeQ qbarPt :=
  (M.latticeIncl.symm.baseChange ℤ ℚ _ _).trans (M.G.incQ_baseChange qbarPt).equiv

@[simp] lemma bettiLattice_incl (x : M.G.lattice qbarPt) :
    M.bettiLattice (1 ⊗ₜ Lambda.incl _ _ _ x) = M.G.incQ qbarPt x := by
  change M.bettiLattice (1 ⊗ₜ M.latticeIncl x) = _
  rw [bettiLattice, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply, IsBaseChange.equiv_tmul, one_smul]

lemma bettiLattice_val (x : M.Betti) :
    (M.bettiLattice x).val = M.periodQ x := by
  induction x using (TensorProduct.isBaseChange ℤ M.Lattice ℚ).inductionOn with
  | add => simp [*]
  | smul => simp [*]
  | tmul x =>
    obtain ⟨x,rfl⟩ := M.latticeIncl.surjective x
    simp [latticeIncl]

namespace Frame

variable {M} {n : Type} [Fintype n] (f : M.Frame n)

/-- Betti coordinates yield a rational marking of periods. -/
def latticeQ : (n → ℚ) ≃ₗ[ℚ] M.G.latticeQ qbarPt :=
  f.B.symm.trans M.bettiLattice

lemma W_neg_one_eq_top : f.W (-1) = ⊤ := by
  apply top_unique
  intro v hv
  clear hv
  induction v using f.vec_isBaseChange.inductionOn with
  | tmul x =>
    obtain ⟨x,rfl⟩ := M.latticeIncl.surjective x
    exact f.vec_incl_mem x
  | add _ _ h h' => exact add_mem h h'
  | smul _ _ h => exact Submodule.smul_mem _ _ h

variable [DecidableEq n]

@[simp] lemma latticeQ_val (v : n → ℚ) :
    (f.latticeQ v).val = f.period (fun i => (v i : ℂ)) := by
  rw [latticeQ, LinearEquiv.trans_apply, bettiLattice_val, period_rat]

variable [ExpTheory] {X : HSys n}

lemma Model.liftQ {f : M.Frame n} (h : f.Model X) (v : n → ℚ) :
    f.dr (X.P.val *ᵥ fun i => (v i : ℂ)) =
      (f.E.toVecExt.liftQ qbarPt (f.latticeQ v)).val := by
  obtain ⟨x,rfl⟩ := f.B.surjective v
  rw [latticeQ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  let b := LinearMap.piMap (fun _ : n => Algebra.linearMap ℚ ℂ)
  change f.dr (X.P.val *ᵥ b (f.B x)) = _
  induction x using (TensorProduct.isBaseChange ℤ M.Lattice ℚ).inductionOn with
  | add => simp [mulVec_add, *]
  | smul => simp [mulVec_smul, map_rat_smul, *]
  | tmul x =>
    obtain ⟨x,rfl⟩ := M.latticeIncl.surjective x
    change f.dr (_ *ᵥ f.vec (Lambda.incl _ _ _ x)) = _
    rw [h.lift]
    simp [latticeIncl]

lemma Model.memQ {f : M.Frame n} (h : f.Model X) (v : n → ℚ) :
    f.dr (X.P.val *ᵥ fun i => (v i : ℂ)) ∈ f.E.total.latticeQ qbarPt := by
  rw [h.liftQ]
  exact Subtype.property _

lemma model_of_mem (hact : X.T = hodgeAction f.W f.F)
    (hp : ∀ v, f.E.p.d qbarPt (f.dr (X.P.val *ᵥ v)) = f.period v)
    (hm : ∀ v : n → ℚ, f.dr (X.P.val *ᵥ fun i => (v i : ℂ)) ∈ f.E.total.latticeQ qbarPt) :
    f.Model X := by
  refine f.model_iff.mpr ⟨hact, fun x => ?_⟩
  obtain ⟨x,rfl⟩ := M.latticeIncl.surjective x
  let z := f.dr (X.P.val *ᵥ f.vec (M.latticeIncl x))
  let z' : f.E.total.latticeQ qbarPt := ⟨z, hm (f.B _)⟩
  have hz : f.E.p.dQ qbarPt z' = M.G.incQ qbarPt x := by
    apply Subtype.ext
    change f.E.p.d qbarPt (f.dr _) = _
    rw [hp, period_vec]
    rfl
  have hz' := f.E.toVecExt.liftQ_dQ z'
  rw [hz, AGp.VecExt.liftQ_incQ] at hz'
  rw [show M.latticeIncl x = Lambda.incl _ _ _ x from rfl, VecExt.lift_incl]
  exact congrArg Subtype.val hz'.symm

end Frame

end OAI.NumberTheory.Transcendence.OneMotive
