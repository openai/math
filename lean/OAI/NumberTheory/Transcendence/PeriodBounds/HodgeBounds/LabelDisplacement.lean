module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearDisplacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IdealAlignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts

/-!
# Label displacement of wire mallets

ScalarFaces for *Arithmetic estimates* H/K. Uses complex label conventions from
PeriodBounds.FullBand.BandProducts and PeriodBounds.DigitWindows.MatrixGates. Cf. also LocalEstimates.BlockMatrices.Wire
for sum-index matrix action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open Matrix ArithmeticLayout OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit] {A : Arena} {t : Therm}

/-- Pack after restriction = restrict after complex tensor. -/
lemma restrict_zip [A.FlagInterpolation] [A.Fold] [StateSpace.TensorFacts] {I J : Type} [Finite I] [Finite J]
    (K : Region) (x : ComplexState A t I) (y : ComplexState A t J) :
    (x.ctensor y).restrict (K.all _) = run (K.sumCLabels I J).symm.toEquiv
      (x.restrict (K.all _) ⊠ y.restrict (K.all _)) := by
  rw [StateSpace.ctensor, StateSpace.restrict_reindex, StateSpace.restrict_tensor, DigitBand.stitch, ← run_seq]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I]

def shearBlockGL (hot : Bool) (M : Matrix I I ℤ) : GL (I ⊕ I) ℤ where
  val := shearBlock hot M
  inv := shearBlock hot (-M)
  val_inv := by rw [← shearBlock_add, add_neg_cancel, shearBlock_zero]
  inv_val := by rw [← shearBlock_add, neg_add_cancel, shearBlock_zero]

lemma zip_shearBlock (K : Region) (hot : Bool) (M : Matrix I I ℤ)
    (z : DigitWindows.CTag (I ⊕ I) K) :
    K.sumCLabels I I (DigitWindows.ccontra (Word K) (shearBlockGL hot M) z) =
      duet hot (tip (W := Word K) hot M) (K.sumCLabels I I z) := by
  erw [ccontra_tip, duet_apply]
  have left (b : Bool) (i : I) :
      mv (shearBlock hot (-M))ᵀ (fun j => z (j,b)) (.inl i) =
        if hot then z (.inl i,b) - mv M (fun j => z (.inr j,b)) i else z (.inl i,b) := by
    cases hot <;> simp [shearBlock,mv_apply,Fintype.sum_sum_type,one_apply,sub_eq_add_neg]
  have right (b : Bool) (i : I) :
      mv (shearBlock hot (-M))ᵀ (fun j => z (j,b)) (.inr i) =
        if hot then z (.inr i,b) else z (.inr i,b) - mv Mᵀ (fun j => z (.inl j,b)) i := by
    cases hot <;> simp [shearBlock,mv_apply,Fintype.sum_sum_type,one_apply,
      sub_eq_add_neg,add_comm]
  apply Prod.ext <;> funext ⟨i,b⟩
  · cases hot <;> exact left b i
  · cases hot <;> exact right b i

lemma duet_distance [A.FlagInterpolation] [A.Fold] [StateSpace.TensorFacts]
    (K : Region) (x y : ComplexState A t I) (a b : A (DigitWindows.CTag I K))
    (ha : a = x.restrict (K.all _)) (hb : b = y.restrict (K.all _))
    (hot : Bool) (M : Matrix I I ℤ) :
    dist (run (duet hot (tip hot M)) (a ⊠ b)) (a ⊠ b) =
      let z : A (DigitWindows.CTag (I ⊕ I) K) := (x.ctensor y).restrict (K.all _)
      dist (run (DigitWindows.ccontra (Word K) (shearBlockGL hot M)) z) z := by
  let e : DigitWindows.CTag (I ⊕ I) K ≃ DigitWindows.CTag I K × DigitWindows.CTag I K :=
    (K.sumCLabels I I).toEquiv
  have p : (run e.symm (a ⊠ b) : A (DigitWindows.CTag _ K)) = (x.ctensor y).restrict (K.all _) := by
    subst a b
    exact (restrict_zip K x y).symm
  have q : GateSystem.seq (R := Type) (duet hot (tip hot M)) e.symm =
      GateSystem.seq (R := Type) e.symm (DigitWindows.ccontra (Word K) (shearBlockGL hot M)) := by
    apply Equiv.ext; intro z
    apply e.injective
    change e (e.symm _) = _
    rw [Equiv.apply_symm_apply]
    have m := zip_shearBlock K hot M (e.symm z)
    change _ = duet hot (tip hot M) (e (e.symm z)) at m
    rw [Equiv.apply_symm_apply] at m
    exact m.symm
  dsimp only
  rw [← dist_run e.symm, ← run_seq, q, run_seq, p]

/-- PairedData displacement is bounded by the wire impact.
Needs compatibility of restriction with the integral action. -/
theorem duet_cost [A.FlagInterpolation] [A.Fold] [StateSpace.TensorFacts]
    (K : Region) (x y : ComplexState A t I) (a b : A (DigitWindows.CTag I K))
    (ha : a = x.restrict (K.all _)) (hb : b = y.restrict (K.all _))
    (lip : LipschitzWith 1 (StateSpace.restrict (K.all _) : ComplexState A t (I ⊕ I) → _))
    (act : ∀ (z : ComplexState A t (I ⊕ I)) (g : GL (I ⊕ I) ℤ),
      (z.wire (g.val.map Int.cast)).restrict (K.all _) =
      run (DigitWindows.ccontra (Word K) g) (z.restrict (K.all _)))
    (hot rev : Bool) (j : I) (v : I → ℤ) :
    dist (run (duet hot (tip hot (pluck rev j v))) (a ⊠ b)) (a ⊠ b) ≤
      impact hot (x.ctensor y) (pluck rev j (fun i => (v i : ℂ))) := by
  rw [duet_distance K x y a b ha hb hot, impact]
  have e := act (x.ctensor y) (shearBlockGL hot (pluck rev j v))
  change ((x.ctensor y).wire ((shearBlock hot _).map (Int.castRingHom ℂ))).restrict _ = _ at e
  rw [shearBlock_map, map_pluck] at e
  dsimp only
  refine (congrArg₂ dist e.symm rfl).trans_le ?_
  exact lip.dist_le_mul _ _ |>.trans_eq (one_mul _)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
