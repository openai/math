module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.BridgeFrame
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.Indices

/-! The reduced degree counts local valuations with the correct multiplicity. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt Rep
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

private lemma log_ord (x : CpUnram p) (hx : x ≠ 0) :
    Real.log ‖x‖ = -Digit.logP p * Fr.ord (CpUnram.toFrame p x) := by
  obtain ⟨n,hn⟩ := Laurent.exists_ord_eq hx
  obtain ⟨hf,hd⟩ := Laurent.ord_eq_iff.mp hn
  have e : Fr.ord (CpUnram.toFrame p x) = n := by
    rw [Fr.ord, CpUnram.red_toFrame]
    exact IsLeast.csInf_eq ⟨hd, fun i hi => le_of_not_gt (fun h => hi (hf i h))⟩
  rw [e, Laurent.norm_eq_zpow hn, Real.log_zpow, Int.cast_neg]
  unfold Digit.logP
  ring

private lemma each (j) (σ : S.Emb) :
    Real.log ‖(l.localize j (l.above σ)).val.det‖ =
      -Digit.logP p * Fr.deg (l.field.gauge j σ) := by
  let f := (l.sound σ).toRingHom
  let g := l.localize j (l.above σ)
  have e : (l.field.gauge j σ).val.det =
      CpUnram.toFrame p (l.sound σ g.val.det) := by
    rw [gauge_scan]
    exact ((CpUnram.toFrame p).toRingHom.comp f).map_det _ |>.symm
  have hd : l.sound σ g.val.det ≠ 0 :=
    (map_ne_zero f).mpr (GeneralLinearGroup.det g).ne_zero
  rw [Fr.deg, e, ← log_ord _ hd, (l.isometry_sound σ).norm_map_of_map_zero (map_zero _)]

private lemma det_ins {n} (g : AtPrime n F p) :
    detNorm (insertPrime g) = ∏ v, detNorm (g v) := by
  let f : AbovePrime F p ↪ Place F :=
    ⟨fun v => v.1.toPlace, fun _ _ h => Subtype.ext (Place.finite.inj h)⟩
  rw [detNorm_eq_finprod, finprod_eq_prod_of_mulSupport_subset _
    (s := Finset.univ.map f), Finset.prod_map]
  · exact Finset.prod_congr rfl fun v _ =>
      congrArg (fun h => detNorm h) (congrFun (primePart_insertPrime g) v)
  · intro w hw
    rw [Function.mem_mulSupport, eval_insertPrime] at hw
    cases w with
    | infinite => simp [factorsPrime] at hw
    | finite w =>
      by_cases h : w.p = p
      · exact Finset.mem_map.mpr ⟨⟨w,h⟩,Finset.mem_univ _,rfl⟩
      · simp [factorsPrime,h] at hw

private lemma count_sum (a : AbovePrime F p → ℝ) :
    ∑ v, (absDegree v.1.Comp : ℝ) * a v = ∑ σ, a (l.above σ) := by
  classical
  rw [← (Equiv.sigmaFiberEquiv l.above).sum_comp (fun σ => a (l.above σ)),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : absDegree v.1.Comp = Fintype.card {σ // l.above σ = v} := by
    rw [← Nat.card_eq_fintype_card, l.above_card, FinPlace.inertiaDeg_rat,
      FinPlace.absDegree_comp, ← FinPlace.ramIdx_rat, l.unramF, one_mul]
  rw [e, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun σ _ => congrArg a σ.property.symm

lemma gauge_deg (j) :
    (logDet (insertPrime (l.localize j))).toAdd =
      -(Digit.logP p) * vertexDeg (S := S) (l.field.gauge j) := by
  rw [logDet_apply, det_ins, Real.log_prod (fun v _ => (detNorm_pos _).ne'), vertexDeg]
  simp only [detNorm_eq_modulus, coe_modulus, Real.log_pow]
  rw [count_sum l (fun v => Real.log ‖(l.localize j v).val.det‖), Int.cast_sum, Finset.mul_sum]
  exact (Fintype.sum_equiv S.idxEmb _ _ fun i => (each l j (S.idxEmb i)).symm).symm

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
