module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich

/-!
# Stability of the étale condition

* `RSys.Etale.tensorClosed`: "the Galois slots come from continuous
  representations over ℚ_[p]" is closed under tensor constructions
  including subquotients.
* The corresponding formulas for `rhoAdic`.
* Étale stability for Tate twists.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix MumfordTate Arith.Local

variable {K : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {X : Sys K n} {Y : Sys K m}

/-- It suffices to lift as matrices (rather than GL). -/
lemma Etale.of_matrix (hone : ∀ p, X.rho p 1 = 1)
    (hmul : ∀ p σ τ, X.rho p (σ * τ) = X.rho p σ * X.rho p τ)
    (h : ∀ p : Nat.Primes, ∃ f : GK K → Matrix n n ℚ_[p], Continuous f ∧
      ∀ σ, (f σ).map (stdEmb p) = (X.rho p σ).val) :
    X.Etale := by
  refine .mk' hone hmul fun p => ?_
  obtain ⟨f, hc, hf⟩ := h p
  have inj := Matrix.map_injective (m := n) (n := n) (stdEmb p).injective
  let g : GK K →* Matrix n n ℚ_[p] := {
    toFun := f
    map_one' := inj <| by beta_reduce; rw [hf, hone, Units.val_one, Matrix.map_one] <;> simp
    map_mul' := fun σ τ => inj <| by beta_reduce; rw [hf, hmul, Units.val_mul, Matrix.map_mul, hf, hf] }
  exact ⟨g.toHomUnits, Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩,
    fun σ => Units.ext (hf σ)⟩

lemma Etale.map_val_rhoAdic (h : X.Etale) (p : Nat.Primes) (σ) :
    (X.rhoAdic p σ).val.map (stdEmb p) = (X.rho p σ).val :=
  congrArg Units.val (h.map_rhoAdic p σ)

lemma map_map_rat {u v R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (A : Matrix u v ℚ) (f : R →+* S) :
    (A.map (algebraMap ℚ R)).map f = A.map (algebraMap ℚ S) := by
  have h : f.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  rw [← h]
  rfl

lemma IsHom.rhoAdic_comm {f : Matrix m n ℚ} (h : X.IsHom Y (f.map (algebraMap ℚ ℂ)))
    (hx : X.Etale) (hy : Y.Etale) (p : Nat.Primes) (σ) :
    f.map (algebraMap ℚ ℚ_[p]) * (X.rhoAdic p σ).val =
    (Y.rhoAdic p σ).val * f.map (algebraMap ℚ ℚ_[p]) := by
  apply Matrix.map_injective (stdEmb p).injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, map_map_rat, hx.map_val_rhoAdic, hy.map_val_rhoAdic]
  exact h.rho_comm p σ

/-! ## Subquotients -/

lemma Etale.subquotient (h : Y.Etale) (hxy : X.Subquotient Y) : X.Etale := by
  refine .of_matrix (fun p => hxy.T_one (h.map_one p))
    (fun p σ τ => hxy.T_mul (h.map_mul p σ τ)) fun p => ?_
  obtain ⟨A, B, hs⟩ := hxy.exists_sandwich_T
  refine ⟨fun σ => A.map (algebraMap ℚ ℚ_[p]) * (Y.rhoAdic p σ).val *
      B.map (algebraMap ℚ ℚ_[p]), ?_, ?_⟩
  · exact (continuous_const.matrix_mul
      (Units.continuous_val.comp (h.continuous_rhoAdic p))).matrix_mul continuous_const
  · intro σ
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, map_map_rat, map_map_rat, h.map_val_rhoAdic]
    exact (hs (.et p σ)).symm

/-! ## Tensor constructions -/

lemma etale_trivialSys : (trivialSys K (RI K) n).Etale :=
  .mk' (fun _ => rfl) (fun _ _ _ => (one_mul _).symm)
    (fun _ => ⟨fun _ => 1, continuous_const, fun _ => map_one _⟩)

@[simp]
lemma trivialSys_rhoAdic (p σ) : (trivialSys K (RI K) n).rhoAdic p σ = 1 :=
  rhoAdic_eq_of_map _ (map_one _)

lemma etale_unit : (unit K (RI K)).Etale := etale_trivialSys

@[simp]
lemma unit_rhoAdic (p σ) : (unit K (RI K)).rhoAdic p σ = 1 :=
  trivialSys_rhoAdic p σ

namespace Etale

lemma sum (hx : X.Etale) (hy : Y.Etale) : (X.sum Y).Etale := by
  refine etale_iff.mpr fun p => ⟨.comp ⟨glSum, continuous_glSum⟩
    ((hx.rhoAdicHom p).prod (hy.rhoAdicHom p)), fun σ => ?_⟩
  change GeneralLinearGroup.map _ (glSum (X.rhoAdic p σ, Y.rhoAdic p σ)) = _
  rw [map_glSum, hx.map_rhoAdic, hy.map_rhoAdic, sum_rho]

lemma sum_rhoAdic (hx : X.Etale) (hy : Y.Etale) (p σ) :
    (X.sum Y).rhoAdic p σ = glSum (X.rhoAdic p σ, Y.rhoAdic p σ) :=
  rhoAdic_eq_of_map _ (by rw [map_glSum, hx.map_rhoAdic, hy.map_rhoAdic, sum_rho])

lemma tens (hx : X.Etale) (hy : Y.Etale) : (X.tens Y).Etale := by
  refine etale_iff.mpr fun p => ⟨.comp ⟨glTens, continuous_glTens⟩
    ((hx.rhoAdicHom p).prod (hy.rhoAdicHom p)), fun σ => ?_⟩
  change GeneralLinearGroup.map _ (glTens (X.rhoAdic p σ, Y.rhoAdic p σ)) = _
  rw [map_glTens, hx.map_rhoAdic, hy.map_rhoAdic, tens_rho]

lemma tens_rhoAdic (hx : X.Etale) (hy : Y.Etale) (p σ) :
    (X.tens Y).rhoAdic p σ = glTens (X.rhoAdic p σ, Y.rhoAdic p σ) :=
  rhoAdic_eq_of_map _ (by rw [map_glTens, hx.map_rhoAdic, hy.map_rhoAdic, tens_rho])

lemma dual (hx : X.Etale) : X.dual.Etale := by
  refine etale_iff.mpr fun p => ⟨.comp ⟨glDual, continuous_glDual⟩ (hx.rhoAdicHom p), fun σ => ?_⟩
  change GeneralLinearGroup.map _ (glDual (X.rhoAdic p σ)) = _
  rw [map_glDual, hx.map_rhoAdic, dual_rho]

lemma dual_rhoAdic (hx : X.Etale) (p σ) :
    X.dual.rhoAdic p σ = glDual (X.rhoAdic p σ) :=
  rhoAdic_eq_of_map _ (by rw [map_glDual, hx.map_rhoAdic, dual_rho])

theorem tensorClosed : Pred.TensorClosed (@Etale K) where
  unit := etale_unit
  sum := @sum _
  tens := @tens _
  dual := @dual _
  subquotient := @subquotient _

lemma generatedBy (h : Y.Etale) (hxy : X.GeneratedBy Y) : X.Etale :=
  tensorClosed.generatedBy h hxy

lemma eval (h : X.Etale) (e : TensorExpr) : (X.eval e).Etale :=
  tensorClosed.eval h e

lemma eval_rhoAdic (hx : X.Etale) (e : TensorExpr) (p σ) :
    (X.eval e).rhoAdic p σ = e.eval (X.rhoAdic p σ) :=
  rhoAdic_eq_of_map _ (by rw [TensorExpr.map_eval, hx.map_rhoAdic, eval_rho])

lemma reindex (hx : X.Etale) (e : n ≃ m) : (X.reindex e).Etale := by
  refine etale_iff.mpr fun p =>
    ⟨.comp ⟨(glReindex e).toMonoidHom, continuous_glReindex e⟩ (hx.rhoAdicHom p), fun σ => ?_⟩
  change GeneralLinearGroup.map _ (glReindex e (X.rhoAdic p σ)) = _
  rw [map_glReindex, hx.map_rhoAdic, reindex_rho]

lemma reindex_rhoAdic (hx : X.Etale) (e : n ≃ m) (p σ) :
    (X.reindex e).rhoAdic p σ = glReindex e (X.rhoAdic p σ) :=
  rhoAdic_eq_of_map _ (by rw [map_glReindex, hx.map_rhoAdic, reindex_rho])

private lemma changeFrame_aux (hx : X.Etale) (b : GL n ℚ) (d : GL n ℂ) (p : Nat.Primes) (σ) :
    GeneralLinearGroup.map (stdEmb p)
      (MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) b) (X.rhoAdic p σ)) =
    (X.changeFrames (GeneralLinearGroup.map (algebraMap ℚ ℂ) b) d).rho p σ := by
  have hb : GeneralLinearGroup.map (stdEmb p) (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) b)
      = GeneralLinearGroup.map (algebraMap ℚ ℂ) b := Units.ext (map_map_rat ..)
  rw [MulAut.conj_apply, _root_.map_mul, _root_.map_mul, map_inv, hx.map_rhoAdic, hb,
    changeFrames_rho]

lemma changeFrames (hx : X.Etale) (b : GL n ℚ) (d : GL n ℂ) :
    (X.changeFrames (GeneralLinearGroup.map (algebraMap ℚ ℂ) b) d).Etale := by
  refine etale_iff.mpr fun p => ?_
  let g := GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) b
  have hc : Continuous (MulAut.conj g) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact ⟨.comp ⟨(MulAut.conj g).toMonoidHom, hc⟩ (hx.rhoAdicHom p),
    changeFrame_aux hx b d p⟩

lemma changeFrames_rhoAdic (hx : X.Etale) (b : GL n ℚ) (d : GL n ℂ) (p : Nat.Primes) (σ) :
    (X.changeFrames (GeneralLinearGroup.map (algebraMap ℚ ℂ) b) d).rhoAdic p σ =
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) b * X.rhoAdic p σ *
      (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) b)⁻¹ :=
  rhoAdic_eq_of_map _ (changeFrame_aux hx b d p σ)

/-! ## Tate twists -/

variable {t : Sys K Unit}

lemma lineTwist (hx : X.Etale) (ht : t.Etale) : (X.lineTwist t).Etale := by
  rw [lineTwist_eq_tens]
  exact (hx.tens ht).reindex _

lemma lineTwist_rhoAdic (hx : X.Etale) (ht : t.Etale) (p σ) :
    (X.lineTwist t).rhoAdic p σ = gl1 (t.rhoAdic p σ) • X.rhoAdic p σ := by
  rw [lineTwist_eq_tens, (hx.tens ht).reindex_rhoAdic,
    hx.tens_rhoAdic ht, gl1_smul_eq_reindex]

lemma linePow (ht : t.Etale) (a : ℤ) : (t.linePow a).Etale := by
  induction a using Int.induction_on with
  | zero => rw [linePow_zero]; exact etale_unit
  | succ _ ih => rw [linePow_add, linePow_one]; exact ih.lineTwist ht
  | pred _ ih => rw [sub_eq_add_neg, linePow_add, linePow_neg_one]; exact ih.lineTwist ht.dual

lemma linePow_rhoAdic (ht : t.Etale) (a : ℤ) (p σ) :
    (t.linePow a).rhoAdic p σ = t.rhoAdic p σ ^ a :=
  rhoAdic_eq_of_map _ (by rw [map_zpow, ht.map_rhoAdic]; rfl)

lemma tateTwist (hx : X.Etale) (ht : t.Etale) (a : ℤ) : (X.tateTwist t a).Etale :=
  hx.lineTwist (ht.linePow a)

lemma tateTwist_rhoAdic (hx : X.Etale) (ht : t.Etale) (a : ℤ) (p σ) :
    (X.tateTwist t a).rhoAdic p σ = (gl1 (t.rhoAdic p σ) ^ a) • X.rhoAdic p σ := by
  rw [RSys.tateTwist, hx.lineTwist_rhoAdic (ht.linePow _), ht.linePow_rhoAdic, map_zpow]

end Etale

end OAI.NumberTheory.Transcendence.Groups.RSys
