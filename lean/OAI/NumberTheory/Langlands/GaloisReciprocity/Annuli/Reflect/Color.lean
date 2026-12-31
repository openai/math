module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect.Lift

/-!
# Tensor reflection and constants
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect

open scoped TensorProduct
open Module Disc Paint

section
variable {K L : Type} [Field K][Field L][Algebra K L]
variable {A B C : Type}[CommRing A][CommRing B][CommRing C]
 [Algebra K A][Algebra K B][Algebra K C]

variable (L) in
abbrev dye (f : A →ₐ[K] B) := Algebra.TensorProduct.map (.id L L) f

lemma dye_tmul (f : A →ₐ[K] B) (x : L) (y : A) :
    dye L f (x ⊗ₜ y) = x ⊗ₜ f y :=
  Algebra.TensorProduct.map_tmul ..

lemma dye_pair (f : A →ₐ[K] B) (g : B →ₐ[K] C) (h : A →ₐ[K] C)
    (e : ∀ x, g (f x) = h x) (x) :
    dye L g (dye L f x) = dye L h x := by
  induction x with
  | tmul => rw [dye_tmul, dye_tmul, dye_tmul, e]
  | add _ _ v w => simp only [map_add, v, w]

private def probe (r : L →ₗ[K] K) : L ⊗[K] A →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap.comp (r.rTensor A)

private lemma probe_tmul (r : L →ₗ[K] K) (x) (y : A) :
    probe r (x ⊗ₜ y) = r x • y := rfl

abbrev dew (K L : Type)[Field K][Field L][Algebra K L] {A : Type}[CommRing A][Algebra K A] :
    A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight

private lemma dew_mul (z : A) (x : L) (y : A) : dew K L z * (x⊗ₜ y) = x⊗ₜ (z * y) := by
  change (1 : L)⊗ₜ[K]z * _ = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma probe_dye (r : L →ₗ[K] K) (f : A →ₐ[K] B) (x) :
    probe r (dye L f x) = f (probe r x) := by
  induction x with
  | tmul => rw [dye_tmul, probe_tmul, probe_tmul, map_smul]
  | add _ _ v w => simp only [map_add, v, w]

private lemma probe_mul (r : L →ₗ[K] K) (z : A) (x) :
    probe r (dew K L z * x) = z * probe r x := by
  induction x with
  | tmul => rw [dew_mul, probe_tmul, probe_tmul, mul_smul_comm]
  | add _ _ v w => simp only [map_add, mul_add, v, w]

private lemma all_probes {ι : Type}[Fintype ι](b : Basis ι K L) (x : L⊗[K]A) :
    x = ∑ i, b i ⊗ₜ probe (b.coord i) x := by
  induction x with
  | add _ _ v w =>
     simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← v, ← w]
  | tmul =>
     simp_rw [probe_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]

     congr 1
     exact (b.sum_repr _).symm

variable [FiniteDimensional K L]

private lemma probe_ext {x y : L⊗[K]A} (h : ∀ r, probe r x = probe r y) : x = y := by
  refine (all_probes (finBasis K L) x).trans (Eq.trans ?_ (all_probes (finBasis K L) y).symm)
  simp only [h]

lemma dew_regular {z : A} (r : IsRegular z) : IsRegular (dew K L z) := by
  suffices g : IsLeftRegular (dew K L z) by
    refine ⟨g, fun x y e => g ?_⟩
    dsimp only at *
    rwa [mul_comm _ x, mul_comm _ y]
  intro x y e
  apply probe_ext
  intro l
  have h := congrArg (probe l) e
  dsimp only at h
  rw [probe_mul, probe_mul] at h
  exact r.left h

lemma dye_dvd (f : A →ₐ[K] B) (a : A) (b : B)
    (r : ∀ x, b ∣ f x → a∣x)
    (x) (h : dew K L b ∣ dye L f x) : dew K L a ∣ x := by
  obtain ⟨y, h⟩ := h
  rw [all_probes (finBasis K L) x]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨z, e⟩ := r (probe ((finBasis K L).coord i) x)
    (by rw [← probe_dye, h, probe_mul]; exact dvd_mul_right ..)
  rw [e, ← dew_mul]
  exact dvd_mul_right ..

lemma dye_inj {f : A →ₐ[K] B} (h : Function.Injective f) : Function.Injective (dye L f) := by
  intro x y e
  apply probe_ext
  intro l
  apply h
  rw [← probe_dye, ← probe_dye, e]

end

variable {p : ℕ}[Fact p.Prime] {L : Type}[Field L][Algebra ℚ_[p] L][FiniteDimensional ℚ_[p] L]
 {I : Type}[Fintype I]

private lemma field (x : I → L⊗[ℚ_[p]] QpBar p) :
    ∃ E : IntermediateField ℚ_[p] (QpBar p), FiniteDimensional ℚ_[p] E ∧
    ∃ y : I → L ⊗[ℚ_[p]] E, ∀ i, dye L E.val (y i) = x i := by
  let b := finBasis ℚ_[p] L
  let z := fun (h : I × _) => probe (b.coord h.2) (x h.1)
  let E := IntermediateField.adjoin ℚ_[p] (Set.range z)
  let v (i j) : E := ⟨z (i, j), IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  refine ⟨E, IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _),
    fun i => ∑ j, b j ⊗ₜ v i j, fun i => ?_⟩
  simp only [map_sum, dye_tmul]
  exact (all_probes b (x i)).symm

variable [DecidableEq I][Theory][Theta][Divisors][WittData]
variable [TLaws][PeriodRings][PeriodRingModel][PeriodRealization]

lemma lift_pair (P Q : Matrix I I (L⊗[ℚ_[p]] QpBar p)) (h : P * Q = 1) :
    ∀ᶠ a : ℕ in atTop, ∃ S T : Matrix I I (L ⊗[ℚ_[p]] Pad p a),
       S * T = 1 ∧
       S.map (dye L (glass p a)) = P.map (PlusSt.constDRPlusL p L) ∧
       T.map (dye L (glass p a)) = Q.map (PlusSt.constDRPlusL p L) ∧
       ∀ᶠ j in germ p, S.map (dye L (stir a j)) = S := by
  obtain ⟨E, fin, y, e⟩ := field (fun h : Bool × I × I =>
    if h.1 then P h.2.1 h.2.2 else Q h.2.1 h.2.2)
  let S := Matrix.of fun i k => y (true, i, k)
  let T := Matrix.of fun i k => y (false, i, k)
  have ep : S.map (dye L E.val) = P := Matrix.ext fun i k => e (true, i, k)
  have eq : T.map (dye L E.val) = Q := Matrix.ext fun i k => e (false, i, k)
  have r : S * T = 1 := by
    have u : (S * T).map (dye L E.val) = (1 : Matrix I I _).map (dye L E.val) := by
      rw [Matrix.map_mul, ep, eq, h, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.ext fun i k => dye_inj E.val.injective (congrArg (fun Z => Z i k) u)
  filter_upwards [stable E.val] with a ha
  obtain ⟨g, d, f⟩ := ha
  let u := IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (BdRPlus p)
  have c (x) :
     dye L (glass p a) (dye L g x) = PlusSt.constDRPlusL p L (dye L E.val x) :=
    (dye_pair g (glass p a) (u.comp E.val) d x).trans
      (dye_pair E.val u _ (fun _ => rfl) x).symm
  refine ⟨S.map (dye L g), T.map (dye L g), ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, r, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← ep]
    exact Matrix.ext fun i k => c (S i k)
  · rw [← eq]
    exact Matrix.ext fun i k => c (T i k)
  · filter_upwards [f] with j hj
    exact Matrix.ext fun i k => dye_pair g (stir a j) g hj (S i k)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect
