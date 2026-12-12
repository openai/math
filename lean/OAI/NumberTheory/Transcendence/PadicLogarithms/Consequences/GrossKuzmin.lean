module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.GrossKuzmin
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Centered
public import OAI.NumberTheory.Transcendence.Arith.SUnit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Reduction

/-!
# Gross–Kuz'min from specialization

* Group embeddings by their induced place over p; local norms are
  products over one such part.
* Specialize the norm logarithm to the group sum of the centered
  log absolute value. On generators of powers of primes, before
  centering this is diagonal.
* Every cofactor of the specialized matrix is nonzero: a relation on
  restricted columns holds on all rows by column sums, and is trivial
  by the diagonal shape up to centering terms.
* So the original cofactors are nonzero too. This gives full span in
  the sum-zero hyperplane.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open NumberField Arith PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

namespace NormLog

public abbrev Fiber (v : PPlace F p) :=
  {σ : F →+* ℂ_[p] // PPlace.ofHom p σ = v}

public lemma sum_fiber (x : F) (v : PPlace F p) :
    algebraMap ℚ_[p] ℂ_[p] (normLog p x v) = ∑ σ : Fiber v, log (σ.val x) := by
  by_cases hx : x = 0
  · simp [hx, normLog, Padic.log_zero, log_zero]
  rw [normLog, ← log_algebraMap, Algebra.norm_eq_prod_embeddings,
    ← Equiv.prod_comp (v.extensionEquiv _),
    ← log_prod (fun (σ : Fiber v) _ => (map_ne_zero σ.val).mpr hx)]
  exact congrArg log (Finset.prod_congr rfl (fun σ _ => v.extension_apply _ σ.property _))

private lemma log_negation (x : ℂ_[p]) : log (-x) = log x := by
  have h : (-x)^2 = x^2 := by ring
  replace h := congrArg log h
  rw [log_pow, log_pow] at h
  exact mul_left_cancel₀ (by norm_num) h

public lemma sum_eq_zero {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v, normLog p (x : F) v = 0 := by
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  rw [map_zero, map_sum]
  simp_rw [sum_fiber]
  rw [Fintype.sum_fiberwise (PPlace.ofHom p) (fun σ : F →+* ℂ_[p] => log (σ x)),
    ← log_prod (fun (σ : F →+* ℂ_[p]) _ => (map_ne_zero σ).mpr x.ne_zero)]
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] (x : F)
  rw [← Equiv.prod_comp (RingHom.equivRatAlgHom F ℂ_[p])] at h
  change _ = ∏ σ : F →+* ℂ_[p], σ x at h
  rw [← h]
  obtain ⟨z, hz|hz⟩ := PUnits.norm_rat hx <;>
    simp only [hz, map_neg, map_zpow₀, map_natCast, log_negation, log_zpow, log_p, mul_zero]

public lemma alg (σ : F →+* ℂ_[p]) (x : F) : IsAlgebraic ℚ (σ x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic

/-- normLog lifted to the ring of logarithms. -/
@[expose] public def elt (x : F) (v : PPlace F p) : logRing p ℚ :=
  ∑ σ : Fiber v, logElt (σ.val x) (alg σ.val x)

public lemma val_elt (x : F) (v : PPlace F p) :
    (elt x v).val = algebraMap ℚ_[p] ℂ_[p] (normLog p x v) := by
  rw [elt, sum_fiber]
  exact map_sum (logRing p ℚ).val _ _

public lemma sum_elt {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, elt (x : F) v = 0 := by
  apply show Function.Injective (logRing p ℚ).val from Subtype.val_injective
  rw [map_zero, map_sum]
  simp_rw [Subalgebra.val_apply, val_elt]
  rw [← map_sum, sum_eq_zero hx, map_zero]

/-- Centered specialization of a whole column. -/
@[expose] public def column (x : F) (v : PPlace F p) : ℝ :=
  v.val.deg * (Real.log (v.val.abv x) -
    Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ x)‖ / Module.finrank ℚ F)

public lemma sum_centered (x : F) (v : PPlace F p) :
    ∑ σ : Fiber v, logCentered (σ.val x) = column x v := by
  unfold column
  rw [← v.card_fiber ℂ_[p], Nat.card_eq_fintype_card, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [logCentered, (PPlace.ofHom_eq_iff _ _).mp σ.property x]
  exact congrArg (_ - ·) (logMean_apply σ.val.toRatAlgHom x)

public lemma specialize (hs : Specialization) (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    ∃ φ : logRing p ℚ →ₐ[ℚ] ℝ, ∀ x : F, x ≠ 0 → ∀ v : PPlace F p,
      φ (elt x v) = column x v := by
  obtain ⟨φ,hφ⟩ := specialize_centered hs (algebraicClosure ℚ ℂ_[p]).val.toRingHom
  refine ⟨φ, fun x hx v => ?_⟩
  rw [elt, map_sum, ← sum_centered]
  exact Finset.sum_congr rfl (fun σ _ =>
    hφ ⟨_, mem_algebraicClosure_iff.mpr (alg σ.val x)⟩
      (fun h => (map_ne_zero σ.val).mpr hx (congrArg Subtype.val h)) _)

public lemma sum_column (hs : Specialization) {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, column (x : F) v = 0 := by
  obtain ⟨φ,hφ⟩ := specialize hs F p
  simp_rw [← hφ _ x.ne_zero]
  rw [← map_sum, sum_elt hx, map_zero]

/-- A column for a generator of (a positive power of) the prime at w. -/
@[expose] public def Principal (x : F) (w : PPlace F p) : Prop :=
  ∃ (a : 𝓞 F) (n : ℕ), IsUniformizerPower w.val a n ∧ (a : F) = x

variable {x : F} {w : PPlace F p}

omit hp in
public lemma Principal.ne_zero (h : Principal x w) : x ≠ 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact ha.coe_ne_zero

public lemma Principal.unit (h : Principal x w) :
    Units.mk0 _ h.ne_zero ∈ PUnits F p := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact ha.mem_PUnits w.property

omit hp in
public lemma Principal.abv (h : Principal x w) :
    Real.log (w.val.abv x) ≠ 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact (Real.log_neg (w.val.abv.pos ha.coe_ne_zero) ha.abv_lt).ne

omit hp in
public lemma Principal.abv_ne (h : Principal x w) (v : PPlace F p) (hv : v ≠ w) :
    Real.log (v.val.abv x) = 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  rw [ha.abv_ne (fun h => hv (Subtype.ext h)), Real.log_one]

omit hp in
public lemma exists_principal (w : PPlace F p) : ∃ x, Principal x w := by
  obtain ⟨a,n,ha⟩ := w.val.exists_power_principal
  exact ⟨_,a,n,ha,rfl⟩

private lemma eq_of_sum {I G : Type} [Fintype I] [AddCommGroup G]
    {a b : I → G} (h : ∑ i, a i = ∑ i, b i)
    (i₀ : I) (he : ∀ i, i ≠ i₀ → a i = b i) : a = b := by
  funext i
  by_cases hi : i = i₀
  · rw [← Finset.add_sum_erase _ a (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ b (Finset.mem_univ i₀),
        Finset.sum_congr rfl (fun j hj => he j (Finset.mem_erase.mp hj).1)] at h
    exact hi.symm ▸ add_right_cancel h
  · exact he i hi

variable {I : Type} [Fintype I] [DecidableEq I]

public lemma det_column_ne (hs : Specialization)
    (a : I → F) (r₀ c₀ : PPlace F p)
    (r : I ≃ {v // v ≠ r₀}) (c : I ≃ {v // v ≠ c₀})
    (ha : ∀ j, Principal (a j) (c j).val) :
    (Matrix.of fun i j => column (a j) (r i).val).det ≠ 0 := by
  intro h
  obtain ⟨y,hy,hry⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hfull : (fun v : PPlace F p => ∑ j, column (a j) v * y j) = 0 := by
    refine eq_of_sum ?_ r₀ (fun v hv => ?_)
    · simp only [Pi.zero_apply, Finset.sum_const_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hz : ∑ v : PPlace F p, column (a j) v = 0 :=
        sum_column (x := Units.mk0 _ (ha j).ne_zero) hs (ha j).unit
      rw [← Finset.sum_mul, hz, zero_mul]
    · have hi : ∑ j, column (a j) (r (r.symm ⟨v,hv⟩)).val * y j = 0 :=
        congrFun hry (r.symm ⟨v,hv⟩)
      rwa [Equiv.apply_symm_apply] at hi
  -- Undo the centering; the diagonal system has constant right hand side.
  let z := ∑ j, Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ (a j))‖ /
    Module.finrank ℚ F * y j
  have he (v : PPlace F p) : ∑ j, Real.log (v.val.abv (a j)) * y j = z := by
    have hv : ∑ j, column (a j) v * y j = 0 := congrFun hfull v
    simp only [column, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
      (Nat.cast_ne_zero.mpr v.val.deg_pos.ne'))
  have hz : z = 0 := by
    rw [← he c₀]
    exact Finset.sum_eq_zero fun j _ => by rw [(ha j).abv_ne _ (c j).property.symm, zero_mul]
  apply hy
  funext j
  have hj := (he (c j).val).trans hz
  rw [Finset.sum_eq_single j] at hj
  · exact (mul_eq_zero.mp hj).resolve_left (ha j).abv
  · intro k _ hkj
    rw [(ha k).abv_ne _ (fun h => hkj (c.injective (Subtype.ext h.symm))), zero_mul]
  · simp

/-- Nonvanishing of any cofactor. -/
public lemma det_ne (hs : Specialization)
    (a : I → F) (r₀ c₀ : PPlace F p)
    (r : I ≃ {v // v ≠ r₀}) (c : I ≃ {v // v ≠ c₀})
    (ha : ∀ j, Principal (a j) (c j).val) :
    (Matrix.of fun i j => normLog p (a j) (r i).val).det ≠ 0 := by
  obtain ⟨φ,hφ⟩ := specialize hs F p
  let M := Matrix.of fun i j => elt (a j) (r i).val
  have hne : M.det ≠ 0 := by
    have he : φ.mapMatrix M = Matrix.of fun i j => column (a j) (r i).val :=
      Matrix.ext fun _ j => hφ _ (ha j).ne_zero _
    intro h
    apply det_column_ne hs a r₀ c₀ r c ha
    rw [← he, ← φ.map_det, h, map_zero]
  intro h
  apply hne
  apply show Function.Injective (logRing p ℚ).val from Subtype.val_injective
  have he : (logRing p ℚ).val.mapMatrix M = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix
      (Matrix.of fun i j => normLog p (a j) (r i).val) :=
    Matrix.ext fun _ _ => val_elt _ _
  rw [AlgHom.map_det, he, ← RingHom.map_det, h, map_zero, map_zero]

private def image (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :=
  Submodule.span ℚ_[p] (Set.range (fun u : (puncturedIntegers F p)ˣ => normLog p (u.val : F)))

private lemma sum_zero {y : PPlace F p → ℚ_[p]} (hy : y ∈ image F p) :
    ∑ v, y v = 0 := by
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    exact sum_eq_zero (x := (PUnits.equivUnits.symm u).val) (PUnits.equivUnits.symm u).property
  | zero => simp
  | add _ _ _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul _ _ _ hx => simp only [Pi.smul_apply, ← Finset.smul_sum, hx, smul_zero]

private lemma mem_image (hs : Specialization) (y : PPlace F p → ℚ_[p])
    (hy : ∑ v, y v = 0) : y ∈ image F p := by
  let v₀ : PPlace F p := Classical.arbitrary _
  let J := {v // v ≠ v₀}
  choose a ha using fun j : J => exists_principal j.val
  let M := Matrix.of fun (i j : J) => normLog p (a j) i.val
  have hne : M.det ≠ 0 :=
    det_ne hs a v₀ v₀ (Equiv.refl _) (Equiv.refl _) ha
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)) (fun i : J => y i.val)
  have hm : ∑ j, z j • normLog p (a j) ∈ image F p :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨PUnits.equivUnits ⟨_, (ha j).unit⟩, rfl⟩)
  suffices y = ∑ j, z j • normLog p (a j) by rwa [this]
  refine eq_of_sum (hy.trans (sum_zero hm).symm) v₀ (fun v hv => ?_)
  have hi : ∑ j, normLog p (a j) v * z j = y v := congrFun hz ⟨v,hv⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hi]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end NormLog

public theorem GrossKuzmin.assemblyStep : Specialization → GrossKuzmin :=
  fun hs _ _ _ _ _ x => ⟨NormLog.sum_zero, NormLog.mem_image hs x⟩

end OAI.NumberTheory.Transcendence.PadicLogarithms
