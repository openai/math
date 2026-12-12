module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionWords
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionNorm

/-!
# Independence of the three background series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open PowerSeries

lemma order_qa : qa.order = 0 := by
  have : qa.coeff 0 = 1 :=
    E_qExpansion_coeff_zero (k := 4) (by decide) ⟨2,rfl⟩
  exact (order_eq_nat (n := 0)).mpr ⟨this.trans_ne one_ne_zero, by simp⟩

lemma order_qd : qd.order = 1 := by
  refine (order_eq_nat (n := 1)).mpr
    ⟨discriminant_qExpansion_coeff_one.trans_ne one_ne_zero, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

private theorem p_pow {k : ℕ} {f} (hf : f ∈ pureForm 1 k) (n : ℕ) :
    f^n ∈ pureForm 1 (k*n) := by
  induction n with
  | zero => simpa using pure_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact pure_mul ih hf

namespace Word

def size (w : Word) := 4*w.s + 12*w.t

def core (w : Word) : QFunc := anA^w.s * anD^w.t

theorem pure_core (w : Word) : w.core.val ∈ pureForm 1 w.size :=
  pure_mul (p_pow (pure_full (k := 4) E₄) _)
    (p_pow (pure_full (k := 12) (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) _)

theorem order_core (w : Word) : (qSeries 1 w.core.val).order = w.t := by
  change (seriesHom 1 w.core).order = _
  simp [core, series_anA, series_anD, order_mul, order_pow, order_qa, order_qd]

def proto (w : Word) : ℍ → ℂ := E2 ^ w.r * w.core.val

lemma mixed_proto (w : Word) {d} (h : w.wt 0 ≤ d) :
    w.proto ∈ mixed 1 d := by
  apply mixed_gen w.pure_core
  unfold wt at h
  unfold size
  omega

lemma series_proto {w : Word} (h : w.u = 0) (f : Series) :
    qSeries 1 w.proto = w.val f := by
  change seriesHom 1 (anE^w.r * w.core) = _
  simp [core, series_anE, series_anA, series_anD, val, eval, h, mul_assoc]

def readout (w : Word) : (ℍ → ℂ) →ₗ[ℂ] ℂ :=
  PowerSeries.coeff w.t ∘ₗ qSeries 1 ∘ₗ qmCoeff 1 w.size w.r

lemma diag (w : Word) : w.readout w.proto ≠ 0 := by
  rw [readout, proto, LinearMap.comp_apply, LinearMap.comp_apply,
    (pure_cov w.pure_core).qmCoeff_eq, ite_eq_left ⟨rfl,rfl⟩]
  exact (order_eq_nat.mp w.order_core).1

lemma triangular {w v : Word} (ht : w.t ≤ v.t) (hu : w.u = v.u) (hne : w ≠ v) :
    w.readout v.proto = 0 := by
  rw [readout, proto, LinearMap.comp_apply, LinearMap.comp_apply,
    (pure_cov v.pure_core).qmCoeff_eq]
  split
  · rename_i e
    apply (order_eq_nat.mp v.order_core).2
    by_contra! h
    unfold size at e
    exact hne (by ext <;> omega)
  rw [map_zero, map_zero]
end Word

theorem background_free :
    ∃ C : ℕ, ∀ {I : Type} [Fintype I] (W : I → Word), Function.Injective W →
      (∀ i, (W i).u = 0) → ∀ d, (∀ i, (W i).wt 0 ≤ d) →
      ∀ (f : Series) (c : I → ℂ),
        (∀ n ≤ C*(d+1)^8, (∑ i, c i • (W i).val f).coeff n = 0) → ∀ i, c i = 0 := by
  classical
  obtain ⟨C,hC⟩ := mixed_sturm 1
  refine ⟨C, ?_⟩
  intro I _ W inj hu d hd f c h
  have eq : ∑ i, c i • (W i).proto = 0 := by
    refine hC d _ (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Word.mixed_proto _ (hd i)))) (fun n hn => ?_)
    simpa only [← coeff_qSeries, map_sum, map_smul, Word.series_proto (hu _) f] using h n hn
  by_contra! hne
  obtain ⟨i,hi,min⟩ := Finset.exists_min_image (Finset.univ.filter fun i => c i ≠ 0)
    (fun i => (W i).t) (by simpa [Finset.filter_nonempty_iff])
  have t := congrArg (W i).readout eq
  rw [map_sum, Finset.sum_eq_single i, map_smul, map_zero, smul_eq_mul] at t
  · exact mul_ne_zero (Finset.mem_filter.mp hi).2 (W i).diag t
  · intro j _ hji
    by_cases hj : c j = 0
    · simp [hj]
    rw [map_smul, Word.triangular (min j (by simp [hj])) ((hu i).trans (hu j).symm)
      (inj.ne hji.symm), smul_zero]
  simp

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
