module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Algebra
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Algebra.Rat

/-! # Stable multivariate polynomials

A synced family has synced coefficients and eventually constant support.
In particular, a stable family indexed by (say) finite complex tuples can be
written using only finitely many monomials. (See compactness.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps

open Filter MvPolynomial

section Bundled

variable {A B K : Type*} [Rel A] [Rel B]

section
variable [Semiring A] [Semiring B]

instance : Rel (A →+* B) := via DFunLike.coe

instance : Stable (DFunLike.coe : (A →+* B) → A → B) := ⟨fun _ _ h => h⟩

instance : Stable (RingHom.id A) := ⟨fun _ _ h => h⟩

variable [CommSemiring K] [Algebra K A] [Algebra K B]

instance : Rel (A →ₐ[K] B) := via DFunLike.coe

instance : Stable (DFunLike.coe : (A →ₐ[K] B) → A → B) := ⟨fun _ _ h => h⟩

end

variable [Semiring K] [AddCommMonoid A] [AddCommMonoid B] [Module K A] [Module K B]

instance : Rel (A →ₗ[K] B) := via DFunLike.coe

instance : Stable (DFunLike.coe : (A →ₗ[K] B) → A → B) := ⟨fun _ _ h => h⟩

end Bundled

variable {R S σ τ : Type*} [Rel R] [Rel S] {L : Lens}

instance : Rel (σ →₀ ℕ) := plain _

section Semiring
variable [CommSemiring R]

instance : Rel (MvPolynomial σ R) where
  test M p :=
    Sync M (fun i => (p i).support) ∧
    ∀ d, Sync M (fun i => (p i).coeff d)
  localize h e :=
    ⟨h.1.congr (e.mono fun _ => congrArg support),
      fun d => (h.2 d).congr (e.mono fun _ => congrArg (fun q : MvPolynomial σ R => q.coeff d))⟩

instance : Stable (@support R σ _) := ⟨fun _ _ h => h.1⟩

instance : Rel ((σ →₀ ℕ) →₀ R) := via DFunLike.coe

instance : Stable (DFunLike.coe : ((σ →₀ ℕ) →₀ R) → (σ →₀ ℕ) → R) :=
  ⟨fun _ _ h => h⟩

instance : Stable (@AddMonoidAlgebra.coeff R (σ →₀ ℕ) _) :=
  ⟨fun _ _ h => sync_pi fun d => h.2 d⟩

lemma Sync.support_changed {p : Option ℕ → MvPolynomial σ R} (hp : Sync L p) :
    ∀ᶠ i in total, (p i).support = (p none).support :=
  hp.1.flat

instance : Stable (@totalDegree R σ _) :=
  ⟨fun _ _ h => discrete_iff.mpr (h.support_changed.mono fun _ e =>
    congrArg (fun s => s.sup fun d => d.sum fun _ n => n) e)⟩

instance [Rigid R] : Rigid (MvPolynomial σ R) where
  stable_eq := ⟨fun M p hp q hq => by
    classical
    let s := (p none).support ∪ (q none).support
    have he : ∀ᶠ i in total, ∀ d ∈ s,
        ((p i).coeff d = (q i).coeff d ↔ (p none).coeff d = (q none).coeff d) :=
      (eventually_all_finite s.finite_toSet).mpr fun d _ =>
        ((hp.2 d).eq (hq.2 d)).flat.mono fun _ => iff_of_eq
    refine discrete_iff.mpr ?_
    filter_upwards [he, hp.support_changed, hq.support_changed] with i h hi hi'
    have hs : ∀ d, (p i).coeff d = (q i).coeff d ↔ (p none).coeff d = (q none).coeff d := by
      intro d
      by_cases hd : d ∈ s
      · exact h d hd
      · have hn : d ∉ (p i).support ∪ (q i).support := by rw [hi, hi']; exact hd
        simp [s] at hd hn
        simp [hd, hn]
    have ext_iff (x y : MvPolynomial σ R) :
        x = y ↔ ∀ d, x.coeff d = y.coeff d :=
      ⟨by rintro rfl; simp, MvPolynomial.ext _ _⟩
    exact propext ((ext_iff ..).trans ((forall_congr' hs).trans (ext_iff ..).symm))⟩

instance [Discrete R] : Discrete (MvPolynomial σ R) where
  test {M} {p} := by
    have h₀ : Sync M (fun _ => p none) :=
      ⟨constant _ _, fun _ => constant _ _⟩
    exact ⟨fun hp => (hp.eq h₀).pass rfl, fun he => h₀.congr (he.mono fun _ => Eq.symm)⟩

variable [Rigid R] [Stable (0 : R)]

lemma sync_polynomial {p : Option ℕ → MvPolynomial σ R}
    (s : Finset (σ →₀ ℕ)) (hs : ∀ᶠ i in total, (p i).support ⊆ s)
    (h : ∀ d, Sync L (fun i => (p i).coeff d)) :
    Sync L p := by
  refine ⟨discrete_iff.mpr ?_, h⟩
  have he : ∀ᶠ i in total, ∀ d ∈ s, d ∈ (p i).support ↔ d ∈ (p none).support :=
    (eventually_all_finite s.finite_toSet).mpr fun d _ =>
      ((h d).eq (constant 0 L)).flat.mono fun _ e =>
        mem_support_iff.trans ((not_congr (iff_of_eq e)).trans mem_support_iff.symm)
  exact (he.and hs).mono fun _ hh => Finset.ext fun d =>
    ⟨fun hd => (hh.1 d (hh.2 hd)).mp hd, fun hd =>
      (hh.1 d ((total_iff.mp hs).1 hd)).mpr hd⟩

instance : Stable (@monomial R σ _) := by
  classical
  refine ⟨fun M => sync_pi fun d a ha =>
    sync_polynomial {d} (.of_forall fun _ => support_monomial_subset) fun m => ?_⟩
  simp only [coeff_monomial]
  ac_sync

instance : Stable (@C R σ _) :=
  ⟨fun M _ ha => (((stable (@monomial R σ _)).ap (stable 0)).sync M) _ ha⟩

instance : Stable (0 : MvPolynomial σ R) := by
  rw [← map_zero (@C R σ _)]
  ac_sync

instance [Stable (1 : R)] : Stable (1 : MvPolynomial σ R) := by
  rw [← map_one (@C R σ _)]
  ac_sync

instance : Stable (algebraMap R (MvPolynomial σ R)) := stable (@C R σ _)

instance [Stable (1 : R)] [Rel σ] [Discrete σ] : Stable (@X R σ _) := by
  unfold X
  ac_sync

instance [Stable (@HAdd.hAdd R R R _)] :
    Stable (@HAdd.hAdd (MvPolynomial σ R) (MvPolynomial σ R) (MvPolynomial σ R) _) := by
  classical
  refine ⟨fun M p hp q hq =>
    sync_polynomial ((p none).support ∪ (q none).support)
      ((hp.support_changed.and hq.support_changed).mono fun i e => by
        rw [← e.1, ← e.2]; exact support_add) fun d => ?_⟩
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ac_sync

open scoped Pointwise in
instance [Stable (@HAdd.hAdd R R R _)] [Stable (@HMul.hMul R R R _)] :
    Stable (@HMul.hMul (MvPolynomial σ R) (MvPolynomial σ R) (MvPolynomial σ R) _) := by
  classical
  refine ⟨fun M p hp q hq =>
    sync_polynomial ((p none).support + (q none).support)
      ((hp.support_changed.and hq.support_changed).mono fun i e => by
        rw [← e.1, ← e.2]; exact support_mul ..) fun d => ?_⟩
  simp only [coeff_mul]
  ac_sync

instance [Stable (@HAdd.hAdd R R R _)] [Stable (@HMul.hMul R R R _)] :
    Stable (@HSMul.hSMul R (MvPolynomial σ R) (MvPolynomial σ R) _) := by
  rw [show (@HSMul.hSMul R (MvPolynomial σ R) (MvPolynomial σ R) _) =
    fun a p => C a * p from funext fun _ => funext fun _ => Algebra.smul_def ..]
  ac_sync

end Semiring

instance [CommRing R] [Stable (@Neg.neg R _)] :
    Stable (@Neg.neg (MvPolynomial σ R) _) := by
  refine ⟨fun M p hp => ⟨?_, fun d => ?_⟩⟩
  · simpa only [MvPolynomial.support, AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] using hp.1
  · simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; ac_sync

section Evaluation
variable [CommSemiring R] [CommSemiring S] [Rel σ] [Discrete σ]
  [Stable (0 : S)] [Stable (1 : S)] [Stable (@HAdd.hAdd S S S _)] [Stable (@HMul.hMul S S S _)]

instance : Stable (@eval₂ R S σ _ _) := by
  change Stable (fun (g : R →+* S) (x : σ → S) (p : MvPolynomial σ R) =>
    ∑ d ∈ p.support, g (p.coeff d) * ∏ i ∈ d.support, x i ^ d i)
  ac_sync

instance : Stable (@eval S σ _) := by
  refine ⟨fun M => ?_⟩
  change Sync M (fun _ (x : σ → S) => eval₂ (RingHom.id S) x)
  ac_sync

instance [Algebra R S] [Stable (algebraMap R S)] :
    Stable (@aeval R S σ _ _ _) := by
  refine ⟨fun M => ?_⟩
  change Sync M (fun _ (x : σ → S) => eval₂ (algebraMap R S) x)
  ac_sync

variable [Rigid S]

instance [Rel τ] [Discrete τ] :
    Stable (@rename σ τ S _) := by
  rw [funext (rename_eq_aeval (R := S) (σ := σ) (τ := τ))]
  ac_sync

omit [Rel σ] [Discrete σ] in
instance : Stable (@MvPolynomial.map R S σ _ _) := by
  let := plain σ
  rw [funext (map_eq_eval₂Hom_C_comp (R := R) (σ := σ) (S₁ := S))]
  refine ⟨fun M f hf => ?_⟩
  change Sync M (fun i => eval₂ (C.comp (f i)) (@X S σ _))
  have : Sync M (fun i => (@C S σ _).comp (f i)) := by
    change Sync M (fun i a => (@C S σ _) (f i a))
    ac_sync
  ac_sync

end Evaluation

instance [CommSemiring R] : Stable (algebraMap R R) := stable (RingHom.id R)

instance : Stable (algebraMap ℚ ℂ) := by
  exact ⟨fun M => constant (@Rat.cast ℂ _) M⟩

instance [Ring R] [Stable (@Int.cast R _)] : Stable (algebraMap ℤ R) := by
  exact ⟨fun M => constant (@Int.cast R _) M⟩

example : Stable (fun p : MvPolynomial ℕ ℚ =>
    ((p.map (algebraMap ℚ ℂ) + 2)^2).support : MvPolynomial ℕ ℚ → Finset (ℕ →₀ ℕ)) := by ac_sync

example : Stable (fun (x : ℕ → ℂ) (p : MvPolynomial ℕ ℚ) =>
    aeval x p) := by ac_sync

end OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps
