module

public import OAI.NumberTheory.ShaAV.NN.Cone
import OAI.NumberTheory.ShaAV.Smooth.DPol
import OAI.NumberTheory.ShaAV.PV.Homogeneous
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Point ideal height bound via tangent space
-/

public section
set_option autoImplicit false

open MvPolynomial Module

namespace SAV.NN.Cone

lemma exists_sep {ι : Type} [Finite ι] (S : Submodule ℂ (ι → ℂ)) :
    ∃ t : Finset ι, t.card ≤ finrank ℂ S ∧
      ∀ v ∈ S, (∀ i ∈ t, (v : ι → ℂ) i = 0) → v = 0 := by
  classical
  induction hn : finrank ℂ S using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : ∀ v ∈ S, (v : ι → ℂ) = 0
    · exact ⟨∅, by simp, fun v hv _ => h v hv⟩
    push Not at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    let T := S ⊓ LinearMap.ker (LinearMap.proj i)
    have hT : finrank ℂ T < n := by
      rw [← hn]
      exact Submodule.finrank_lt_finrank_of_lt ⟨inf_le_left, fun hh => hi (hh hv).2⟩
    obtain ⟨t, ht, he⟩ := ih _ hT T rfl
    exact ⟨insert i t, (Finset.card_insert_le _ _).trans (by omega),
      fun w hw hz => he w ⟨hw, hz i (by simp)⟩ fun j hj => hz j (by simp [hj])⟩

open scoped Pointwise in
private lemma minimal {A : Type} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [hp : p.IsPrime] (I : Ideal A) (hI : I ≤ p) (hle : p ≤ I ⊔ p*p) :
    p ∈ I.minimalPrimes := by
  obtain ⟨r, hr, h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := p) (IsNoetherian.noetherian p) le_rfl hle
  refine ⟨⟨hp, hI⟩, fun q hq hqp a ha => ?_⟩
  have : r * a ∈ q := hq.2 (h (Submodule.smul_mem_pointwise_smul _ _ _ ha))
  refine (hq.1.mem_or_mem this).resolve_left fun hf => ?_
  have := p.sub_mem (hqp hf) hr
  rw [sub_sub_cancel] at this
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr this)

variable {X : AV} (x : X)

private noncomputable def δ (f : MvPolynomial X.ι ℂ) : R X :=
  mk X f - algebraMap ℂ (R X) (f.eval (X.coord x))

lemma point_eval (f : MvPolynomial X.ι ℂ) :
    eval (X.liftComplex x) (mk X f) = f.eval (X.coord x) := by
  rw [eval_mk, aeval_eq_eval]; rfl

private lemma δ_mem (f : MvPolynomial X.ι ℂ) : δ x f ∈ m (X.liftComplex x) := by
  change eval _ _ = 0
  rw [δ, map_sub, point_eval, AlgHom.commutes]
  exact sub_self _

private lemma dual_delta (φ : Dual ℂ (R X))
    (hφ : ∀ a ∈ m (X.liftComplex x) * m (X.liftComplex x), φ a = 0)
    (f : MvPolynomial X.ι ℂ) :
    φ (δ x f) = dPol f (X.coord x) (fun i => φ (δ x (MvPolynomial.X i))) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [δ, eval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self, map_zero]
    exact (dPol_C ..).symm
  | add f g ih jh =>
    have e : δ x (f + g) = δ x f + δ x g := by
      simp only [δ, map_add]
      ring
    rw [e, map_add, ih, jh, dPol_add]
  | mul_X f i ih =>
    let g : MvPolynomial X.ι ℂ := MvPolynomial.X i
    have e : δ x (f * g) =
        (f.eval (X.coord x)) • δ x g +
        (g.eval (X.coord x)) • δ x f + δ x f * δ x g := by
      have hsm (c : ℂ) (a : R X) : c • a = algebraMap ℂ (R X) c * a := Algebra.smul_def c a
      rw [hsm, hsm]
      simp only [δ, map_mul]
      ring
    rw [dPol_mul, dPol_X, e, map_add,
      hφ _ (Ideal.mul_mem_mul (δ_mem ..) (δ_mem ..)),
      add_zero, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ih]

lemma point_height [SmoothKit] : (m (X.liftComplex x)).height ≤ X.g + 1 := by
  classical
  let p := m (X.liftComplex x)
  obtain ⟨t, ht, hs⟩ := exists_sep (X.tangent x (X.lead x))
  rw [X.finrank_tangent (by simp)] at ht
  let s := (insert (X.lead x) t).image (fun i => δ x (MvPolynomial.X i))
  have hc : s.card ≤ X.g + 1 := Finset.card_image_le.trans
    ((Finset.card_insert_le ..).trans (Nat.add_le_add_right ht _))
  let I := Ideal.span (s : Set (R X))
  refine le_trans (b := (s.card : ℕ∞)) ?_ (by exact_mod_cast hc)
  apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
  apply minimal p I
  · refine Ideal.span_le.mpr fun a ha => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact δ_mem ..
  intro a ha
  change a ∈ (I ⊔ p*p : Ideal (R X)).restrictScalars ℂ
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := (I ⊔ p*p : Ideal (R X)).restrictScalars ℂ), Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  have hd := dual_delta x φ (fun b hb => hφ b ((show p*p ≤ I ⊔ p*p from le_sup_right) hb))
  let v := fun i => φ (δ x (MvPolynomial.X i))
  have hv (i) (hi : i ∈ insert (X.lead x) t) : v i = 0 :=
    hφ _ ((show I ≤ I ⊔ p*p from le_sup_left) (Ideal.subset_span (Finset.mem_image_of_mem _ hi)))
  have htang : v ∈ X.tangent x (X.lead x) := by
    refine ⟨hv _ (by simp), fun d f hf hzero => ?_⟩
    have hz : mk X f = 0 := by
      rw [mk_eq_zero, PV.mem_I_cone]
      intro y c
      rw [hf.eval_smul, hzero, mul_zero]
    rw [← hd, δ, hz, hzero, map_zero, sub_zero, map_zero]
  have hv0 := hs v htang (fun i hi => hv i (by simp [hi]))
  obtain ⟨f, rfl⟩ := mk_surjective a
  have he : f.eval (X.coord x) = 0 := (point_eval x f).symm.trans ha
  simpa only [δ, he, map_zero, sub_zero] using
    (hd f).trans (show dPol f _ v = 0 by rw [hv0, map_zero])

lemma height_le [SmoothKit] {S : Type} [CommRing S] [Algebra ℂ S] [Aug S] (ξ : X.Inf S) :
    (m ξ).height ≤ X.g + 1 :=
  (Ideal.height_mono (le_base ξ)).trans (point_height _)

end SAV.NN.Cone
