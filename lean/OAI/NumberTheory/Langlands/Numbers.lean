module

public import OAI.NumberTheory.Langlands.CompletelySplitBasic
public import OAI.NumberTheory.Langlands.WeilNumber
public import OAI.NumberTheory.Langlands.TraceSpectra

import OAI.NumberTheory.Langlands.CMComparison
import OAI.NumberTheory.Langlands.PrimeDiv

/-!
# Frobenius slopes and labels: number-theoretic ingredients

* Nondivisibility at a split coefficient prime detects a slope zero.
* At a split prime, if rationality is over a subfield of the base, the slopes
  of Weil numbers depend only on the selected CM embedding.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

lemma norm_q_padic (v : FinPlace F) (h : v.p.val = ℓ) :
    ‖(v.q : QpBar ℓ)‖ = (v.q : ℝ)⁻¹ := by
  rw [v.q_eq, h, Nat.cast_pow, Nat.cast_pow, norm_pow, norm_primeCast, inv_pow]

lemma padSlope_q {K : Type} [Field K] (v : FinPlace F) (h : v.p.val = ℓ)
    (P : K →+* QpBar ℓ) :
    padSlope v.q P v.q = 1 := by
  rw [padSlope, map_natCast, norm_q_padic v h, Real.log_inv, neg_neg,
    div_self (Real.log_pos (by exact_mod_cast v.one_lt_q)).ne']

lemma padSlope_nonneg_of_integer {K : Type} [Field K] (v : FinPlace F)
    (P : K →+* QpBar ℓ) {x : K} (hx : IsIntegral ℤ x) :
    0 ≤ padSlope v.q P x :=
  (padSlope_nonneg_iff P (by exact_mod_cast v.one_lt_q) x).mpr
    (norm_le_one_of_integer (hx.map P.toIntAlgHom))


local notation "k" => QpBar p

private lemma norm_sum_lt (P : k →+* QpBar ℓ) {s : Multiset k}
    (h : ∀ x ∈ s, ‖P x‖ < 1) : ‖P s.sum‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx])))

lemma exists_padSlope_zero (v : FinPlace F) (hq : v.q = v.p.val)
    {s : Multiset k} (hi : ∀ x ∈ s, IsIntegral ℤ x)
    (i : E →+* k)
    (hr : ∃ t, i t = s.sum)
    (hs : CompletelySplit E v.p)
    (hn : ¬IsIntegral ℤ (s.sum / v.q)) :
    ∃ P : k →+* QpBar v.p.val, ∃ x ∈ s, padSlope v.q P x = 0 := by
  obtain ⟨t, ht⟩ := hr
  rw [hq] at hn
  have hsum : IsIntegral ℤ s.sum := by
    exact (integralClosure ℤ k).multiset_sum_mem (fun x hx ↦ hi x hx)
  obtain ⟨P, hP⟩ := exists_unit_of_nondiv hsum (fun P ↦ by
    obtain ⟨j, e⟩ := CompletelySplit.iff_all_embed.mp hs (P.comp i)
    rw [← ht]
    exact ⟨j t, DFunLike.congr_fun e t⟩) hn
  refine ⟨P, ?_⟩
  by_contra! h
  refine hP.not_lt (norm_sum_lt P fun x hx ↦ ?_)
  exact (norm_le_one_of_integer ((hi x hx).map P.toIntAlgHom)).lt_of_ne (fun he ↦
    h x hx (by change ‖P x‖ = 1 at he; simp [padSlope, he]))

lemma exists_extension_emb {E' K : Type} [Field E'] [CharZero E'] [Field K] [IsAlgClosed K]
    (j : E' →+* F) (i : E' →+* K) :
    ∃ σ : F →+* K, σ.comp j = i := by
  let := j.toAlgebra
  let := i.toAlgebra
  have : FiniteDimensional E' F := FiniteDimensional.right ℚ E' F
  let σ : F →ₐ[E'] K := IsAlgClosed.lift
  exact ⟨σ.toRingHom, RingHom.ext σ.commutes⟩

variable {i : AlgClosure ℚ →+* QpBar p} {D : IntermediateField ℚ (AlgClosure ℚ)} {s : Multiset (QpBar p)}

lemma RootsOver.map_eq_of_agree (hr : RootsOver i D s)
    (P Q : k →+* QpBar ℓ) (h : ∀ x ∈ D, P (i x) = Q (i x)) :
    s.map P = s.map Q := by
  obtain ⟨j, hj⟩ := (embComp_bijective _ Q).2 (P.comp i)
  have he (x) : Q (j x) = P (i x) := DFunLike.congr_fun hj x
  obtain ⟨t, rfl, e⟩ := hr j (fun x hx ↦ Q.injective ((he x).trans (h x hx)))
  conv_rhs => rw [← e]
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ ↦ (he x).symm

lemma RootsOver.slopes_eq_cm [IsGalois ℚ F] (j : D →+* F)
    (hr : RootsOver i D s)
    (hm : ∀ x ∈ s, x ∈ maximalCM k)
    {v : FinPlace F} (hs : v.Split) (hv : v.p.val = ℓ)
    {P Q : k →+* QpBar ℓ}
    {τ σ : F →+* k} (ht : τ ∈ v.labelFiber P) (hu : σ ∈ v.labelFiber Q)
    (he : ∀ x ∈ maximalCM F, τ x = σ x) :
    s.map (padSlope v.q P) = s.map (padSlope v.q Q) := by
  obtain ⟨g, hg, ht'⟩ := exists_fixedCM_padic τ σ he
  have e : P.comp τ = Q.comp σ := hs.emb_eq hv
    ((v.mem_labelFiber ..).mp ht) ((v.mem_labelFiber ..).mp hu)
  have em : s.map P = s.map (Q.comp g.toRingHom) := by
    apply hr.map_eq_of_agree
    obtain ⟨μ, hμ⟩ := exists_extension_emb j (i.comp D.val.toRingHom)
    obtain ⟨f, rfl⟩ := exists_automorphism_comp τ μ
    intro x hx
    have h : τ (f (j ⟨x, hx⟩)) = i x := DFunLike.congr_fun hμ ⟨x, hx⟩
    rw [← h]
    change _ = Q (g _)
    rw [ht']
    exact DFunLike.congr_fun e _
  have e' : s.map P = s.map Q := em.trans (Multiset.map_congr rfl fun x hx ↦
    congrArg Q (hg x (hm x hx)))
  have := congrArg (Multiset.map fun x ↦ -Real.log ‖x‖ / Real.log v.q) e'
  rw [Multiset.map_map, Multiset.map_map] at this
  exact this

end OAI.NumberTheory.Langlands
