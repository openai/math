module

public import OAI.NumberTheory.Transcendence.Deep.N.Trace
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Quantitative trace-gap alternative

In an extension with an orthogonal basis, look at its two conjugate
legs and the diagonal idempotent. Raising that idempotent to the
p-th power gains a p in all mixed coefficients. If p-th powers
of the basis are sufficiently close to orthogonal, the idempotent
was therefore already small (in basis coordinates).

Here is how the premise can be met. Go up one step on the base,
where approximate p-th roots of scalars exist in the new field.
If neither dimension nor trace gap dropped significantly, the basis
remains close to orthogonal. Thus also the p-th powers are close over
the **original** field.

Combine with monotonicity. In a tower made of such steps the gap must
be small after O(log degree) steps, if base steps have bounded degree
(degree drop of the extension can only intervene O(log degree) times).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Ultrametric
open Module

namespace Cross

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ι) in
def pureIdx (p : ℕ) : Finset (ι → ℕ) := univ.image fun i => Pi.single i p

variable (ι) in
def mixed (p : ℕ) : Finset (ι → ℕ) := univ.piAntidiag p \ pureIdx ι p

variable {p : ℕ}

lemma sum_pow {R : Type*} [CommSemiring R] (hp : 0 < p) (f : ι → R) :
    (∑ i, f i)^p = (∑ i, f i ^ p) +
      ∑ k : mixed ι p, (Nat.multinomial univ k.val : R) * ∏ i, f i ^ k.val i := by
  have hsub : pureIdx ι p ⊆ univ.piAntidiag p := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    simp [mem_piAntidiag, Pi.single_apply]
  rw [sum_pow_eq_sum_piAntidiag, ← sum_sdiff hsub, add_comm]
  refine congrArg₂ _ ?_ ?_
  · unfold pureIdx
    rw [sum_image]
    · simp only [Nat.multinomial_single, Nat.cast_one, one_mul]
      apply sum_congr rfl
      intro i _
      rw [prod_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, pow_zero]
      · simp
    · intro i _ j _ h
      by_contra hne
      have h0 := congrFun h i
      dsimp only at h0
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
      exact hp.ne' h0
  · exact (sum_attach _ _).symm

lemma mixed_sum (k : mixed ι p) : ∑ i, k.val i = p :=
  (mem_piAntidiag.mp (mem_sdiff.mp k.property).1).1

lemma mixed_dvd (hp : p.Prime) (k : mixed ι p) : p ∣ Nat.multinomial univ k.val := by
  have hd : p ∣ (∏ i, (k.val i).factorial) * Nat.multinomial univ k.val := by
    rw [Nat.multinomial_spec, mixed_sum k]
    exact hp.dvd_factorial.mpr le_rfl
  refine (hp.dvd_mul.mp hd).resolve_left ?_
  intro h
  obtain ⟨i, -, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  apply (mem_sdiff.mp k.property).2
  refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
  have hsum : ∑ j : ι, (Pi.single i p : ι → ℕ) j = ∑ j, k.val j := by
    rw [mixed_sum]
    simp [Pi.single_apply]
  funext j
  refine ((sum_eq_sum_iff_of_le ?_).mp hsum) j (mem_univ _)
  intro j _
  rw [Pi.single_apply]
  split_ifs with e
  · subst j; exact hp.dvd_factorial.mp hi
  exact Nat.zero_le _

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

lemma norm_mixed (hp : p.Prime) (k : mixed ι p) (f : ι → L)
    {r : ℝ} (hf : ∀ i, ‖f i‖ ≤ r) :
    ‖(Nat.multinomial univ k.val : L) * ∏ i, f i ^ k.val i‖ ≤ ‖(p : L)‖ * r ^ p := by
  rw [norm_mul, norm_prod]
  refine mul_le_mul ?_ ?_ (prod_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  · obtain ⟨b, hb⟩ := mixed_dvd hp k
    rw [hb, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  · calc
      _ ≤ ∏ i, r ^ k.val i := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf i) _
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, mixed_sum k]

end Cross

variable {p : ℕ} {ι : Type*} [Fintype ι]

public theorem norm_sum_pow_sub {L : Type*} [NormedField L] [IsUltrametricDist L]
    (hp : p.Prime) {r : ℝ} (hr : 0 ≤ r) (f : ι → L) (hf : ∀ i, ‖f i‖ ≤ r) :
    ‖(∑ i, f i) ^ p - ∑ i, f i ^ p‖ ≤ ‖(p : L)‖ * r ^ p := by
  classical
  rw [Cross.sum_pow hp.pos, add_sub_cancel_left]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) fun k _ => Cross.norm_mixed hp k f hf

section Diagonal

open Finset Cross

variable {K L : Type*} [NontriviallyNormedField K] [NormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [DecidableEq ι]

private def pTerms (p : ℕ) (b : ι → L) : ι ⊕ mixed ι p → L
  | .inl i => b i ^ p
  | .inr k => Nat.multinomial univ k.val * ∏ i, b i ^ k.val i

private def pTerms' (p : ℕ) (b : ι → L) : ι ⊕ mixed ι p → L
  | .inl i => b i ^ p
  | .inr k => ∏ i, b i ^ k.val i

private lemma pTerms_reconstruction (hp : 0 < p) (b : Basis ι K L) (x : L) :
    ∑ j, Algebra.trace K L (pTerms' p b.traceDual j * x) • pTerms p b j = x := by
  classical
  let τ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  apply sum_trace_of_diagonal _ _ τ
  intro σ
  have h := Cross.sum_pow hp (fun i => τ (b i) * σ (b.traceDual i))
  rw [traceDual_diagonal] at h
  rw [Fintype.sum_sum_type]
  simp only [pTerms, pTerms', map_mul, map_natCast, map_prod, map_pow]
  rw [show (if σ = τ then 1 else 0 : AlgebraicClosure K) =
      (if σ = τ then 1 else 0 : AlgebraicClosure K) ^ p by
      split <;> simp [hp.ne'], h]
  simp only [mul_pow, prod_mul_distrib, mul_assoc]

variable [IsUltrametricDist L]

private lemma pTerms_mixed_cost (hp : p.Prime) {b : Basis ι K L} (hb : IsFrame K b 1)
    (k : mixed ι p) :
    ‖pTerms p b (.inr k)‖ * ‖pTerms' p b.traceDual (.inr k)‖ ≤
      ‖(p : L)‖ * traceGap K L ^ p := by
  rw [← norm_mul]
  simp only [pTerms, pTerms', mul_assoc, ← prod_mul_distrib, ← mul_pow]
  exact norm_mixed hp k (fun i => b i * b.traceDual i)
    (fun i => by rw [norm_mul, hb.mul_traceDual_eq])

end Diagonal

public lemma absorb {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
    {a c d : ℝ} {x y : V} (hc : 0 ≤ c) (hcd : c * d < 1)
    (hx : a ≤ c * ‖x‖) (hy : ‖x - y‖ ≤ d * a) :
    a ≤ c * ‖y‖ := by
  by_contra! h
  have ha := (mul_nonneg hc (norm_nonneg _)).trans_lt h
  have h₁ := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h₁
  rcases le_max_iff.mp h₁ with hz | hz
  · apply lt_irrefl a
    calc
      a ≤ c * (d * a) := hx.trans (mul_le_mul_of_nonneg_left (hz.trans hy) hc)
      _ < a := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left ha hcd
  · exact h.not_ge (hx.trans (mul_le_mul_of_nonneg_left hz hc))

variable {K L : Type*} [NontriviallyNormedField K] [NormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsUltrametricDist L]

/-- Idempotent test. -/
public theorem gap_of_frame_pow [CompleteSpace K] (hp : p.Prime)
    {b : Basis ι K L} (hb : IsFrame K b 1)
    {c : ℝ} (hc : 0 ≤ c) (hsmall : c * ‖(p : L)‖ < 1)
    (hpow : IsFrame K (fun i => b i ^ p) c) :
    traceGap K L ≤ c := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by rw [← finrank_eq_card_basis b]; exact finrank_pos)
  obtain ⟨i⟩ := hne
  let f := pTerms p b
  let g := pTerms' p b.traceDual
  let x := (b i * b.traceDual i) / (b.traceDual i ^ p)
  have hdi : b.traceDual i ^ p ≠ 0 := pow_ne_zero _ (b.traceDual.ne_zero i)
  have hxp : 0 < ‖x‖ :=
    norm_pos_iff.mpr (div_ne_zero (mul_ne_zero (b.ne_zero _) (b.traceDual.ne_zero _)) hdi)
  let a := fun j => Algebra.trace K L (g j * x)
  have hai : a (.inl i) = 1 := by
    change Algebra.trace K L (b.traceDual i ^ p * (_ / _)) = _
    rw [mul_div_cancel₀ _ hdi, b.trace_mul_traceDual, ite_eq_left rfl]
  have hrec : ∑ j, a j • f j = x := pTerms_reconstruction hp.pos b x
  have hbound := hpow.2 (fun j => a (.inl j)) i
  rw [hai, one_smul, norm_pow] at hbound
  have hval : traceGap K L ^ p * ‖x‖ = traceGap K L * ‖b i‖ ^ p := by
    simp only [x, norm_div, norm_mul, norm_pow, ← hb.mul_traceDual_eq i, mul_pow]
    have := b.traceDual.ne_zero i
    field_simp
  have hgap := one_le_traceGap K L
  have hg0 := zero_lt_one.trans_le hgap
  have hax : ‖b i‖ ^ p ≤ c * ‖x‖ := by
    refine absorb hc hsmall hbound ?_
    change ‖(∑ j, a (.inl j) • f (.inl j)) - x‖ ≤ _
    rw [Fintype.sum_sum_type] at hrec
    rw [← hrec, sub_add_cancel_left, norm_neg]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    intro k _
    apply (mul_le_mul_iff_right₀ hg0).mp
    rw [norm_smul, ← mul_assoc]
    calc
      _ ≤ ‖g (.inr k) * x‖ * ‖f (.inr k)‖ := mul_le_mul_of_nonneg_right
        (traceGap_mul_norm_trace_le K L _) (norm_nonneg _)
      _ = ‖f (.inr k)‖ * ‖g (.inr k)‖ * ‖x‖ := by rw [norm_mul]; ac_rfl
      _ ≤ _ := by
        rw [mul_left_comm (traceGap K L), ← hval, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (pTerms_mixed_cost hp hb k) hxp.le
  apply (mul_le_mul_iff_right₀ hg0).mp
  rw [← pow_two]
  apply (pow_le_pow_right₀ hgap hp.two_le).trans
  apply (mul_le_mul_iff_left₀ hxp).mp
  rw [hval, mul_assoc]
  exact mul_le_mul_of_nonneg_left hax hg0.le

public lemma norm_eq_close {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
    {δ : ℝ} (hδ : δ < 1) {x y : V} (h : ‖x - y‖ ≤ δ * ‖y‖) :
    ‖x‖ = ‖y‖ := by
  by_cases hy : y = 0
  · subst y; simp at h; simp [h]
  rw [← norm_neg y]
  apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
  rw [← sub_eq_add_neg, norm_neg]
  exact lt_of_lt_of_le (h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hy) hδ))
    (le_max_right _ _)

variable {K' L' : Type*} [NontriviallyNormedField K'] [NormedField L']
  [NormedAlgebra K' L'] [FiniteDimensional K' L'] [Algebra.IsSeparable K' L']
  [IsUltrametricDist L'] (S : Compositum K L K' L')

/--
Trace gap cannot plateau high if the next base field gives approximate p-th roots.
-/
public theorem gap_plateau
    [CompleteSpace K] [CompleteSpace K'] (hd : DiscreteValues K)
    (hp : p.Prime)
    {δ c : ℝ} (hpn : ‖(p : K)‖ ≤ δ)
    (hc : 1 ≤ c) (hsmall : c ^ p * δ < 1)
    (hroot : ∀ x : K, ∃ y : K', ‖y ^ p - S.base x‖ ≤ δ * ‖x‖)
    (hr : finrank K' L' = finrank K L)
    (hst : traceGap K L ≤ c * traceGap K' L') :
    traceGap K L ≤ c ^ p := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hpn
  have hδ' : δ < 1 := (le_mul_of_one_le_left hδ (one_le_pow₀ hc)).trans_lt hsmall
  have hc₀ := zero_le_one.trans hc
  have hp₁ : ‖(p : L)‖ ≤ δ := by rwa [← map_natCast (algebraMap K L), norm_algebraMap']
  have hp₂ : ‖(p : L')‖ ≤ δ := by rwa [← map_natCast S.map, S.norm_map]
  obtain ⟨b, hb⟩ := exists_basis K L le_rfl (fun _ => hd)
  have hcp := pow_nonneg hc₀ p
  refine gap_of_frame_pow hp hb hcp
    ((mul_le_mul_of_nonneg_left hp₁ hcp).trans_lt hsmall)
    ⟨fun i => pow_ne_zero _ (b.ne_zero i), ?_⟩
  intro a i
  choose y hy using fun j => hroot (a j)
  let f := fun j => a j • b j ^ p
  let g := fun j => y j • S.map (b j)
  have hfg j : ‖g j ^ p - S.map (f j)‖ ≤ δ * ‖f j‖ := by
    unfold f g
    rw [smul_pow, S.map_smul, map_pow, ← sub_smul, norm_smul, norm_pow, S.norm_map,
      norm_smul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hy j) (pow_nonneg (norm_nonneg _) _)
  have he j : ‖f j‖ = ‖g j‖ ^ p := by
    rw [← S.norm_map, ← norm_pow]
    exact (norm_eq_close hδ' (by rw [S.norm_map]; exact hfg j)).symm
  have : Nonempty (Fin (finrank K L)) := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun j => ‖g j‖)
  have hgj : ‖g j‖ ≤ c * ‖∑ l, g l‖ := by
    have hst' := S.stable_frame hb zero_lt_one hr y j
    rw [one_mul] at hst'
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le (one_le_traceGap K' L'))).mp
    have hv : ‖g j‖ = ‖y j‖ * ‖b j‖ := by unfold g; rw [norm_smul, S.norm_map]
    rw [hv]
    apply hst'.trans
    rw [← mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_right hst (norm_nonneg _)
  have hfj l : ‖f l‖ ≤ ‖g j‖ ^ p := (he l).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hj l) _)
  change ‖f i‖ ≤ c ^ p * ‖∑ l, f l‖
  apply (hfj i).trans
  have hx := pow_le_pow_left₀ (norm_nonneg _) hgj p
  rw [mul_pow, ← norm_pow (∑ l, g l)] at hx
  rw [← S.norm_map]
  apply absorb hcp hsmall hx
  rw [map_sum, ← sub_add_sub_cancel _ (∑ l, g l ^ p)]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  have hn := pow_nonneg (norm_nonneg (g j)) p
  apply max_le
  · exact (norm_sum_pow_sub hp (norm_nonneg _) g hj).trans
      (mul_le_mul_of_nonneg_right hp₂ hn)
  · rw [← Finset.sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hδ hn)
      (fun l _ => (hfg l).trans (mul_le_mul_of_nonneg_left (hfj l) hδ))

end OAI.NumberTheory.Transcendence.Ultrametric

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Ultrametric
open Module IntermediateField

section Tower

variable {K Ω : Type*} [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω]

namespace SubfieldInstances

scoped instance nt (F : IntermediateField K Ω) : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, hx.trans_le (norm_algebraMap' F x).ge⟩

scoped instance na (F : IntermediateField K Ω) : NormedAlgebra F Ω where
  norm_smul_le a x := (norm_mul (a : Ω) x).le

end SubfieldInstances

open scoped SubfieldInstances

/-- Relative quantities. -/
def degree {F E : IntermediateField K Ω} (h : F ≤ E) : ℕ := finrank F (extendScalars h)
def gap {F E : IntermediateField K Ω} (h : F ≤ E) : ℝ := traceGap F (extendScalars h)

namespace SubfieldInstances

scoped instance fd {F E : IntermediateField K Ω} [FiniteDimensional K E] (h : F ≤ E) :
    FiniteDimensional F (extendScalars h) := by
  have : FiniteDimensional K (extendScalars h) := ‹FiniteDimensional K E›
  exact FiniteDimensional.right K F _

scoped instance complete (E : IntermediateField K Ω) [CompleteSpace K] [FiniteDimensional K E] :
    CompleteSpace E := FiniteDimensional.complete K E

end SubfieldInstances
open scoped SubfieldInstances

variable {F F' E E' : IntermediateField K Ω}

theorem finrank_mul_degree (h : F ≤ E) :
    finrank K F * degree h = finrank K E :=
  Module.finrank_mul_finrank K F (extendScalars h)

theorem degree_pos [FiniteDimensional K E] (h : F ≤ E) : 0 < degree h :=
  finrank_pos (R := F) (M := extendScalars h)

/-- Base change in a square of subextensions. -/
def square (h : F ≤ E) (h' : F' ≤ E') (hf : F ≤ F') (he : E ≤ E') (hg : E' ≤ F' ⊔ E) :
    Compositum F (extendScalars h) F' (extendScalars h') := by
  let i : extendScalars h →+* extendScalars h' := (inclusion he).toRingHom
  refine ⟨(inclusion hf).toRingHom, i, fun _ => rfl, fun _ => rfl, ?_⟩
  let W := IntermediateField.adjoin F' (Set.range i)
  let W' := (IntermediateField.map (extendScalars h').val W)
  have s : E' ≤ W'.restrictScalars K := by
    apply hg.trans
    apply sup_le
    · intro x hx
      exact W'.algebraMap_mem ⟨x, hx⟩
    · intro x hx
      exact W.mem_map.mpr ⟨i ⟨x, hx⟩, subset_adjoin _ _ ⟨_, rfl⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, heq⟩ := W.mem_map.mp (show x.val ∈ W' from s x.property)
  have e : y = x := Subtype.ext heq
  exact e ▸ hy

theorem degree_square [FiniteDimensional K F] (h : F ≤ E) (h' : F' ≤ E')
    (hf : F ≤ F') (he : E ≤ E') :
    degree hf * degree h' = degree h * degree he := by
  apply mul_left_cancel₀ (finrank_pos (R := K) (M := F)).ne'
  rw [← mul_assoc, ← mul_assoc (finrank K F) (degree h)]
  repeat rw [finrank_mul_degree]

lemma DiscreteValues.finite [CompleteSpace K] [FiniteDimensional K Ω]
    [IsUltrametricDist Ω] (h : DiscreteValues K) :
    DiscreteValues Ω := by
  obtain ⟨b, hb⟩ := exists_basis K Ω le_rfl (fun _ => h)
  intro d hd
  obtain ⟨r, hr, hr'⟩ := hb.discrete h d hd
  exact ⟨r, hr, fun x => hr' ⟨x, by rw [b.span_eq]; exact Submodule.mem_top⟩⟩

variable [CompleteSpace K] [CharZero K] [IsUltrametricDist Ω]

variable {p : ℕ}

private lemma degree_drop {c : ℝ} {x y n m : ℕ} (hc : 0 ≤ c) (hn : 0 < n)
    (hdeg : c * (n - 1 : ℝ) ≤ n) (hr : y < x) (hsq : n * y = x * m) :
    c * y ≤ x := by
  have hr' : m < n := by
    refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le x)
    rw [← hsq, mul_comm x]
    exact Nat.mul_lt_mul_of_pos_left hr hn
  have hr'' : (m : ℝ) ≤ n - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hr'
  have hsq' : (n : ℝ) * y = x * m := by exact_mod_cast hsq
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n by exact_mod_cast hn)).mp
  rw [mul_left_comm, hsq', mul_left_comm c, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hr'' hc).trans hdeg) (Nat.cast_nonneg _)

private theorem step [FiniteDimensional K F] [FiniteDimensional K E]
    [FiniteDimensional K F'] [FiniteDimensional K E']
    (hd : DiscreteValues K) (hp : p.Prime) {δ c : ℝ} (hpn : ‖(p : K)‖ ≤ δ)
    (hc : 1 ≤ c) (hsmall : c ^ p * δ < 1)
    (h : F ≤ E) (h' : F' ≤ E') (hf : F ≤ F') (he : E ≤ E') (hg : E' ≤ F' ⊔ E)
    (hdeg : c * (degree hf - 1 : ℝ) ≤ degree hf)
    (hroot : ∀ x : Ω, x ∈ F → ∃ y ∈ F', ‖y ^ p - x‖ ≤ δ * ‖x‖)
    (hbad : c ^ p < gap h') :
    c ^ p < gap h ∧ c * (degree h' * gap h') ≤ degree h * gap h := by
  let S := square h h' hf he hg
  have hnum : gap h' ≤ gap h := S.traceGap_le
  have hbig := hbad.trans_le hnum
  refine ⟨hbig, ?_⟩
  have hc₀ := zero_le_one.trans hc
  rcases (show degree h' ≤ degree h from S.finrank_le).eq_or_lt with hr | hr
  · rw [hr, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    by_contra! hs
    apply hbig.not_ge
    apply gap_plateau S hd.finite hp _ hc hsmall _ hr hs.le
    · rw [← map_natCast (algebraMap K F)]
      exact (norm_algebraMap' F (p : K)).le.trans hpn
    · intro x
      obtain ⟨y, hy, hy'⟩ := hroot x x.property
      exact ⟨⟨y, hy⟩, hy'⟩
  rw [← mul_assoc]
  apply mul_le_mul _ hnum ((pow_nonneg hc₀ _).trans hbad.le) (Nat.cast_nonneg _)
  exact degree_drop hc₀ (degree_pos hf) hdeg hr (degree_square h h' hf he)

private theorem telescope {c a R : ℝ}
    (hc : 1 ≤ c) (ha : 1 ≤ a)
    (g d : ℕ → ℝ) (hd : ∀ i, 1 ≤ d i)
    (i j n : ℕ) (hij : i + n ≤ j)
    (hstep : ∀ k, i ≤ k → a < g (k+1) →
      a < g k ∧ c * (d (k+1) * g (k+1)) ≤ d k * g k)
    (hi : d i * g i ≤ R) (hn : R ≤ c ^ n) :
    g j ≤ a := by
  have hc₀ := zero_lt_one.trans_le hc
  by_contra! bad
  have hold : ∀ k, i ≤ k → a < g k → c ^ (k - i) * (d k * g k) ≤ R := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro; simpa using hi
    | succ k hk ih =>
      intro h
      obtain ⟨hlt, hle⟩ := hstep k hk h
      rw [show k.succ - i = k - i + 1 by omega, pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hle (pow_nonneg hc₀.le _)).trans (ih hlt)

  have hgt := ha.trans_lt bad
  have hgt' : 1 < d j * g j :=
    hgt.trans_le (le_mul_of_one_le_left (zero_le_one.trans hgt.le) (hd _))
  exact (lt_irrefl _) (((hold j (by omega) bad).trans (hn.trans
    (pow_le_pow_right₀ hc (show n ≤ j - i by omega)))).trans_lt
      (lt_mul_of_one_lt_right (pow_pos hc₀ _) hgt'))

private theorem chooseC (p q : ℕ) (δ : ℝ) (hδ : δ < 1) :
    ∃ c : ℝ, 1 < c ∧ c ^ p * δ < 1 ∧
      ∀ n : ℕ, n ≤ q → c * (n - 1 : ℝ) ≤ n := by
  have h₁ : Continuous (fun c : ℝ => c ^ p * δ) := (continuous_id.pow p).mul continuous_const
  have h₂ : Continuous (fun c : ℝ => c * (q - 1 : ℝ)) := continuous_id.mul continuous_const
  have e₁ : ∀ᶠ c in nhdsWithin (1 : ℝ) (Set.Ioi 1), c ^ p * δ < 1 :=
    h₁.continuousAt.continuousWithinAt (gt_mem_nhds (by simpa))
  have e₂ : ∀ᶠ c in nhdsWithin (1 : ℝ) (Set.Ioi 1), c * (q - 1 : ℝ) < q :=
    h₂.continuousAt.continuousWithinAt (gt_mem_nhds (by simp))
  have e₀ : ∀ᶠ c in nhdsWithin (1 : ℝ) (Set.Ioi 1), 1 < c := self_mem_nhdsWithin
  obtain ⟨c, hc, hc₁, hc₂⟩ := (e₀.and (e₁.and e₂)).exists
  refine ⟨c, hc, hc₁, fun n hn => ?_⟩
  have hnr : (n : ℝ) ≤ q := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_left hnr (sub_nonneg.mpr hc.le)]

def supGap (F J : IntermediateField K Ω) : ℝ :=
  gap (show F ≤ F ⊔ J from le_sup_left)

private def supDegree (F J : IntermediateField K Ω) : ℕ :=
  degree (show F ≤ F ⊔ J from le_sup_left)

omit [CompleteSpace K] [IsUltrametricDist Ω] in
private lemma base_bound (F J : IntermediateField K Ω)
    [FiniteDimensional K F] [FiniteDimensional K J]
    (hnorm : ∀ n : ℕ, 0 < n → 1 ≤ n * ‖(n : K)‖) :
    (supDegree F J : ℝ) * supGap F J ≤ (finrank K J : ℝ) * finrank K J := by
  have h : F ≤ F ⊔ J := le_sup_left
  have hdeg : degree h ≤ finrank K J := by
    apply Nat.le_of_mul_le_mul_left _ (finrank_pos (R := K) (M := F))
    rw [finrank_mul_degree h]
    exact finrank_sup_le _ _
  have hpos : 0 < ‖(degree h : F)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (degree_pos h).ne')
  have hgap : gap h ≤ degree h := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    apply le_trans (traceGap_mul_norm_finrank_le_one F (extendScalars h))
    rw [← map_natCast (algebraMap K F)]
    exact (hnorm _ (degree_pos h)).trans
      (mul_le_mul_of_nonneg_left (norm_algebraMap' F (degree h : K)).ge (Nat.cast_nonneg _))
  have hdeg' : (degree h : ℝ) ≤ finrank K J := by exact_mod_cast hdeg
  exact (mul_le_mul_of_nonneg_left (hgap.trans hdeg') (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hdeg' (Nat.cast_nonneg _))

/-- Finite depth bound (only boundedness version needed in paper 1, §N).

A tower with bounded step degrees supplying approximate p-th roots
uniformly. After adjoining the tower to an extension of log-degree
≤ n log b, the trace gap above the tower is bounded independently
of n, already from depth Dn on. The depth multiplier D and bound M
are uniform. -/
theorem bounded_traceGap_at_depth (hd : DiscreteValues K)
    (hnorm : ∀ n : ℕ, 0 < n → 1 ≤ n * ‖(n : K)‖)
    (hp : p.Prime) (δ : ℝ) (hpn : ‖(p : K)‖ ≤ δ) (hδ : δ < 1)
    (T : ℕ → IntermediateField K Ω) [∀ i, FiniteDimensional K (T i)]
    (hT : ∀ i, T i ≤ T (i + 1))
    (q : ℕ) (hq : ∀ i, degree (hT i) ≤ q)
    (i₀ : ℕ) (hroot : ∀ i ≥ i₀, ∀ x : Ω, x ∈ T i →
      ∃ y ∈ T (i+1), ‖y ^ p - x‖ ≤ δ * ‖x‖)
    (b : ℕ) :
    ∃ D : ℕ, ∃ M : ℝ, ∀ n : ℕ, 0 < n → ∀ j : ℕ, D * n ≤ j →
      ∀ J : IntermediateField K Ω, [FiniteDimensional K J] →
      finrank K J ≤ b ^ n → supGap (T j) J ≤ M := by
  obtain ⟨c, hc, hc₁, hc₂⟩ := chooseC p q δ hδ
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt ((b : ℝ) * b) hc
  refine ⟨i₀ + e, c ^ p, ?_⟩
  intro n hn j hj J _ hJ
  have hij : i₀ + e * n ≤ j := by
    apply le_trans _ hj
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn) _
  refine telescope hc.le (one_le_pow₀ hc.le)
    (fun k => supGap (T k) J) (fun k => supDegree (T k) J)
    ?_ _ _ _ hij ?_ (base_bound (T i₀) J hnorm) ?_
  · intro k
    exact_mod_cast (show 1 ≤ supDegree (T k) J from
      degree_pos (show T k ≤ T k ⊔ J from le_sup_left))
  · intro k hk
    exact step hd hp hpn hc.le hc₁ le_sup_left le_sup_left (hT k)
      (sup_le_sup (hT k) le_rfl)
      (sup_le le_sup_left (le_trans le_sup_right le_sup_right))
      (hc₂ _ (hq _)) (hroot k hk)
  · have hJ' : (finrank K J : ℝ) ≤ (b : ℝ)^n := by exact_mod_cast hJ
    apply (mul_self_le_mul_self (Nat.cast_nonneg _) hJ').trans
    rw [← mul_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) he.le _

end Tower

end OAI.NumberTheory.Transcendence.Ultrametric
