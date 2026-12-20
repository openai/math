module

public import OAI.NumberTheory.ShaAV.PV.Coord
public import OAI.NumberTheory.ShaAV.Smooth.DPol
import OAI.NumberTheory.ShaAV.AG.CI.Macaulay

/-!
# Matrix trick for a separator

Consider an ideal with a transverse zero `x`, where transversality can be
tested on elements of degree at most `d+1`. We construct a homogeneous
separator of degree (number of variables) times `d`, which takes value one
at `x` but annihilates (modulo the ideal) any homogeneous polynomial vanishing
at `x`. It's a determinant whose entries come from expanding the equations
in terms of the coordinate differences from `x`.
-/

@[expose] public section
noncomputable section

namespace SAV.CI

open MvPolynomial

variable {σ : Type*} {x : σ → ℂ} {s : σ}

def diff (x : σ → ℂ) (s j : σ) : MvPolynomial σ ℂ := X j - C (x j) * X s

lemma homogeneous_diff (x : σ → ℂ) (s j : σ) :
    (diff x s j).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)

lemma mem_span_diff (s : σ) {d : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous d) (he : eval x p = 0) :
    p ∈ Ideal.span (Set.range (diff x s)) := by
  let q := Ideal.Quotient.mk (Ideal.span (Set.range (diff x s)))
  let g := q.comp C
  have h : q = (eval (q (X s) • (g ∘ x))).comp (map g) := by
    ext j
    · simp [g]
    · rw [RingHom.comp_apply, map_X, eval_X, Pi.smul_apply, smul_eq_mul, mul_comm]
      change _ = q (C (x j)) * _
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [h, RingHom.comp_apply, (hp.map g).eval_smul, ← map_eval, he, map_zero, mul_zero]

variable [Fintype σ]

lemma expand_diff (s : σ) {d : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous (d + 1)) (he : eval x p = 0) :
    ∃ w : σ → MvPolynomial σ ℂ, (∀ j, (w j).IsHomogeneous d) ∧ w ⬝ᵥ diff x s = p := by
  classical
  refine hom_induction (homogeneous_diff x s) hp (mem_span_diff s hp he)
    ⟨0, fun _ => isHomogeneous_zero .., zero_dotProduct _⟩ ?_ ?_
  · rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v+w, fun i => (hv i).add (hw i), add_dotProduct ..⟩
  · intro i n q hn hq
    obtain rfl : n = d := by omega
    refine ⟨Pi.single i q, fun j => ?_, by simp⟩
    rw [Pi.single_apply]
    split
    · exact hq
    · exact isHomogeneous_zero ..

private lemma top_of_dual (S : Submodule ℂ (σ → ℂ))
    (h : ∀ v, (∀ w ∈ S, w ⬝ᵥ v = 0) → v = 0) : S = ⊤ := by
  classical
  by_contra hs
  obtain ⟨f, hf, hS⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hs)
  let v (i : σ) := f (Pi.single i 1)
  have he (w : σ → ℂ) : f w = w ⬝ᵥ v := by
    have he : w = ∑ i, w i • Pi.single i 1 := by
      funext j
      simp [Pi.single_apply]
    conv_lhs => rw [he, map_sum]
    simp [dotProduct, v]
  have hv : v = 0 := h v fun w hw => (he w).symm.trans (hS hw)
  exact hf (LinearMap.ext fun w => by simp [he, hv])

variable {J : Ideal (MvPolynomial σ ℂ)} {d : ℕ}

lemma separator_of_dual
    (h : ∀ v : σ → ℂ, (∀ w : σ → MvPolynomial σ ℂ,
      (∀ j, (w j).IsHomogeneous d) → w ⬝ᵥ diff x s ∈ J →
      (eval x ∘ w) ⬝ᵥ v = 0) → v = 0) :
    ∃ b : MvPolynomial σ ℂ,
      b.IsHomogeneous (Fintype.card σ * d) ∧ eval x b = 1 ∧
      ∀ {n} {p : MvPolynomial σ ℂ}, p.IsHomogeneous n → eval x p = 0 → p * b ∈ J := by
  classical
  let S : Submodule ℂ (σ → ℂ) := {
    carrier := {u | ∃ w : σ → MvPolynomial σ ℂ, (∀ j, (w j).IsHomogeneous d) ∧
      w ⬝ᵥ diff x s ∈ J ∧ eval x ∘ w = u}
    zero_mem' := ⟨0, fun _ => isHomogeneous_zero .., by simp, by ext; simp⟩
    add_mem' := by
      rintro _ _ ⟨v,hv,hv',rfl⟩ ⟨w,hw,hw',rfl⟩
      refine ⟨v+w, fun i => (hv i).add (hw i), ?_, by ext; simp⟩
      rw [add_dotProduct]
      exact add_mem hv' hw'
    smul_mem' := by
      rintro c _ ⟨w,hw,hw',rfl⟩
      refine ⟨(C c : MvPolynomial σ ℂ) • w, fun i => (hw i).C_mul c, ?_, by ext; simp⟩
      rw [smul_dotProduct]
      exact J.smul_mem _ hw' }
  have hS : S = ⊤ := top_of_dual S fun v hv =>
    h v fun w hw hJ => hv _ ⟨w, hw, hJ, rfl⟩
  have hr (i : σ) := show (1 : Matrix σ σ ℂ) i ∈ S from hS.symm ▸ Submodule.mem_top
  change ∀ i, ∃ w, _ at hr
  choose W hW hJ he using hr
  let M := Matrix.of W
  refine ⟨M.det, ?_, ?_, ?_⟩
  · rw [Matrix.det_apply']
    refine IsHomogeneous.sum _ _ _ fun π _ => ?_
    rw [← map_intCast (C (R := ℂ) (σ := σ))]
    apply IsHomogeneous.C_mul
    simpa using IsHomogeneous.prod Finset.univ (fun i => M (π i) i) (fun _ => d)
      (fun i _ => hW _ i)
  · have he' : (eval x).mapMatrix M = 1 := Matrix.ext fun i j => congrFun (he i) j
    rw [RingHom.map_det, he', Matrix.det_one]
  · intro n p hp he
    have hmem := mem_span_diff s hp he
    clear hp he
    induction hmem using Submodule.span_induction with
    | mem p h =>
      obtain ⟨i,rfl⟩ := h
      rw [adj_mul_expand]
      exact sum_mem fun j _ => J.mul_mem_right _ (hJ j)
    | zero => simp
    | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
    | smul _ _ _ a => rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left _ a

private lemma dPol_sum {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (v : σ → ℂ) :
    dPol (∑ i ∈ t, f i) x v = ∑ i ∈ t, dPol (f i) x v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [dPol_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, dPol_add, ih, Finset.sum_insert hi]

lemma dPol_expansion (hx : x s = 1) (w : σ → MvPolynomial σ ℂ)
    {v : σ → ℂ} (hv : v s = 0) :
    dPol (w ⬝ᵥ diff x s) x v = (eval x ∘ w) ⬝ᵥ v := by
  rw [dotProduct, dotProduct, dPol_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dPol_mul, diff, dPol_sub, dPol_X, dPol_C, hv, hx]

/-- Existence of a strong separator given a finite-degree tangent test. -/
lemma separator (hx : x s = 1)
    (ht : ∀ v : σ → ℂ, v s = 0 →
      (∀ {n} {p : MvPolynomial σ ℂ}, n ≤ d + 1 → p.IsHomogeneous n →
        p ∈ J → eval x p = 0 → dPol p x v = 0) → v = 0) :
    ∃ b : MvPolynomial σ ℂ,
      b.IsHomogeneous (Fintype.card σ * d) ∧ eval x b = 1 ∧
      ∀ {n} {p : MvPolynomial σ ℂ}, p.IsHomogeneous n → eval x p = 0 → p * b ∈ J := by
  classical
  refine separator_of_dual (s := s) fun v hv => ?_
  have vs : v s = 0 := by
    let w : σ → MvPolynomial σ ℂ := Pi.single s (X s ^ d)
    have hz : diff x s s = 0 := by simp [diff, hx]
    have he : eval x ∘ w = Pi.single s 1 := by
      funext j
      by_cases h : j = s <;> simp [w, h, hx]
    have wh (j) : (w j).IsHomogeneous d := by
      unfold w
      rw [Pi.single_apply]
      split
      · exact isHomogeneous_X_pow ..
      · exact isHomogeneous_zero ..
    have hw := hv w wh (by simp [w, hz])
    rwa [he, single_dotProduct, one_mul] at hw
  refine ht v vs fun {n p} hn hp hJ he => ?_
  let q : MvPolynomial σ ℂ := X s ^ (d + 1 - n)
  have qe : eval x q = 1 := by simp [q, hx]
  have hh : (q * p).IsHomogeneous (d + 1) := by
    simpa only [Nat.sub_add_cancel hn] using (isHomogeneous_X_pow s (d + 1 - n)).mul hp
  obtain ⟨w, hw, hw'⟩ := expand_diff (x := x) s hh (by rw [map_mul, he, mul_zero])
  have hz := hv w hw (hw'.symm ▸ J.mul_mem_left q hJ)
  rwa [← dPol_expansion hx w vs, hw', dPol_mul, qe, he, one_mul, zero_mul, add_zero] at hz

end SAV.CI
