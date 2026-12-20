module

public import OAI.NumberTheory.ShaAV.NN.ConeHeight
import OAI.NumberTheory.ShaAV.PV.Forms
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Basepoint-free linear parameters

Intersect the denominator hyperplane successively by g further rational
hyperplanes. Avoid finitely many bad loci at each step. Simultaneously
cut the tangent space at 0.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MvPolynomial Module

namespace SAV.NN.Cone

variable (X : AV)

def lin (r : X.ι → ℂ) : MvPolynomial X.ι ℂ :=
  ∑ i, C (r i) * MvPolynomial.X i

lemma lin_hom (r : X.ι → ℂ) : (lin X r).IsHomogeneous 1 :=
  (homogeneousSubmodule _ _ _).sum_mem fun _ _ => (isHomogeneous_X ..).C_mul _

lemma lin_eval (r v : X.ι → ℂ) : (lin X r).eval v = r ⬝ᵥ v := by
  simp [lin, dotProduct]

private def row (r : X.ι → ℚ) (i : X.ι) : ℂ := r i

private lemma choose_row (s : Set (X.ι → ℂ)) (hs : s.Finite) :
    ∃ r, ∀ v ∈ s, v ≠ 0 → row X r ⬝ᵥ v ≠ 0 := by
  have : Finite s := hs
  let f (v : X.ι → ℂ) : (X.ι → ℚ) →ₗ[ℚ] ℂ := {
    toFun := fun r => row X r ⬝ᵥ v
    map_add' := by simp [row, dotProduct, add_mul, Finset.sum_add_distrib]
    map_smul' := by simp [row, dotProduct, mul_assoc, Rat.smul_def, Finset.mul_sum] }
  let k (v : {v : s // v.val ≠ 0}) := LinearMap.ker (f v.val.val)
  have hk (v) : k v ≠ ⊤ := by
    intro h
    apply v.property
    funext i
    have : Pi.single i 1 ∈ k v := h.symm ▸ Submodule.mem_top
    change row X (Pi.single i 1) ⬝ᵥ v.val.val = 0 at this
    simpa [row, dotProduct, Pi.single_apply, apply_ite (fun a : ℚ => (a : ℂ)), ite_mul] using this
  obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top k hk
  exact ⟨r, fun v hv hv' => hr ⟨⟨v, hv⟩, hv'⟩⟩

private lemma choose_rows (n : ℕ) (T : Submodule ℂ (X.ι → ℂ)) (ht : finrank ℂ T ≤ n)
    (I : Ideal (R X)) :
    ∃ r : Fin n → X.ι → ℚ,
      (∀ v ∈ T, (∀ i, row X (r i) ⬝ᵥ v = 0) → v = 0) ∧
      ∀ x (p : Ideal (R X)), p.IsPrime → p ≤ m (X.liftComplex x) → I ≤ p →
        (∀ i, mk X (lin X (row X (r i))) ∈ p) →
        ∃ q : Ideal (R X), q.IsPrime ∧ I ≤ q ∧ q ≤ p ∧ q.height + n ≤ p.height := by
  induction n generalizing T I with
  | zero =>
    rw [Nat.le_zero, Submodule.finrank_eq_zero] at ht
    subst T
    exact ⟨0, fun _ h _ => h, fun _ p hp _ h _ => ⟨p, hp, h, le_rfl, by simp⟩⟩
  | succ n ih =>
    let s := {p ∈ I.minimalPrimes | ∃ x, p ≤ m (X.liftComplex x)}
    have hs : s.Finite := (I.finite_minimalPrimes_of_isNoetherianRing _).sep _
    choose y hy using fun p : s => p.property.2
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ T, T ≠ ⊥ → v ≠ 0 := by
      by_cases h : T = ⊥
      · exact ⟨0, T.zero_mem, fun h' => (h' h).elim⟩
      · obtain ⟨v, h₁, h₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
        exact ⟨v, h₁, fun _ => h₂⟩
    have : Finite s := hs
    obtain ⟨a, ha⟩ := choose_row X (insert v (Set.range (X.coord ∘ y)))
      ((Set.finite_range _).insert _)
    let f : (X.ι → ℂ) →ₗ[ℂ] ℂ := {
      toFun := (row X a ⬝ᵥ ·)
      map_add' := dotProduct_add _
      map_smul' := fun _ _ => dotProduct_smul .. }
    have ht' : finrank ℂ ↥(T ⊓ LinearMap.ker f) ≤ n := by
      by_cases h : T = ⊥
      · have : T ⊓ LinearMap.ker f = ⊥ := bot_unique (inf_le_left.trans h.le)
        rw [Submodule.finrank_eq_zero.mpr this]
        exact Nat.zero_le _
      · apply Nat.le_of_lt_succ
        refine lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt ⟨inf_le_left, ?_⟩) ht
        exact fun e => ha v (Set.mem_insert ..) (hv' h) (e hv).2
    let b := mk X (lin X (row X a))
    obtain ⟨r, hsep, hp⟩ := ih _ ht' (I ⊔ Ideal.span {b})
    refine ⟨Fin.cons a r, fun w hw h => hsep w ⟨hw, ?_⟩ (fun i => ?_), ?_⟩
    · exact h 0
    · simpa using h i.succ
    intro x p hp' hpx hIp h
    have hb : b ∈ p := h 0
    obtain ⟨q, hq, hIq, hqp, hle⟩ := hp x p hp' hpx
      (sup_le hIp ((Ideal.span_singleton_le_iff_mem _).mpr hb)) (fun i => by simpa using h i.succ)
    obtain ⟨q', hq', hqq⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hIq)
    have := hq'.1.1
    refine ⟨q', this, hq'.1.2, hqq.trans hqp, ?_⟩
    rw [Nat.cast_succ, add_comm _ (1 : ℕ∞), ← add_assoc]
    refine le_trans (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime
      ⟨hqq, fun hqq' => ?_⟩) _) hle
    let z : s := ⟨q', hq', x, hqq.trans (hqp.trans hpx)⟩
    apply ha (X.coord (y z)) (Set.mem_insert_of_mem _ (show _ ∈ Set.range (X.coord ∘ y) from ⟨z, rfl⟩))
    · intro hz
      simpa using congrFun hz (X.lead (y z))
    · rw [← lin_eval, ← point_eval]
      exact hy z (hqq' ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hIq)))

lemma select [SmoothKit] :
    ∃ p : X.Params, (∀ F : OAI.NumberTheory.ShaFiniteness.Amb, X.Defined F → p.Defined F) ∧
      ∀ x, X.coord x X.den = 0 → ∃ i, p.mat i ⬝ᵥ X.coord x ≠ 0 := by
  let f := (MvPolynomial.X X.den : MvPolynomial X.ι ℂ)
  have hf : f.IsHomogeneous 1 := isHomogeneous_X ..
  have hne : X.ev f ≠ 0 := by
    intro h
    have := congrFun h 0
    rw [X.ev_apply] at this
    simp [f] at this
  obtain ⟨r, hs, hp⟩ := choose_rows X X.g (X.tangent 0 X.den) le_rfl (Ideal.span {mk X f})
  let mat i := row X (r i) - Pi.single X.den (row X (r i) ⬝ᵥ X.coord 0)
  have hm i (v : X.ι → ℂ) (hv : v X.den = 0) : mat i ⬝ᵥ v = row X (r i) ⬝ᵥ v := by
    simp [mat, sub_dotProduct, hv]
  let p : X.Params := {
    mat := mat
    center := fun i => show mat i ⬝ᵥ X.coord 0 = 0 by simp [mat, sub_dotProduct]
    sep := fun v hv h => hs v hv fun i => (hm i v hv.1).symm.trans (h i) }
  refine ⟨p, ?_, ?_⟩
  · intro F hF i j
    change mat i j ∈ F
    refine F.sub_mem (F.algebraMap_mem (r i j)) ?_
    rw [Pi.single_apply]
    split
    · exact sum_mem fun k _ => F.mul_mem (F.algebraMap_mem (r i k)) (hF.rat_zero k)
    · exact F.zero_mem
  intro x hx
  by_contra! h
  obtain ⟨q, hq, hlt, hh⟩ := exists_lt (X.liftComplex x)
  have hfq : mk X f ∈ q := by
    apply hh hf
    change eval _ _ = 0
    rwa [point_eval, eval_X]
  have hiq i : mk X (lin X (row X (r i))) ∈ q := by
    apply hh (lin_hom ..)
    change eval _ _ = 0
    rw [point_eval, lin_eval, ← hm _ _ hx]
    exact h i
  obtain ⟨q', _, hq', _, hle⟩ :=
    hp x q hq hlt.le ((Ideal.span_singleton_le_iff_mem _).mpr hfq) hiq
  have hl := one_le_height hf hne ((Ideal.span_singleton_le_iff_mem _).mp hq')
  have : (1 : ℕ∞) + X.g + 1 ≤ X.g + 1 :=
    (add_le_add_left ((add_le_add_left hl _).trans hle) _).trans
      ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans (point_height x))
  have : 1 + X.g + 1 ≤ X.g + 1 := by exact_mod_cast this
  omega

end SAV.NN.Cone
