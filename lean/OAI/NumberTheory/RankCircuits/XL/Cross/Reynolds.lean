module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Columns

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

/-! ## Transversal operations -/

section

variable {G : Type} [Group G] {U V : Subgroup G}
    {ι κ : Type} {g : ι → G} {k : κ → G}

theorem compose_reps (le : V ≤ U) (r : Reps U V g) (s : Reps Set.univ U k) :
    Reps Set.univ V (fun ij : ι × κ => k ij.2 * g ij.1) where
  mem _ := trivial
  cover x hx := by
    obtain ⟨j,hj⟩ := s.cover x hx
    obtain ⟨i,hi⟩ := r.cover _ hj
    exact ⟨(i,j), by rwa [mul_inv_rev, mul_assoc]⟩
  unique := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ e
    change (k j * g i)⁻¹ * (k j' * g i') ∈ V at e
    have h := le e
    rw [mul_inv_rev, ← mul_assoc, U.mul_mem_cancel_right (r.mem i'),
      mul_assoc, U.mul_mem_cancel_left (U.inv_mem (r.mem i))] at h
    cases s.unique _ _ h
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at e
    cases r.unique _ _ e
    rfl

theorem inverse_reps (r : Reps U V g) (norm : U ≤ Subgroup.normalizer (V : Set G)) :
    Reps U V (fun i => (g i)⁻¹) where
  mem i := U.inv_mem (r.mem i)
  cover x hx := by
    obtain ⟨i,hi⟩ := r.cover x⁻¹ (U.inv_mem hx)
    use i
    rwa [inv_inv, Subgroup.mem_normalizer_iff'.mp (norm hx), ← V.inv_mem_iff, mul_inv_rev]
  unique i j e := by
    rw [inv_inv, Subgroup.mem_normalizer_iff'.mp (norm (U.inv_mem (r.mem j)))] at e
    exact (r.unique j i e).symm

theorem right_reps (r : Reps U V g) (norm : U ≤ Subgroup.normalizer (V : Set G))
    {a : G} (ha : a ∈ U) : Reps U V (fun i => g i * a) := by
  simpa using inverse_reps ((inverse_reps r norm).left (U.inv_mem ha)) norm

end

variable {U V : Level}

theorem normalizes_ka (n : U.Normalizes V) :
    U.ka ≤ Subgroup.normalizer (V.ka : Set KA) := by
  intro a ha
  rw [Level.mem_ka] at ha
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [Level.mem_ka, Level.mem_ka]
  exact forall_congr' fun q => Subgroup.mem_normalizer_iff.mp (n q (ha q)) _

theorem normalizes_ga (n : U.Normalizes V) :
    U.ga ≤ Subgroup.normalizer (V.ga : Set GA) :=
  (Subgroup.map_mono (normalizes_ka n)).trans (Subgroup.le_normalizer_map ig)

/-! ## Divisibility and Reynolds -/

namespace Columns

variable {p : Primes} {t : Primes → ℤ_[p]}
  (C : Columns p t)

include C

theorem divisible (hu : TameLevel p U) (m : ℕ)
    {s : SymH p t} (hs : Fixed U s) :
    ∃ y, Fixed U y ∧ (p.val ^ m : ℕ) • y = s := by
  obtain ⟨κ,_,k,r⟩ := compact_reps hu.good
  have ne : ((p.val ^ m : ℕ) : ℤ_[p]) ≠ 0 := by simp [p.property.ne_zero]
  choose b hb using fun j => Divs.divisible p _ ne (jumpN p (k j) s)
  refine ⟨∑ j, C.put hu (edge (k j)) (b j), Fixed.fintype_sum (fun _ => C.fixed _ _ _), ?_⟩
  simp only [← Nat.cast_smul_eq_nsmul ℤ_[p], Finset.smul_sum, ← map_smul, hb]
  exact C.expansion hu r hs

variable {ι : Type} [Fintype ι] {g : ι → KA}

/-- In fine-level reconstruction, group terms according to the representative
in U mod V. Up to conjugation, each group gives the same partial operator. -/
theorem reynolds_inv (hu : TameLevel p U) (hv : TameLevel p V)
    (le : V ≤ U) (norm : U.Normalizes V) (r : Reps U.ka V.ka g) :
    ∃ e : Module.End ℤ_[p] (SymH p t),
      (∀ x, Fixed V (e x)) ∧
      ∀ x, Fixed V x → ∑ i, (ig (g i))⁻¹ • e (ig (g i) • x) = x := by
  obtain ⟨κ,_,k,s⟩ := compact_reps hu.good
  refine ⟨∑ j, (C.put hv (edge (k j))).comp (jumpN p (k j)), fun x => ?_, fun x hx => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact Fixed.fintype_sum (fun _ => C.fixed _ _ _)
  refine Eq.trans ?_ (C.expansion hv (compose_reps (Level.ka_mono le) r s) hx)
  rw [Fintype.sum_prod_type]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : ig (g i) ∈ U.ga := ⟨_, r.mem i, rfl⟩
  have hi' := U.ga.inv_mem hi
  rw [C.normal hv _ _ (tame_gray hu hi') (normalizes_ga norm hi'),
      inv_inv, edge_shift, jumpN_shift _ _ (tame_gray hu hi)]

theorem reynolds (hu : TameLevel p U) (hv : TameLevel p V)
    (le : V ≤ U) (norm : U.Normalizes V) (r : Reps U.ka V.ka g) :
    ∃ e : Module.End ℤ_[p] (SymH p t),
      (∀ x, Fixed V (e x)) ∧
      ∀ x, Fixed V x → ∑ i, ig (g i) • e ((ig (g i))⁻¹ • x) = x := by
  simpa only [map_inv, inv_inv] using
    C.reynolds_inv hu hv le norm (inverse_reps r (normalizes_ka norm))

/-- More directly, traces even without normality. -/
theorem lift_trace (hu : TameLevel p U) (hv : TameLevel p V)
    (le : V ≤ U) (r : Reps U.ka V.ka g)
    (m : ℕ) {x : SymH p t} (hx : Fixed U x) (ex : (p.val ^ m : ℕ) • x = 0) :
    ∃ y, Fixed V y ∧ (p.val ^ m : ℕ) • y = 0 ∧ ∑ i, ig (g i) • y = x := by
  obtain ⟨κ,_,k,s⟩ := compact_reps hu.good
  refine ⟨∑ j, C.put hv (edge (k j)) (jumpN p (k j) x),
    Fixed.fintype_sum (fun _ => C.fixed _ _ _), ?_, ?_⟩
  · simp only [Finset.smul_sum, ← map_nsmul, ex, map_zero, Finset.sum_const_zero]
  · simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [C.trace_left hu hv le r.ig_map]
    exact C.expansion hu s hx

end Columns

end OAI.NumberTheory.RankCircuits.XL.Cross
