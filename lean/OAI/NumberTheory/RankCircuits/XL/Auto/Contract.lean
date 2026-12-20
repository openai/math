module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Adeles
public import OAI.NumberTheory.RankCircuits.XL.Auto.Elementary

/-!
# Contraction on unipotents

Local generation of SL₂.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma mem_iff_of_semiconj {G : Type*} [Group G] (H : Subgroup G)
    {a x y : G} (h : SemiconjBy a x y) (ha : a ∈ H) :
    x ∈ H ↔ y ∈ H := by
  rw [← H.mul_mem_cancel_left ha, h.eq, H.mul_mem_cancel_right ha]

lemma GL2.lower_mem_of_upper {R : Type*} [CommRing R] (H : Subgroup (GL2 R))
    (t : GL2.turn ∈ H) (u : ∀ x, GL2.upper x ∈ H) (x : R) : GL2.lower x ∈ H :=
  (mem_iff_of_semiconj H (GL2.turn_mul_lower x) t).mpr (u _)

lemma exists_pow_bounded {q : Primes} (a : ℚ_[q]) (ha : ‖a‖ < 1) (x : ℚ_[q]) :
    ∃ n : ℕ, ‖a ^ n * x‖ ≤ 1 := by
  have t : Tendsto (fun n => ‖a ^ n * x‖) atTop (𝓝 0) := by
    simpa [norm_mul,norm_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha).mul_const ‖x‖
  exact (t.eventually (ge_mem_nhds zero_lt_one)).exists

lemma of_contract {q : Primes} (a : ℚ_[q]) (ha : ‖a‖ < 1) {P : ℚ_[q] → Prop}
    (init : ∀ x : ℤ_[q], P x) (step : ∀ x, P (a*x) → P x) (x : ℚ_[q]) :
    P x := by
  obtain ⟨n,h⟩ := exists_pow_bounded a ha x
  induction n generalizing x with
  | zero => exact init ⟨x,by simpa using h⟩
  | succ n ih => apply step; apply ih; rwa [← mul_assoc, ← pow_succ]

/-- SL₂ in a local slot generated from integral SL₂ by a contraction on the upper
unipotent. -/
lemma hereG_SL_of_contract (H : Subgroup GA) (q : Primes)
    (k : ∀ x : Kq q, x.det = 1 → hereK q x ∈ H)
    (c : GA) (hc : c ∈ H) (a : ℚ_[q]) (ha : ‖a‖ < 1)
    (contract : ∀ x, SemiconjBy (evG q c) (GL2.upper x) (GL2.upper (a*x)))
    (g : Gq q) (h : g.det = 1) :
    hereG q g ∈ H := by
  have t : hereG q GL2.turn ∈ H := by
    rw [← kin_turn, hereG_kin]
    exact k _ GL2.det_turn
  have u (x : ℚ_[q]) : hereG q (GL2.upper x) ∈ H := by
    apply of_contract a ha (P := fun y => hereG q (GL2.upper y) ∈ H) _ _ x
    · intro y
      rw [← kin_upper, hereG_kin]
      exact k _ (GL2.det_upper _)
    · intro y
      exact (mem_iff_of_semiconj H (semiconj_hereG q (contract y)) hc).mpr
  exact GL2.SL_mem g h (H.comap (hereG q)) u (GL2.lower_mem_of_upper _ t u)

end OAI.NumberTheory.RankCircuits.XL.Auto
