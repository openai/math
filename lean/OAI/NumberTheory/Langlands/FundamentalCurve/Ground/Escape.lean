module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.RawGeometry

/-! Geometry at escaping primes. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Langlands

open Filter Topology Set

theorem tendsto_log_prime : Tendsto (fun p : Nat.Primes => Real.log p.val) cofinite atTop := by
  have h : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

variable {G : Ground}

theorem compact_time {s : Set ℝ} (hs : IsCompact s) :
    IsCompact {z : G.Z | z.1.toAdd ∈ s} := by
  have k : IsCompact {t : Multiplicative ℝ | t.toAdd ∈ s} := hs
  have h := k.prod (isCompact_univ (X := G.K))
  rw [prod_univ] at h
  exact h

theorem eventually_time_lt {s : Set G.Z} (hs : IsCompact s) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ z ∈ s, |z.1.toAdd| < Real.log p.val := by
  obtain ⟨M, k⟩ := (hs.image continuous_fst.toAdd.abs).bddAbove
  filter_upwards [tendsto_log_prime.eventually (eventually_gt_atTop M)] with p hp z hz
  exact (k ⟨z, hz, rfl⟩).trans_lt hp

variable [G.Places]

/-- The separation property in `OrbitRules` follows from shrinking
and surjectivity. -/
theorem separates_of_shrinking [G.Shrinking] (surj : Function.Surjective G.place)
    (z : G.Z) (fix : ∀ χ : G.Pt, z • χ = χ) (t : z.1.toAdd = 0) : z = 1 := by
  by_contra hz
  have h : {z}ᶜ ∈ 𝓝 (1 : G.Z) := isOpen_compl_singleton.mem_nhds (Ne.symm hz)
  obtain ⟨p, k⟩ := (Shrinking.tendsto h).exists
  obtain ⟨χ, e⟩ := surj (some p)
  exact k χ e z (fix _) t rfl

variable [G.OrbitRules]

theorem time_zero {p : Nat.Primes} {χ} (hp : G.place χ = some p)
    {z : G.Z} (hz : z • χ = χ) (ht : |z.1.toAdd| < Real.log p.val) :
    z.1.toAdd = 0 := by
  obtain ⟨n, en⟩ := (OrbitRules.time_finite χ p hp _).mp ⟨z, hz, rfl⟩
  rw [en, abs_mul, abs_of_pos (log_prime_pos p)] at ht
  have hr : |(n : ℝ)| < 1 :=
    (mul_lt_mul_iff_left₀ (log_prime_pos p)).mp (by simpa)
  have hn : |n| < 1 := by exact_mod_cast hr
  have hn0 : n = 0 := by rw [abs_lt] at hn; omega
  simp [en, hn0]

theorem eventually_time_zero {s : Set G.Z} (hs : IsCompact s) :
    ∀ᶠ p in cofinite, ∀ χ, G.place χ = some p →
      ∀ z ∈ s, z • χ = χ → z.1.toAdd = 0 :=
  (eventually_time_lt hs).mono fun _ ht _ hp _ hz e => time_zero hp e (ht _ hz)

theorem exists_compact_incidence [G.Shrinking] {s : Set G.Z}
    (hs : IsCompact s) (out : 1 ∉ s) :
    ∃ K, IsCompact K ∧ ∀ χ : G.Pt, ∀ z ∈ s, z • χ = χ → χ ∈ K := by
  let P (p : Nat.Primes) := ∀ χ, G.place χ = some p → ∀ z ∈ s, z • χ ≠ χ
  have k : ∀ᶠ p in cofinite, P p := by
    filter_upwards [eventually_time_zero hs,
      Shrinking.tendsto (hs.isClosed.isOpen_compl.mem_nhds out)]
        with p ht h χ hp z hz e
    exact h χ hp z e (ht χ hp z hz e) hz
  let S := insert none (some '' {p | ¬ P p})
  have fs : S.Finite := ((show {p | ¬ P p}.Finite from k).image _).insert _
  refine ⟨⋃ v ∈ S, G.place ⁻¹' {v}, fs.isCompact_biUnion
    (fun v _ => OrbitRules.compact v), ?_⟩
  intro χ z hz e
  suffices G.place χ ∈ S from mem_biUnion this rfl
  cases hp : G.place χ with
  | none => exact mem_insert ..
  | some p => exact mem_insert_of_mem _ ⟨p, fun h => h χ hp z hz e, rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
