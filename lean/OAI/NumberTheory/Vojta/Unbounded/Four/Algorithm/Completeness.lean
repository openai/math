module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm.CurveEncoding
public import OAI.NumberTheory.Transcendence.ACF.Core
import OAI.NumberTheory.Transcendence.ACF.SymbolicPolynomial
import OAI.NumberTheory.Transcendence.ACF.ClosedFormulas
import OAI.NumberTheory.Transcendence.Effective.StandardCode

/-!
# Checking a list for completeness

Use an effective algebraic test (`ACF.mapper`) for each given
degree, together with an algorithm giving a degree bound.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm

open MvPolynomial OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.ACF

/-- The algebraically closed field for our symbolic computations. -/
public abbrev W := World.emb toQbar.symm.toAlgHom.toRingHom

local notation "PK" => MvPolynomial (Fin 2) K

variable [EnumQbar] [Logic]
attribute [local effect] enumerate_K eff_to

omit [EnumQbar] in
@[local effect 0] private lemma sd_literal :
    Can (ALL (Γ : Scene W), INPUT x : K, sd Γ x) := by
  eff_intro Γ x
  acf_via W.ι (toQbar x)
  · acf_eff
  · exact toQbar.symm_apply_apply x

@[local effect 0] private lemma sd_literal_poly :
    Can (ALL (Γ : Scene W), INPUT p : PK, sd Γ p) := by
  eff_intro Γ p
  acf_rep
  eff_split
  · eff_use p.support
    · eff
    · exact le_rfl
  acf_eff

omit [EnumQbar] in
@[local effect] private lemma sd_exact_degree :
    Can (INPUT d : ℕ, mapper W (fun p : PK => p.totalDegree = d)) := by
  eff_intro' d Γ p
  acf_via p.totalDegree ≤ d ∧ (d = 0 ∨ ¬ p.totalDegree ≤ d - 1)
  · acf_eff
  · apply propext; omega

public lemma check_of_bound
    (bad : ℝ → Set PK)
    (criterion : ℚ → ℕ → PK → Prop)
    (hcri : ∀ (c : ℚ), 1 < c → ∀ m p, p.totalDegree = m →
      (p ∈ bad c ↔ criterion c m p))
    (test : Can (INPUT (c : ℚ) (m : ℕ), mapper W (criterion c m)))
    (bound : Can (INPUT c : ℚ, ALL _ : 1 < c,
      FIND d : ℕ, ∀ p ∈ bad c, p.totalDegree ≤ d)) :
    Can (INPUT c : ℚ, ALL _ : 1 < c, INPUT ps, getE (Exhausts bad c ps)) := by
  eff_intro c hc ps
  eff_obtain d hd := bound c hc
  · eff
  eff_via
    (∀ p ∈ ps, p.totalDegree ≤ d) ∧
    ∀ m, m ≤ d → ∀ p : PK, p.totalDegree ≤ m → p.totalDegree = m →
      ((∃ q ∈ ps, p = q) ↔ criterion c m p)
  · eff_apply (Closed.decide toQbar.symm.toAlgHom.toRingHom)
    acf_eff
  · apply propext
    simp only [↓existsAndEq, and_true]
    refine ⟨fun ⟨h, h'⟩ p => ?_, fun h => ?_⟩
    · by_cases hp : p.totalDegree ≤ d
      · rw [h' p.totalDegree hp p le_rfl rfl, hcri c hc p.totalDegree p rfl]
      · exact iff_of_false (fun a => hp (h p a)) (fun a => hp (hd p a))
    · exact ⟨fun p hp => hd p ((h p).mp hp),
        fun m _ p _ he => (h p).trans (hcri c hc _ p he)⟩


omit [EnumQbar] [Logic] in
/-- A computable degree bound at ratios `1+1/n`, valid also with larger
ratios, suffices as input. -/
public lemma bound_of_reciprocal
    (bad : ℝ → Set PK)
    (b : ∃ d : ℕ → ℕ, Computable d ∧ ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 1 + 1 / n ≤ c →
      ∀ p ∈ bad c, p.totalDegree ≤ d n) :
    Can (INPUT c : ℚ, ALL _ : 1 < c,
      FIND d : ℕ, ∀ p ∈ bad c, p.totalDegree ≤ d) := by
  obtain ⟨d, h, hb⟩ := b
  have : Eff d := eff_iff_computable.mpr h
  eff_intro c hc
  eff_obtain n hn : FIND n : ℕ, 1 ≤ n ∧ 1 + 1 / n ≤ c
  · eff_search
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
      refine ⟨n+1, Nat.succ_pos _, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    · eff
    · eff
  eff_use d n
  · eff
  · apply hb _ hn.1
    have h' : ((1 + 1 / n : ℚ) : ℝ) ≤ c := Rat.cast_le.mpr hn.2
    push_cast at h'
    exact h'

end OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm
