module

public import OAI.NumberTheory.Langlands.PowerSaving
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Generic primes, with exceptions of natural density zero

Topology for height tests in P7 weighted traces. Mirrors `PowerSaving`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Asymptotics

namespace PrimeDensity

def missed (s : Set Nat.Primes) (x : ℝ) : Set Nat.Primes :=
  {p | (p.val : ℝ) ≤ x ∧ p ∉ s}

def Large (s : Set Nat.Primes) : Prop :=
  (fun x => ((missed s x).ncard : ℝ)) =o[atTop] fun x => x / Real.log x

lemma missed_finite (s : Set Nat.Primes) (x : ℝ) : (missed s x).Finite :=
  (finite_primes_le x).subset fun _ h => h.1

lemma small_power {ε : ℝ} (h : 0 < ε) :
    (fun x : ℝ => x ^ (1 - ε)) =o[atTop] fun x => x / Real.log x := by
  let m : ℝ → ℝ := fun x => x ^ (1 - ε) / Real.log x
  refine ((isLittleO_log_rpow_atTop h).mul_isBigO (isBigO_refl m _)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    change Real.log x * m x = _
    dsimp [m]
    rw [mul_div_cancel₀ _ (Real.log_pos hx).ne']
  · filter_upwards [eventually_gt_atTop 0] with x hx
    change x ^ ε * m x = _
    dsimp [m]
    rw [← mul_div_assoc, ← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]

lemma of_powerSaving {s : Set Nat.Primes} (h : s ∈ powerSaving) : Large s := by
  obtain ⟨_, hε, hO⟩ := mem_powerSaving_iff.mp h
  exact hO.trans_isLittleO (small_power hε)

variable {s t : Set Nat.Primes}

lemma mono (hst : s ⊆ t) (h : Large s) : Large t := by
  refine IsBigO.trans_isLittleO (isBigO_of_le _ (fun x ↦ ?_)) h
  have hsub : missed t x ⊆ missed s x := fun _ hx ↦ ⟨hx.1, mt (@hst _) hx.2⟩
  simpa using Set.ncard_le_ncard hsub (missed_finite _ _)

lemma inter (hs : Large s) (ht : Large t) : Large (s ∩ t) := by
  refine IsBigO.trans_isLittleO (isBigO_of_le _ (fun x ↦ ?_)) (IsLittleO.add hs ht)
  have heq : missed (s ∩ t) x = missed s x ∪ missed t x := by
    ext; simp only [missed, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]; tauto
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), heq]
  exact_mod_cast Set.ncard_union_le (missed s x) (missed t x)

end PrimeDensity

/-- Rational primes apart from `o(x/log x)` exceptions up to `x`. -/
def primeDensity : Filter Nat.Primes where
  sets := {s | PrimeDensity.Large s}
  univ_sets := PrimeDensity.of_powerSaving univ_mem
  sets_of_superset h h' := PrimeDensity.mono h' h
  inter_sets := PrimeDensity.inter

lemma mem_primeDensity_iff {s : Set Nat.Primes} :
    s ∈ primeDensity ↔
      (fun x : ℝ ↦ ({p : Nat.Primes | (p.val : ℝ) ≤ x ∧ p ∉ s}.ncard : ℝ))
        =o[atTop] (fun x ↦ x / Real.log x) := Iff.rfl

lemma primeDensity_le_powerSaving : primeDensity ≤ powerSaving :=
  fun _ => PrimeDensity.of_powerSaving

lemma primeDensity_le_cofinite : primeDensity ≤ cofinite :=
  primeDensity_le_powerSaving.trans powerSaving_le_cofinite

variable (F : Type) [Field F] [NumberField F]

/-- Degree-one places over `primeDensity`. -/
def primeDensityPlaces : Filter (FinPlace F) :=
  comap FinPlace.p primeDensity ⊓ 𝓟 {v | v.q = v.p.val}

variable {F}

lemma eventually_primeDensityPlaces_iff {P : FinPlace F → Prop} :
    (∀ᶠ v in primeDensityPlaces F, P v) ↔
      ∀ᶠ p in primeDensity, ∀ v, v.p = p → v.q = p.val → P v := by
  rw [primeDensityPlaces, eventually_inf_principal, eventually_comap]
  apply eventually_congr (Eventually.of_forall ?_)
  intro p
  exact ⟨fun h v hp hq ↦ h v hp (by simpa [hp] using hq),
    fun h v hp hq ↦ h v hp (by simpa [hp] using hq)⟩

lemma FinPlace.tendsto_primeDensity :
    Tendsto FinPlace.p (primeDensityPlaces F) primeDensity :=
  tendsto_iff_comap.mpr inf_le_left

lemma primeDensityPlaces_le_degreeOne : primeDensityPlaces F ≤ degreeOne F :=
  inf_le_inf_right _ ((comap_mono primeDensity_le_cofinite).trans (comap_cofinite_le FinPlace.p))

lemma primeDensityPlaces_le_cofinite : primeDensityPlaces F ≤ cofinite :=
  primeDensityPlaces_le_degreeOne.trans degreeOne_le_cofinite

lemma primeDensityPlaces_eq :
    primeDensityPlaces F = degreeOne F ⊓ comap FinPlace.p primeDensity :=
  le_antisymm (le_inf primeDensityPlaces_le_degreeOne inf_le_left)
    (le_inf inf_le_right (inf_le_left.trans inf_le_right))

lemma primeDensityPlaces_le_powerSavingPlaces :
    primeDensityPlaces F ≤ powerSavingPlaces F := by
  rw [primeDensityPlaces_eq, powerSavingPlaces_eq]
  exact inf_le_inf_left _ (comap_mono primeDensity_le_powerSaving)

end OAI.NumberTheory.Langlands
