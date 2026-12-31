module

public import OAI.NumberTheory.Langlands.DegreeOne
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

/-!
# Generic primes, with a power-saving estimate on the number of exceptions
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Asymptotics

lemma finite_primes_le (x : ℝ) :
    {p : Nat.Primes | (p.val : ℝ) ≤ x}.Finite := by
  refine ((Set.finite_Iic ⌊x⌋₊).preimage (Subtype.val_injective (p := Nat.Prime)).injOn).subset ?_
  exact fun p hp ↦ Nat.le_floor hp

private def missed (s : Set Nat.Primes) (x : ℝ) : Set Nat.Primes :=
  {p | (p.val : ℝ) ≤ x ∧ p ∉ s}

private def Large (s : Set Nat.Primes) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ (fun x : ℝ ↦ ((missed s x).ncard : ℝ)) =O[atTop] (fun x ↦ x ^ (1 - ε))

private lemma missed_finite (s : Set Nat.Primes) (x : ℝ) : (missed s x).Finite :=
  (finite_primes_le x).subset fun _ h ↦ h.1

private lemma large_cofinite {s : Set Nat.Primes} (h : s ∈ cofinite) : Large s := by
  refine ⟨1, one_pos, isBigO_iff.mpr ⟨(sᶜ.ncard : ℝ), Eventually.of_forall fun x ↦ ?_⟩⟩
  have hle : (missed s x).ncard ≤ sᶜ.ncard := Set.ncard_le_ncard (fun p hp ↦ hp.2) h
  simpa using hle

private lemma bigO_rpow {a b : ℝ} (h : b ≤ a) :
    (fun x : ℝ ↦ x ^ (1 - a)) =O[atTop] (fun x ↦ x ^ (1 - b)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h0 := zero_le_one.trans hx
  simpa [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)] using
    Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left h 1)

/-- Rational primes apart from `O(x^(1-ε))` exceptions up to `x`. -/
def powerSaving : Filter Nat.Primes where
  sets := {s | Large s}
  univ_sets := large_cofinite univ_mem
  sets_of_superset := by
    rintro s t ⟨ε, hε, h⟩ hst
    refine ⟨ε, hε, IsBigO.trans (isBigO_of_le _ (fun x ↦ ?_)) h⟩
    have hsub : missed t x ⊆ missed s x := fun _ hx ↦ ⟨hx.1, mt (@hst _) hx.2⟩
    simpa using Set.ncard_le_ncard hsub (missed_finite _ _)
  inter_sets := by
    rintro s t ⟨ε, hε, hs⟩ ⟨δ, hδ, ht⟩
    refine ⟨min ε δ, lt_min hε hδ, IsBigO.trans ?_
      ((hs.trans (bigO_rpow (min_le_left _ _))).add (ht.trans (bigO_rpow (min_le_right _ _))))⟩
    refine isBigO_of_le _ (fun x ↦ ?_)
    have heq : missed (s ∩ t) x = missed s x ∪ missed t x := by
      ext; simp only [missed, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]; tauto
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), heq]
    exact_mod_cast Set.ncard_union_le (missed s x) (missed t x)

lemma mem_powerSaving_iff {s : Set Nat.Primes} : s ∈ powerSaving ↔
    ∃ ε : ℝ, 0 < ε ∧
      (fun x : ℝ ↦ ({p : Nat.Primes | (p.val : ℝ) ≤ x ∧ p ∉ s}.ncard : ℝ))
        =O[atTop] (fun x ↦ x ^ (1 - ε)) := Iff.rfl

lemma powerSaving_le_cofinite : powerSaving ≤ cofinite :=
  fun _ ↦ large_cofinite

variable (F : Type) [Field F] [NumberField F]

/-- Degree-one places over `powerSaving`. -/
noncomputable def powerSavingPlaces : Filter (FinPlace F) :=
  comap FinPlace.p powerSaving ⊓ 𝓟 {v | v.q = v.p.val}

variable {F}

lemma eventually_powerSavingPlaces_iff {P : FinPlace F → Prop} :
    (∀ᶠ v in powerSavingPlaces F, P v) ↔
      ∀ᶠ p in powerSaving, ∀ v, v.p = p → v.q = p.val → P v := by
  rw [powerSavingPlaces, eventually_inf_principal, eventually_comap]
  apply eventually_congr (Eventually.of_forall ?_)
  intro p
  exact ⟨fun h v hp hq ↦ h v hp (by simpa [hp] using hq),
    fun h v hp hq ↦ h v hp (by simpa [hp] using hq)⟩

lemma FinPlace.tendsto_powerSaving :
    Tendsto FinPlace.p (powerSavingPlaces F) powerSaving :=
  tendsto_iff_comap.mpr inf_le_left

lemma powerSavingPlaces_le_degreeOne : powerSavingPlaces F ≤ degreeOne F :=
  inf_le_inf_right _ ((comap_mono powerSaving_le_cofinite).trans (comap_cofinite_le FinPlace.p))

lemma powerSavingPlaces_le_cofinite : powerSavingPlaces F ≤ cofinite :=
  powerSavingPlaces_le_degreeOne.trans degreeOne_le_cofinite

lemma powerSavingPlaces_eq :
    powerSavingPlaces F = degreeOne F ⊓ comap FinPlace.p powerSaving :=
  le_antisymm (le_inf powerSavingPlaces_le_degreeOne inf_le_left)
    (le_inf inf_le_right (inf_le_left.trans inf_le_right))

end OAI.NumberTheory.Langlands
