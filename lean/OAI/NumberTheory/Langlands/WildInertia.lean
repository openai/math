module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import Mathlib.GroupTheory.PGroup
import OAI.NumberTheory.Langlands.Ram.Grade
import OAI.NumberTheory.Langlands.IndexTower
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Wild inertia is pro-p
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

lemma pow_step (n : ℕ) (hn : 0 < n) {σ : Gal(L/K)} (h : σ ∈ lower K L n) :
    σ ^ (resChar K).val ∈ lower K L (n+1 : ℝ) := by
  rw [← lowerPlus_natCast, ← resChar_extension K L]
  let g : lower K L n := ⟨σ,h⟩
  change (g ^ (resChar L).val).val ∈ _
  rw [← wildGrade_eq_one (isUnif_uniformizer L) n hn, map_pow]
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul, CharP.cast_eq_zero]

lemma wild_pow_lower (n : ℕ) {σ : Gal(L/K)} (h : σ ∈ wild K L) :
    σ ^ ((resChar K).val ^ n) ∈ lower K L (n+1 : ℝ) := by
  induction n with
  | zero => simpa [wild_eq_lower_one] using h
  | succ n ih =>
    rw [pow_succ,pow_mul]
    apply pow_step K L _ (Nat.succ_pos _)
    simpa

lemma eventually_lower_bot : ∀ᶠ n : ℕ in atTop, lower K L (n+1 : ℝ) = ⊥ := by
  have := LocalFld.finiteDimensional K L
  simp_rw [Subgroup.eq_bot_iff_forall]
  rw [eventually_all]
  intro σ
  by_cases h : σ = 1
  · exact Eventually.of_forall fun _ _ ↦ h
  obtain ⟨n,hn⟩ := exists_nat_gt (lowerEnd K L σ)
  filter_upwards [eventually_ge_atTop n] with m hm hσ
  rw [mem_lower_iff_end K L h] at hσ
  exact (not_lt_of_ge hσ.2 ((hn.trans_le (Nat.cast_le.mpr hm)).trans (lt_add_one _))).elim

theorem isPGroup_wild : IsPGroup (resChar K).val (wild K L) := by
  intro σ
  obtain ⟨n,hn⟩ := (eventually_lower_bot K L).exists
  refine ⟨n, Subtype.ext ?_⟩
  have h := wild_pow_lower K L n σ.prop
  rw [hn] at h
  exact h

end OAI.NumberTheory.Langlands.Ram

namespace OAI.NumberTheory.Langlands.AbsGal

open Filter
open scoped Topology

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma restrict_mem_wild (L : FiniteGaloisIntermediateField K (AlgClosure K))
    {σ : AbsGal K} (h : σ ∈ wild K) : σ.restrictNormal L ∈ Ram.wild K L := by
  suffices upperPlus K 0 ≤ (Ram.wild K L).comap (AlgEquiv.restrictNormalHom L) from this h
  apply upperPlus_le
  · exact (Set.toFinite (Ram.wild K L : Set Gal(L/K))).isClosed.preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  · intro s hs τ hτ
    exact Ram.upper_le_upperPlus K L hs ((mem_upper ..).mp hτ L)

theorem eventually_pow_wild {s : Set (AbsGal K)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ n : ℕ in atTop, ∀ σ ∈ wild K, σ ^ ((resChar K).val ^ n) ∈ s := by
  obtain ⟨E,_,_,he⟩ := (krullTopology_mem_nhds_one_iff_of_normal ..).mp hs
  have : IsGalois K E := .mk
  let L : FiniteGaloisIntermediateField K (AlgClosure K) := ⟨E⟩
  filter_upwards [Ram.eventually_lower_bot K L] with n hn σ hσ
  have hp := Ram.wild_pow_lower K L n (restrict_mem_wild K L hσ)
  rw [hn] at hp
  let τ := σ ^ ((resChar K).val ^ n)
  have h : τ.restrictNormal L = 1 := by
    change AlgEquiv.restrictNormalHom L (σ ^ _) = _
    rw [map_pow]
    exact hp
  apply he
  change τ ∈ E.fixingSubgroup
  rw [E.mem_fixingSubgroup_iff]
  intro x hx
  have k := τ.restrictNormal_commutes L ⟨x,hx⟩
  rw [h] at k
  exact k.symm

theorem tendsto_pow_wild {σ : AbsGal K} (h : σ ∈ wild K) :
    Tendsto (fun n : ℕ ↦ σ ^ ((resChar K).val ^ n)) atTop (𝓝 1) :=
  fun _ hs ↦ (eventually_pow_wild K hs).mono fun _ k ↦ k σ h

end OAI.NumberTheory.Langlands.AbsGal
