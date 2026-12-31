module

public import OAI.NumberTheory.Langlands.Ram.HeightIntegral
public import OAI.NumberTheory.Langlands.Ram.Upper
public import OAI.NumberTheory.Langlands.LocalDifferent
public import Mathlib.FieldTheory.Galois.Basic
import OAI.NumberTheory.Langlands.Ram.Grade
import OAI.NumberTheory.Langlands.WildInertia
import OAI.NumberTheory.Langlands.Ram.GaloisSize
import OAI.NumberTheory.Langlands.Ram.HerbrandMeasure

/-!
# Lower-numbering steps and discrete integral formulas
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

open Set MeasureTheory

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

lemma lower_natStep (n : ℕ) {x : ℝ} (hx : x ∈ Ioc (n-1 : ℝ) n) :
    lower K L x = lower K L n := by
  refine le_antisymm ?_ (lower_antitone K L hx.2)
  cases n with
  | zero => rw [Nat.cast_zero, lower_zero]; exact lower_le_inertia ..
  | succ n =>
    rw [Nat.cast_succ, ← lowerPlus_natCast]
    exact lower_le_lowerPlus K L (by simpa using hx.1)

lemma upper_natStep (n : ℕ) {r : ℝ} (hr : r ∈ Ioc (phi K L (n-1)) (phi K L n)) :
    upper K L r = lower K L n := by
  rw [upper]
  apply lower_natStep
  rw [mem_Ioc, ← (phi K L).lt_iff_lt, ← (phi K L).le_iff_le, phi_psi]
  exact hr

variable [IsGalois K L]

theorem phi_natStep (n : ℕ) :
    phi K L n - phi K L (n-1) = Nat.card (lower K L n) / (ramIndex K L : ℝ) := by
  have := LocalFld.finiteDimensional K L
  let a := phi K L (n-1)
  let b := phi K L n
  have h : a ≤ b := (phi K L).monotone (by linarith)
  let m := (Nat.card (lower K L n) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  have k : EqOn (fun r ↦ (upperSize K L r : ℝ)⁻¹) (fun _ ↦ m⁻¹) (Ioc a b) :=
    fun _ hr ↦ by dsimp; rw [← card_upper,upper_natStep K L n hr]
  have s := integral_inv_upperSize K L a b
  rw [intervalIntegral.integral_of_le h, setIntegral_congr_fun measurableSet_Ioc k,
    setIntegral_const, Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul,
    psi_phi,psi_phi,sub_sub_cancel, ← div_eq_mul_inv, div_eq_iff hm.ne'] at s
  exact s.trans (by change _ = m / _; ring)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (f : Subgroup Gal(L/K) → E)

private lemma shell (n : ℕ) :
    IntegrableOn (fun r ↦ f (upper K L r)) (Ioc (phi K L (n-1)) (phi K L n)) ∧
    ∫ r in Ioc (phi K L (n-1)) (phi K L n), f (upper K L r) =
      (Nat.card (lower K L n) / (ramIndex K L : ℝ)) • f (lower K L n) := by
  have k : EqOn (fun r ↦ f (upper K L r)) (fun _ ↦ f (lower K L n))
      (Ioc (phi K L (n-1)) (phi K L n)) :=
    fun _ hr ↦ congrArg f (upper_natStep K L n hr)
  refine ⟨intervalIntegrable_const.1.congr_fun k.symm measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc k,setIntegral_const,Real.volume_real_Ioc,
    phi_natStep,max_eq_left (by positivity)]

private lemma truncated (N : ℕ) :
    IntegrableOn (fun r ↦ f (upper K L r)) (Ioc (-1) (phi K L N)) ∧
    ∫ r in Ioc (-1) (phi K L N), f (upper K L r) =
      ∑ n ∈ Finset.range (N+1),
        (Nat.card (lower K L n) / (ramIndex K L : ℝ)) • f (lower K L n) := by
  induction N with
  | zero =>
    simpa [phi_of_nonpos K L (show (-1:ℝ) ≤ 0 by norm_num)] using shell K L f 0
  | succ N ih =>
    have h₁ : -1 ≤ phi K L N :=
      (show (-1:ℝ) ≤ 0 by norm_num).trans ((phi_nonneg K L).mpr (Nat.cast_nonneg _))
    have h₂ : phi K L N ≤ phi K L N.succ := (phi K L).monotone (by simp)
    rw [← Ioc_union_Ioc_eq_Ioc h₁ h₂]
    have k := shell K L f N.succ
    rw [show (N.succ:ℝ) - 1 = (N:ℝ) by simp] at k
    refine ⟨ih.1.union k.1,?_⟩
    rw [setIntegral_union (Set.disjoint_left.mpr (fun _ a b ↦ b.1.not_ge a.2)) measurableSet_Ioc ih.1 k.1,ih.2,k.2]
    exact (Finset.sum_range_succ _ _).symm

private lemma discrete_aux (hf : f ⊥ = 0) :
    IntegrableOn (fun r ↦ f (upper K L r)) (Ioi (-1)) ∧
    ∫ r in Ioi (-1), f (upper K L r) =
      ∑' n : ℕ, (Nat.card (lower K L n) / (ramIndex K L : ℝ)) • f (lower K L n) := by
  obtain ⟨N,hN⟩ : ∃ N : ℕ, lower K L N = ⊥ := by
    obtain ⟨n,hn⟩ := (eventually_lower_bot K L).exists
    exact ⟨n.succ, by simpa using hn⟩
  obtain ⟨hi,eq⟩ := truncated K L f N
  have hz : ∀ r ∈ Ioi (phi K L N), f (upper K L r) = 0 := by
    intro r hr
    have h := upper_antitone K L (show _ < _ from hr).le
    rw [upper_phi,hN,le_bot_iff] at h
    rw [h,hf]
  constructor
  · have h₁ : -1 ≤ phi K L N :=
      (show (-1:ℝ) ≤ 0 by norm_num).trans ((phi_nonneg K L).mpr (Nat.cast_nonneg _))
    rw [← Ioc_union_Ioi_eq_Ioi h₁]
    exact hi.union (integrableOn_zero.congr_fun (fun _ hr ↦ (hz _ hr).symm) measurableSet_Ioi)
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (show Ioc (-1) (phi K L N) ⊆ _ from Ioc_subset_Ioi_self),
      eq]
    · refine (tsum_eq_sum ?_).symm
      intro n hn
      simp only [Finset.mem_range] at hn
      have h := lower_antitone K L (Nat.cast_le.mpr (by omega : N ≤ n))
      rw [hN,le_bot_iff] at h
      rw [h,hf,smul_zero]
    · exact fun _ hr ↦ hz _ (lt_of_not_ge fun h ↦ hr.2 ⟨hr.1,h⟩)

lemma integrableOn_upper (hf : f ⊥ = 0) :
    IntegrableOn (fun r ↦ f (upper K L r)) (Ioi (-1)) :=
  (discrete_aux K L f hf).1

theorem integral_upper_discrete (hf : f ⊥ = 0) :
    ∫ r in Ioi (-1), f (upper K L r) =
      ∑' n : ℕ, (Nat.card (lower K L n) / (ramIndex K L : ℝ)) • f (lower K L n) :=
  (discrete_aux K L f hf).2

theorem different_discrete :
    (diffExp K L : ℝ) = ∑' n : ℕ, ((Nat.card (lower K L n) : ℝ) - 1) := by
  have := LocalFld.finiteDimensional K L
  have he : (0:ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have h := integral_upper_discrete K L (fun G ↦ 1 - (Nat.card G : ℝ)⁻¹) (by simp)
  simp_rw [card_upper] at h
  rw [integral_different, div_eq_iff he.ne'] at h
  rw [h, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have hc : (0:ℝ) < Nat.card (lower K L n) := Nat.cast_pos.mpr Nat.card_pos
  rw [smul_eq_mul]
  field_simp

end OAI.NumberTheory.Langlands.Ram
