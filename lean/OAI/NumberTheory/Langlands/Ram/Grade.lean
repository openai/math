module

public import OAI.NumberTheory.Langlands.Ram.Upper
import OAI.NumberTheory.Langlands.Ram.PairGenerator

/-!
# Maps from graded quotients to nucleus (residue field)
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

theorem lowerPlus_natCast (n : ℕ) :
    lowerPlus K L n = lower K L (n+1 : ℝ) := by
  refine le_antisymm ?_ (lower_le_lowerPlus _ _ (by simp))
  intro σ hσ
  have hi := lower_le_inertia K L _ (lowerPlus_le_lower _ _ _ hσ)
  rw [mem_lowerPlus_iff _ _ _ (by linarith), contact_unif hi (isUnif_uniformizer L)] at hσ
  rw [mem_lower_iff _ _ _ (by linarith), contact_unif hi (isUnif_uniformizer L)]
  by_cases hz : σ (uniformizer L) - uniformizer L = 0
  · rw [hz, depth_zero]
    exact le_top
  have he : (0:ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  rw [depth_eq_div_ramIndex K L hz, WithTop.coe_lt_coe, div_lt_div_iff_of_pos_right he] at hσ
  rw [depth_eq_div_ramIndex K L hz, WithTop.coe_le_coe, div_le_div_iff_of_pos_right he]
  generalize ordInt (σ (uniformizer L) - uniformizer L) = m at *
  have : (n:ℤ)+1 < m := by exact_mod_cast hσ
  exact_mod_cast (by omega : (n:ℤ)+1+1 ≤ m)

lemma wild_eq_lowerPlus : wild K L = lowerPlus K L 0 := by
  rw [wild,upperPlus,psi_zero]

lemma wild_eq_lower_one : wild K L = lower K L 1 := by
  rw [wild_eq_lowerPlus]
  simpa using lowerPlus_natCast K L 0

open IsLocalRing

variable {K L}

private def act (σ : Gal(L/K)) (x : integers L) : integers L :=
  ⟨σ x,mem_integers.mpr ((norm_apply _ _).trans_le x.prop)⟩

private lemma residue_act {σ : Gal(L/K)} (hσ : σ ∈ inertia K L) (x : integers L) :
    residue _ (act σ x) = residue _ x := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, integers.mem_maximalIdeal]
  exact (mem_inertia_iff ..).mp hσ x

def unifRatio {π : L} (hπ : IsUnif π) (σ : Gal(L/K)) : integers L :=
  ⟨σ π / π,mem_integers.mpr (by
    rw [norm_div,norm_apply,div_self (norm_ne_zero_iff.mpr hπ.ne_zero)])⟩

variable (K) in
private lemma depth_unif_pow {π : L} (hπ : IsUnif π) (n : ℕ) :
    depth K (π ^ (n+1)) = ↑(((n:ℝ) + 1) / ramIndex K L) := by
  rw [depth_pow,depth_eq_div_ramIndex K L hπ.ne_zero,hπ.ordInt_eq, ← WithTop.coe_nsmul]
  simp [nsmul_eq_mul,div_eq_mul_inv]

lemma residue_ratio_wild {π : L} (hπ : IsUnif π) {σ : Gal(L/K)} (hσ : σ ∈ inertia K L) :
    residue _ (unifRatio hπ σ) = 1 ↔ σ ∈ wild K L := by
  have hp : depth K π = ↑(((0:ℝ)+1) / ramIndex K L) := by
    simpa using depth_unif_pow K hπ 0
  rw [← map_one (residue (integers L)), ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff,integers.mem_maximalIdeal,wild_eq_lowerPlus,
    mem_lowerPlus_iff _ _ _ (by norm_num), contact_unif hσ hπ, ← hp,depth_lt_depth]
  change ‖σ π / π - 1‖ < 1 ↔ _
  rw [div_sub_one hπ.ne_zero,norm_div, div_lt_one (norm_pos_iff.mpr hπ.ne_zero)]

variable (K) in
/-- Tame quotient character. -/
def tameRatio {π : L} (hπ : IsUnif π) :
    inertia K L →* (resField L)ˣ :=
  MonoidHom.toHomUnits {
    toFun := fun σ ↦ residue _ (unifRatio hπ σ.val)
    map_one' := by
      have h : unifRatio hπ (1:Gal(L/K)) = 1 := Subtype.ext (div_self hπ.ne_zero)
      rw [Subgroup.coe_one,h,map_one]
    map_mul' σ τ := by
      rw [← residue_act σ.prop (unifRatio hπ τ.val), ← map_mul]
      congr 1
      apply Subtype.ext
      change σ.val (τ.val π) / π = σ.val π / π * σ.val (τ.val π / π)
      rw [map_div₀, mul_comm, div_mul_div_cancel₀ ((map_ne_zero σ.val).mpr hπ.ne_zero)] }

lemma tameRatio_val {π : L} (hπ : IsUnif π) (σ : inertia K L) :
    (tameRatio K hπ σ : resField L) = residue _ (unifRatio hπ σ.val) := by rfl

theorem ker_tameRatio {π : L} (hπ : IsUnif π) :
    (tameRatio K hπ).ker = (wild K L).subgroupOf (inertia K L) := by
  ext σ
  rw [MonoidHom.mem_ker, Units.ext_iff, tameRatio_val, Units.val_one,
    residue_ratio_wild hπ σ.prop]
  rfl

omit [IsUltrametricDist K] in
lemma coe_unifRatio {π : L} (hπ : IsUnif π) (σ : Gal(L/K)) :
    (unifRatio hπ σ : L) = σ π / π := by rfl

def gradeDelta {π : L} (hπ : IsUnif π) (n : ℕ) (σ : lower K L n) : integers L :=
  ⟨(σ.val π - π) / π^(n+1), by
    rw [mem_integers,norm_div, div_le_one (norm_pos_iff.mpr (pow_ne_zero _ hπ.ne_zero)),
      ← depth_le_depth K, depth_unif_pow K hπ,
      ← contact_unif (lower_le_inertia _ _ _ σ.prop) hπ]
    exact (mem_lower_iff K L σ.val (by linarith)).mp σ.prop⟩

lemma coe_gradeDelta {π : L} (hπ : IsUnif π) (n : ℕ) (σ : lower K L n) :
    (gradeDelta hπ n σ : L) = (σ.val π - π) / π^(n+1) := by rfl

private lemma delta_mul {π : L} (hπ : IsUnif π) (n : ℕ) (σ τ : lower K L n) :
    gradeDelta hπ n (σ * τ) = gradeDelta hπ n σ +
      act σ.val (gradeDelta hπ n τ) * unifRatio hπ σ.val ^ (n+1) := by
  apply Subtype.ext
  change (σ.val (τ.val π) - π) / π^(n+1) = (σ.val π - π) / π^(n+1) +
    σ.val ((τ.val π - π) / π^(n+1)) * (σ.val π / π)^(n+1)
  rw [map_div₀,map_sub,map_pow,div_pow,
    div_mul_div_cancel₀ (pow_ne_zero _ ((map_ne_zero σ.val).mpr hπ.ne_zero)), ← add_div]
  ring

variable (K) in
/-- Wild graded quotient character. -/
def wildGrade {π : L} (hπ : IsUnif π) (n : ℕ) (hn : 0 < n) :
    lower K L n →* Multiplicative (resField L) where
  toFun σ := Multiplicative.ofAdd (residue _ (gradeDelta hπ n σ))
  map_one' := by
    have h : gradeDelta hπ n (1 : lower K L n) = 0 := by
      apply Subtype.ext
      change (π-π) / _ = (0:L)
      simp
    simp [h]
  map_mul' σ τ := by
    have hi := lower_le_inertia K L _ σ.prop
    have hw : σ.val ∈ wild K L := by
      rw [wild_eq_lower_one]
      exact lower_antitone K L (by exact_mod_cast hn) σ.prop
    rw [delta_mul,map_add,map_mul,map_pow,residue_act hi,(residue_ratio_wild hπ hi).mpr hw,
      one_pow,mul_one]
    rfl

lemma wildGrade_val {π : L} (hπ : IsUnif π) (n : ℕ) (hn : 0 < n) (σ : lower K L n) :
    (wildGrade K hπ n hn σ).toAdd = residue _ (gradeDelta hπ n σ) := by rfl

theorem wildGrade_eq_one {π : L} (hπ : IsUnif π) (n : ℕ) (hn : 0 < n) (σ : lower K L n) :
    wildGrade K hπ n hn σ = 1 ↔ σ.val ∈ lowerPlus K L n := by
  change residue _ (gradeDelta hπ n σ) = 0 ↔ _
  rw [residue_eq_zero_iff, integers.mem_maximalIdeal, coe_gradeDelta,
    norm_div, div_lt_one (norm_pos_iff.mpr (pow_ne_zero _ hπ.ne_zero)),
    ← depth_lt_depth K, depth_unif_pow K hπ,
    ← contact_unif (lower_le_inertia _ _ _ σ.prop) hπ,
    mem_lowerPlus_iff _ _ _ (by linarith)]

theorem ker_wildGrade {π : L} (hπ : IsUnif π) (n : ℕ) (hn : 0 < n) :
    (wildGrade K hπ n hn).ker = (lowerPlus K L n).subgroupOf (lower K L n) := by
  ext σ
  exact wildGrade_eq_one ..

end OAI.NumberTheory.Langlands.Ram
