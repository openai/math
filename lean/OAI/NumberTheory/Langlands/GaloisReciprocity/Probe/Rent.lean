module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.RentAPI
import OAI.NumberTheory.Langlands.Ram.InertiaCard
import OAI.NumberTheory.Langlands.Ram.Integral
import OAI.NumberTheory.Langlands.Ram.Projection

/-!
# Contact bridge at finite quotient
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Set _root_.MeasureTheory Classical

variable {G G' : Type} [Group G] [Group G']

private lemma relIndex_map_of_ker {J I U : Subgroup G} {f : G →* G'} (hj : J ≤ I) (hu : U ≤ I)
    (h : I ⊓ f.ker ≤ J) :
    (J.map f).relIndex (U.map f) = J.relIndex U := by
  have : U ⊓ (J.map f).comap f = U ⊓ J := by
    ext a
    simp only [Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map]
    refine and_congr_right fun ha => ⟨?_, fun ha' => ⟨a, ha', rfl⟩⟩
    rintro ⟨b, hb, he⟩
    apply (J.mul_mem_cancel_left (J.inv_mem hb)).mp
    exact h ⟨I.mul_mem (I.inv_mem (hj hb)) (hu ha),
      MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, he, inv_mul_cancel])⟩
  rw [← Subgroup.relIndex_comap, ← U.inf_relIndex_left, this, U.inf_relIndex_left]

private lemma one_div_relIndex [Finite G] (J U : Subgroup G) :
    (J.relIndex U : ℝ)⁻¹ = Nat.card ↥(U ⊓ J) / (Nat.card U : ℝ) := by
  have h := Subgroup.relIndex_mul_relIndex ⊥ (U ⊓ J) U bot_le inf_le_left
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, U.inf_relIndex_left] at h
  rw [← h, Nat.cast_mul, div_mul_eq_div_div,
    div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_div]

variable {S : OpenSubgroup (AbsGal ℚ)} (M : Mark S) (q : Nat.Primes)
local notation "K" => ℚ_[q.val]

private lemma rent (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L] [Algebra L (AlgClosure K)]
    [IsScalarTower K L (AlgClosure K)] [IsGalois K L] [FiniteDimensional K L]
    [Fintype Gal(L/K)] :
    let f : Gp q.val →* Gal(L/K) := AlgEquiv.restrictNormalHom L
    let J := (M.J q).map f
    AbsGal.inertia K ⊓ f.ker ≤ M.J q →
    M.exterior q = ∑ g ∈ {g | g ∉ J}.toFinset, Ram.contactR (L := L) g ∧
    M.fraction q = Nat.card J / (ramIndex K L : ℝ) := by
  intro f J h
  have hp r : (AbsGal.upper K r).map f = Ram.upper K L r :=
    Ram.map_upper _ _ _
  constructor
  · have hstep r :
        M.upperFraction q r = (J.relIndex (Ram.upper K L r) : ℝ)⁻¹ := by
      rw [Mark.upperFraction,
        ← relIndex_map_of_ker (M.J_le q) (AbsGal.upper_le_inertia _ r) h, hp]
    simp_rw [Mark.exterior, hstep]
    rw [← Ram.sum_contactR_out]
    symm
    apply Finset.sum_subtype
    simp
  · have hpi : (AbsGal.inertia K).map f = Ram.inertia K L := by
      simpa using hp 0
    have hj : J ≤ Ram.inertia K L :=
      hpi ▸ Subgroup.map_mono (M.J_le q)
    rw [Mark.fraction, ← relIndex_map_of_ker (M.J_le q) le_rfl h, hpi,
      one_div_relIndex, inf_of_le_right hj, Ram.card_inertia]

theorem rentAPI : RentAPI where
  formulas M q L := rent M q L

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
