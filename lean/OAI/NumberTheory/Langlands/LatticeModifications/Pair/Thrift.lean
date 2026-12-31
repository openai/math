module

public import OAI.NumberTheory.Langlands.BenchFare
public import OAI.NumberTheory.Langlands.Calibration.Defs
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Cost decay from one ray

`Thrift P m ψ` denotes norm decay of the charge `ψ` on dilates of
compact subsets of the price tube, to order m.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

/-- Compact-scale norm decay in the price tube. -/
def Thrift {C : TriCat.{0}} {ι : Type} {L : Lab ι}
    (P : L.Chart C) (m : ℕ) (ψ : C → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ L.tube →
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t →
      Calibration.Bound (P.price (t • z)) ψ (B / t^m)



open Lab _root_.Filter Set

variable [Price.InitialAPI] {C : TriCat.{0}} {ι : Type} {L : Lab ι}
  {P : L.Chart C} {ψ : C → ℝ} {d m : ℕ}

/-- A decay bound on one moving ray suffices. Even allows boundary claims
as input, reading the fare mass from the tube there. -/
theorem thrift_of_dyadic_fare
    (h : P.Bench d) {S : Set (ι → ℂ)} (cpt : IsCompact S)
    {B : ℝ} (hp : 0 < B)
    (cost : ∀ᶠ n : ℕ in atTop,
      ∃ w ∈ S, (2^n : ℝ) • w ∈ L.ctube ∧
        ∀ X, |ψ X| ≤ B / (2^n)^m * (P.fare ((2^n : ℝ) • w) X).m) :
    Thrift P m ψ := by
  obtain ⟨r, cost⟩ := eventually_atTop.1 cost
  intro K kc kh
  let W : ℝ × ((ι → ℂ) × (ι → ℂ)) → ι → ℂ :=
    fun (b, w, z) => b • w - z
  obtain ⟨s, sp, fit⟩ := Lab.compact_fitsC (L := L)
    ((isCompact_Icc (a := (0:ℝ)) (b := 2^(r+1))).prod (cpt.prod kc) |>.image
      (show Continuous W by unfold W; fun_prop))
    (kc.image continuous_im)
    (by rintro _ ⟨z,zK,rfl⟩; exact kh zK)
  refine ⟨B * Real.exp (6*d*(1+s)), by positivity, fun z zK t ht X => ?_⟩

  obtain ⟨k, ka, kb⟩ := exists_nat_pow_near ht (show (1:ℝ) < 2 by norm_num)
  let n := k + (r + 1)
  have tp : 0 < t := lt_of_lt_of_le one_pos ht
  have tn : t ≤ 2^n := kb.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨w,wS,hw,g⟩ := cost n (by omega)
  have hz : t • z ∈ L.tube := by
    rw [mem_tube,map_smul]
    exact (mem_tube.mp (kh zK)).smul tp
  have ratio : 2^n / t ≤ 2^(r+1) := by
    rw [div_le_iff₀' tp, pow_add]
    exact mul_le_mul_of_nonneg_right ka (by positivity)
  have f := fit ((2^n / t) • w - z)
    ⟨(2^n / t, w, z), ⟨⟨by positivity, ratio⟩, wS, zK⟩, rfl⟩
    (im z) ⟨z,zK,rfl⟩
  have f' : L.FitsC ((2^n:ℝ) • w - t • z) (s • im (t • z)) := by
    have k := f.smul tp.le
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ tp.ne',smul_comm t s] at k
    rwa [map_smul]
  have le := h.fare_cost (L.tube_subset_ctube hz) hw sp.le f' X
  rw [h.fare_eq hz] at le
  have me : 0 ≤ (P.price (t • z)).mass X := (P.price _).mass_nonneg _
  refine (g X).trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans ?_)
  rw [Price.fare_m, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ me
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ tp.le tn m)

theorem thrift_of_dyadic
    (h : P.Bench d) {S : Set (ι → ℂ)} (cpt : IsCompact S)
    {B : ℝ} (hp : 0 < B)
    (cost : ∀ᶠ n : ℕ in atTop,
      ∃ w ∈ S, (2^n : ℝ) • w ∈ L.tube ∧
        Calibration.Bound (P.price ((2^n : ℝ) • w)) ψ (B / (2^n)^m)) :
    Thrift P m ψ := by
  apply thrift_of_dyadic_fare h cpt hp
  filter_upwards [cost] with n hn
  obtain ⟨w,wS,hw,g⟩ := hn
  refine ⟨w,wS,L.tube_subset_ctube hw, fun X => ?_⟩
  rw [h.fare_eq hw,Price.fare_m]
  exact g X

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
