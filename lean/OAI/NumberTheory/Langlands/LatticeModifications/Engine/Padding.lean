module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Studio
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Scale
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-!
# Padding lattice guards

Sufficient room for turn-normalized transports on upper frames;
both the early and late brush consequently have integral actions
at either guard, as their entries obey the same tier-displacement
bounds as the elementary shears.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Real MeterTree Rates
open Matrix Period
open scoped Matrix.Norms.Operator

variable {g : Bounds} {pair run : Bool} {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ}

section Scale

variable {p : Nat.Primes}

private def grow (A : GL ι ℚ_[p.val]) (k : ℤ) := uniform p.val ι ^ k * A

@[simp] private lemma grow_zero (A : GL ι ℚ_[p.val]) : grow A 0 = A := by simp [grow]

private lemma grow_mono (A : GL ι ℚ_[p.val]) {j k : ℤ} (h : k ≤ j) :
    Period.lat (grow A j) ≤ Period.lat (grow A k) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + k := ⟨(j-k).toNat, by omega⟩
  rw [grow, zpow_add, zpow_natCast, mul_assoc]
  exact lat_uniform_pow _ _

private lemma grow_permit (A : GL ι ℚ_[p.val]) {i j k : ℤ} (h : j ≤ k + i) :
    Permits (grow A i) (grow A j) ((p.val:ℚ)^k) := by
  have e (x) : Period.lin (grow A (k+i)) x =
      ((p.val:ℚ)^k) • Period.lin (grow A i) x := by
    rw [grow, zpow_add, mul_assoc, lin_mul, lin_apply]
    change (uniform p.val ι ^ k).val *ᵥ Period.lin (grow A i) x = _
    rw [uniform, ← map_zpow, ← Rat.cast_smul_eq_qsmul ℚ_[p.val]]
    change (Matrix.scalar ι _) *ᵥ _ = _
    rw [Matrix.scalar_apply, Units.val_zpow_eq_zpow_val]
    ext
    simp [mulVec_diagonal]
  intro x hx
  apply grow_mono A h
  obtain ⟨x, rfl⟩ := (Period.lin (grow A i)).surjective x
  rw [← e, mem_lat, LinearEquiv.symm_apply_apply]
  rwa [mem_lat, LinearEquiv.symm_apply_apply] at hx

private lemma away_keep (k : ℤ) (q : ℕ) [Fact q.Prime] (h : q ≠ p.val)
    (A : GL ι ℚ_[q]) (x) (hx : x ∈ Period.lat A) :
    ((p.val:ℚ)^k) • x ∈ Period.lat A := by
  have he : ‖(p.val:ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Fact.out).mpr h)
  rw [mem_lat, ← Rat.cast_smul_eq_qsmul ℚ_[q], map_smul, norm_smul]
  simpa [norm_zpow, he] using mem_lat.mp hx
end Scale

namespace Studio

variable (S : Studio g pair run ι u)
local notation "T" => g.tree pair run

open Bounds

variable (X : Lane pair → Traj g.p ι) (G B : GL ι ℚ_[g.p.val])

private def pad (G : GL ι ℚ_[g.p.val]) (d : ℤ) (i : (T).Row) :=
  grow G (d - shiftCost i)

private lemma pad_thick (G : GL ι ℚ_[g.p.val]) {Λ : Period ι}
    (h : (Λ.atP G).Thick (pot g.s 0.040))
    {d : ℤ} (hd : |d| ≤ g.room) (i : (T).Row) :
    (Λ.atP (pad G d i)).Thick (body g.s) := by
  have cost := shiftCost_mem i
  have hk : |d - shiftCost i| ≤ 2*g.room := by
    obtain ⟨_, _⟩ := cost
    rw [abs_le] at hd ⊢
    omega
  apply (h.scale (d - shiftCost i)).mono
  exact (mul_le_mul_of_nonneg_left (abs_pow hk) (by positivity)).trans g.twilight

private lemma pad_permit (G : GL ι ℚ_[g.p.val]) (d : ℤ) {i j : (T).Row}
    {a : ℚ} (h : a ≠ 0 → StepBound g.p g.pad i j a) :
    Permits (pad G d j) (pad G d i) a := by
  by_cases he : a = 0
  · intro _ _
    rw [he, zero_smul]
    exact zero_mem _
  obtain ⟨k, hk, rfl⟩ := step_pow (h he)
  rw [abs_le] at hk
  exact grow_permit G (by omega)

open Digit

variable (cols : (g.tree pair run).Row → ℝ → Submodule (AinfC g.p) (ι → FrameC g.p))

private def paper (i : (T).Row) : Sheet g.p ι where
  «T» := S.shot X i
  g := pad G (-g.room) i
  b := pad B g.room i
  col := cols i

private lemma paper_ready (hx : S.v.Safe g.R g.s u X)
    {M} (sm : S.Smooth M) :
    Sheet.Ready (paper S X G B cols) g.s M (S.swatch M) where
  feeds {i j} hij h := by
    refine ⟨pad_permit G (-g.room) (fun h' => sm.step hij h'),
      pad_permit B g.room (fun h' => sm.step hij h'), ?_⟩
    intro q _ hq x hk
    change _ ∈ Period.lat ((X i.2).Λ.fin q)
    obtain ⟨k, _, e⟩ := step_pow (sm.step hij h)
    rw [e, hx.away _ j.2 q hq]
    exact away_keep _ _ hq _ x hk
  size hij h := by
    rw [swatch, norm_smul]
    exact (mul_le_mul (step_small (sm.step hij h)) (S.hv.faint _ _)
      (norm_nonneg _) g.shadow_pos.le).trans g.sunrise
  near {i j} _ _ := by
    change ‖(M i j : ℝ) • ((X i.2).Λ.real * (X j.2).Λ.real⁻¹).val -
      S.swatch M i j‖ ≤ _
    rw [hx.real, swatch, sub_self, norm_zero]
    positivity

include S in
private lemma dep_pos : 0 < depth g.s u := mul_pos (by positivity) S.hu

private lemma paper_clear
    (hb : ∀ i, Fr.Bounds G B (S.shot X i).M (depth g.s u))
    (hc : ∀ i, Caned (depth g.s u) (paper S X G B cols i)) :
    Clear (depth g.s u) (paper S X G B cols) (fun _ => S.v.shear) where
  pos := dep_pos S
  caned := hc
  edge e := pad_permit G (-g.room) (S.clean.ins e)
  pair hp z := pad_permit G (-g.room) (S.clean.normal hp z)
  room := by
    refine ⟨g.room, G, fun i => (hb i).upper, ?_, goes_far, ?_⟩
    · intro i
      have h : -g.room - shiftCost i ≤ -g.room + 0 := by
        linarith [(shiftCost_mem i).1]
      have h' := grow_permit G h
      rw [grow_zero] at h'
      exact h'
    · intro _ z
      obtain ⟨k, hk, eq⟩ := S.shear
      exact ⟨k, eq, le_trans (add_le_add le_rfl ((le_abs_self k).trans hk)) g.padded⟩

variable {X}

public lemma canvas [GeoAPI] (hx : S.v.Safe g.R g.s u X) :
    ∃ y, S.Canvas X y := by
  obtain ⟨A, H, h⟩ := hx.guards
  have hb i : Fr.Bounds A H (S.shot X i).M (depth g.s u) :=
    (h i.2).2.2 _ (S.z.recut_mem _)
  have rp : 0 ≤ g.room := by linarith [g.padded]
  have pb i : Fr.Bounds (pad A (-g.room) i) (pad H g.room i)
      (S.shot X i).M (depth g.s u) := by
    obtain ⟨_, _⟩ := shiftCost_mem i
    apply (hb i).widen
    · simpa only [pad, grow_zero] using grow_mono A (show -g.room - shiftCost i ≤ 0 by omega)
    · simpa only [pad, grow_zero] using grow_mono H (show 0 ≤ g.room - shiftCost i by omega)
  choose c hc using fun i => GeoAPI.columns (S.shot X i) (pad A (-g.room) i)
    (pad H g.room i) (dep_pos S) (pb i).upper
  change ∀ i, Caned (depth g.s u) (paper S X A H c i) at hc
  refine ⟨paper S X A H c, ?_, fun _ => rfl, fun sm => paper_ready S X A H c hx sm,
    paper_clear S X A H c hb hc⟩
  intro i
  exact ⟨hx.sane i.2 _ (S.z.recut_mem _), Traj.See.refl _ _, pb i,
    pad_thick A (h i.2).1 (by rw [abs_neg, abs_of_nonneg rp]) i,
    pad_thick H (h i.2).2.1 (by rw [abs_of_nonneg rp]) i,
    (hc i).col_le, (hc i).lift⟩

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Engine

