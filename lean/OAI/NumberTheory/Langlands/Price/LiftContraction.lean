module

public import OAI.NumberTheory.Langlands.Price.Chart
public import OAI.NumberTheory.Langlands.Price.LiftDef
public import OAI.NumberTheory.Langlands.Price.LinearDisk.LinearAPI
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Disk action and contraction for lifts
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology Metric
open scoped ComplexConjugate

variable {C D : TriCat.{0}} {W : C → ℂ} {z : ℂ}

/-- A charge of mass operator norm at most one. -/
structure UnitCharge (P : Price C) (W : C → ℂ) : Prop where
  charge : IsCharge W
  bound (X) : ‖W X‖ ≤ P.mass X

lemma UnitCharge.chart {P : Price C} (u : P.UnitCharge W) (c : P.Complete)
    (hz : ‖z‖ < 1) : P.Chart (P.Z + z • W) := by
  refine ⟨c, ?_, ‖z‖, norm_nonneg _, hz, ?_⟩
  · intro A X B t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, P.add t, u.charge t]
    ring
  · intro X
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
    exact mul_le_mul_of_nonneg_left (u.bound X) (norm_nonneg _)

@[expose] def Com.disk (P : Com C) (W : C → ℂ) (z : ℂ) : Com C :=
  ⟨P.1.deform (P.1.Z + z • W), P.2.deform _⟩

namespace UnitCharge

variable [Deformation] {P : Com C}

lemma disk_charge (u : P.1.UnitCharge W) (hz : ‖z‖ < 1) :
    (Com.disk P W z).1.Z = P.1.Z + z • W :=
  (u.chart P.2 hz).deform_charge

lemma disk_zero (u : P.1.UnitCharge W) : Com.disk P W 0 = P :=
  Subtype.ext ((u.chart P.2 (z := 0) (by simp)).unique (by simp)
    ((Disp.refl _).mono (by norm_num)))

lemma tendsto_disk (u : P.1.UnitCharge W) (hz : ‖z‖ < 1)
    {ι : Type*} {l : Filter ι} {p : ι → Com C} {w : ι → C → ℂ} {ζ : ι → ℂ}
    (h : ∀ᶠ i in l, (p i).1.UnitCharge (w i))
    (t : Tendsto p l (𝓝 P)) (k : P.1.OpLimit l w W)
    (r : Tendsto ζ l (𝓝 z)) :
    Tendsto (fun i => Com.disk (p i) (w i) (ζ i)) l (𝓝 (Com.disk P W z)) := by
  rw [tendsto_subtype_rng] at t ⊢
  apply (u.chart P.2 hz).tendsto _ t
  · exact (OpLimit.charge t).add (k.mul r)
  · filter_upwards [h,r.norm.eventually (gt_mem_nhds hz)] with i a b
    exact a.chart (p i).2 b

lemma continuousOn_disk (u : P.1.UnitCharge W) :
    ContinuousOn (Com.disk P W) (ball 0 1) := by
  intro z hz
  exact u.tendsto_disk (by simpa [mem_ball] using hz)
    (Eventually.of_forall (fun _ => u)) tendsto_const_nhds
    (OpLimit.const _ one_pos (by simpa using u.bound))
    continuousWithinAt_id

end UnitCharge

namespace Lift

variable [Deformation] [LinearDisk]

lemma unit (T : Lift C D) (P : Com C) (u : P.1.UnitCharge W) :
    (T.run P).1.UnitCharge (T.lin W) := by
  have lin (z : ℂ) (hz : ‖z‖ < 1) (X) :
      (T.run (Com.disk P W z)).1.Z X =
      (T.run (Com.disk P W 0)).1.Z X + z * T.lin W X := by
    rw [u.disk_zero,T.charge,T.charge,u.disk_charge hz,map_add,map_smul]
    rfl
  have b := LinearDisk.unit (P := fun z => (T.run (Com.disk P W z)).1) (T.lin W)
    ((continuous_subtype_val.comp T.continuous).comp_continuousOn u.continuousOn_disk) lin
  rw [u.disk_zero] at b
  exact ⟨T.isCharge u.charge,b⟩

lemma contract (T : Lift C D) (P : Com C) {k : ℝ} (hk : 0 ≤ k)
    (c : IsCharge W) (b : ∀ X, ‖W X‖ ≤ k * P.1.mass X) (Y) :
    ‖T.lin W Y‖ ≤ k * (T.run P).1.mass Y := by
  rcases hk.eq_or_lt with e|pos
  · subst k
    have : W = 0 := by
      funext X
      simpa using b X
    simp [this]
  have u : P.1.UnitCharge ((k : ℂ)⁻¹ • W) := by
    constructor
    · intro A X B t
      simp only [Pi.smul_apply,c t,smul_add]
    · intro X
      rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hk, inv_mul_le_iff₀ pos]
      exact b X
  have w := (T.unit P u).bound Y
  rwa [map_smul, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hk, inv_mul_le_iff₀ pos] at w

end Lift

@[expose] def barCharge (W : C → ℂ) : C → ℂ := fun X => conj (W X)

lemma barCharge_apply (W : C → ℂ) (X) : barCharge W X = conj (W X) := rfl

lemma bar_isCharge (h : IsCharge W) : IsCharge (barCharge W) := by
  intro A X B t; simp only [barCharge_apply,h t,map_add]

lemma UnitCharge.bar {P : Price C} (u : P.UnitCharge W) : P.UnitCharge (barCharge W) :=
  ⟨bar_isCharge u.charge, by simpa [barCharge_apply] using u.bound⟩

lemma unit_Z (P : Price C) : P.UnitCharge P.Z := ⟨P.isCharge,P.norm_Z_le_mass⟩

@[expose] def Com.shear (P : Com C) (z : ℂ) : Com C := disk P (barCharge P.1.Z) z

namespace Com

variable [Deformation]

lemma shear_charge (P : Com C) (hz : ‖z‖ < 1) :
    (shear P z).1.Z = P.1.Z + z • barCharge P.1.Z :=
  P.1.unit_Z.bar.disk_charge hz

lemma shear_zero (P : Com C) : shear P 0 = P :=
  P.1.unit_Z.bar.disk_zero

lemma shear_disp (P : Com C) (hz : ‖z‖ < 1) :
    ∃ d < (1:ℝ)/2, P.1.Disp (shear P z).1 d :=
  (P.1.unit_Z.bar.chart P.2 hz).exists_disp

lemma tendsto_shear {P : Com C} (hz : ‖z‖ < 1)
    {ι : Type*} {l : Filter ι} {p : ι → Com C} {ζ : ι → ℂ}
    (t : Tendsto p l (𝓝 P)) (r : Tendsto ζ l (𝓝 z)) :
    Tendsto (fun i => shear (p i) (ζ i)) l (𝓝 (shear P z)) :=
  P.1.unit_Z.bar.tendsto_disk hz (Eventually.of_forall (fun i => (p i).1.unit_Z.bar))
    t (OpLimit.charge (tendsto_subtype_rng.mp t)).conjugate r

lemma continuousOn_shear (P : Com C) : ContinuousOn (shear P) (ball 0 1) :=
  P.1.unit_Z.bar.continuousOn_disk

end Com
end OAI.NumberTheory.Langlands.Price
