module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Branch
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Geo

/-!
# Studio

Bi-phase brushes and canvas specifications for a branch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Real MeterTree Rates

variable {g : Bounds} {pair run : Bool} {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ}

/-- One branch with controls. -/
structure Studio (g : Bounds) (pair run : Bool) (ι : Type)
    [Fintype ι] [DecidableEq ι] (u : ℝ) where
  z : Branch g pair run
  v : Control g.b pair ι
  hu : 0 < u
  hv : v.Plausible g.p g.K g.B g.s u run

namespace Studio

variable (S : Studio g pair run ι u)
local notation "T" => g.tree pair run

def coil : (T).Coil := (T).loom g.p (fun _ => S.v.shear)

def early : Matrix (T).Row (T).Row ℚ := if S.z.lit then (S.coil.top 1).mat else 1

def late : Matrix (T).Row (T).Row ℚ :=
  if S.z.lit then (S.coil.bottom 1).mat else S.coil.mat

lemma multiply : S.late * S.early = S.coil.mat := by
  rw [late, early]; split <;> simp [Coil.split]

lemma T_pos : 0 < S.v.T := (div_pos S.hu g.B_pos).trans_le S.hv.pos

lemma shear : Bound g.p g.pad S.v.shear := by
  obtain ⟨k, e, hk⟩ := S.hv.shear
  refine ⟨k, ?_, e⟩
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  linarith [g.pad_ok]

lemma clean : Clean g.p g.pad S.coil := by
  refine loom_clean ?_ (fun _ _ _ => S.shear)
  change (g.b:ℤ) ≤ g.pad
  exact_mod_cast (show (g.b:ℝ) ≤ g.pad by linarith [g.pad_ok, g.kilo])

structure Smooth (M : Matrix (T).Row (T).Row ℚ) : Prop where
  diag (i) : M i i = 1
  flow {i j} (hne : i ≠ j) (h : M i j ≠ 0) : S.z.stripe j < S.z.stripe i
  step {i j} (hne : i ≠ j) (h : M i j ≠ 0) : StepBound g.p g.pad i j (M i j)

lemma smooth_mat {C : (T).Coil} (h : Clean g.p g.pad C) : S.Smooth C.mat where
  diag := C.mat_diag
  flow hij h' := S.z.stripe_mono (C.mat_tier hij h')
  step _ h' := h.mat g.p.prop.ne_zero h'

lemma smooth_early : S.Smooth S.early := by
  rw [early]
  split
  · exact S.smooth_mat (S.clean.top _)
  constructor
  · simp
  · simp +contextual
  · simp +contextual

lemma smooth_late : S.Smooth S.late := by
  rw [late]
  split
  · exact S.smooth_mat (S.clean.bottom _)
  · exact S.smooth_mat S.clean

lemma inside {i j} (hne : i ≠ j) (h : S.early i j ≠ 0) :
    S.z.lit = true ∧ S.z.mark i = true ∧ S.z.mark j = true := by
  rw [early] at h
  split at h
  · rename_i l
    obtain ⟨x, y⟩ := S.coil.top_levels 1 hne h
    exact ⟨l, (S.z.mark_iff _).mpr ⟨l, x⟩, (S.z.mark_iff _).mpr ⟨l, y⟩⟩
  · simp [hne] at h

lemma tied (l : S.z.lit = true) (D : (T).Dial) {i j} (h : S.late i j ≠ 0) :
    temp (narrow D 1) i = temp (narrow D 1) j := by
  rw [late, ite_eq_left l] at h
  exact S.coil.bottom_temp 1 D (S.z.lit_ok l).1 h

def swatch (M : Matrix (T).Row (T).Row ℚ) : Sheet.Swatch (T).Row ι :=
  fun i j => (M i j : ℝ) • S.v.hues i.2 j.2

variable (X : Lane pair → Traj g.p ι)

def shot (i : (T).Row) := (X i.2).shift (S.z.recut i.1)

structure Canvas (y : (T).Row → Sheet g.p ι) : Prop where
  valid (i) : (y i).Valid g.s (depth g.s u) (S.shot X i)
  trajectory (i) : (y i).T = S.shot X i
  ready {M} (sm : S.Smooth M) : Sheet.Ready y g.s M (S.swatch M)
  clear : Clear (depth g.s u) y (fun _ => S.v.shear)

variable {S X}

lemma Canvas.reasonable {y} (c : S.Canvas X y) (i) :
    (S.shot X i).Sane ∧ (S.shot X i).Bounded (body g.s) := by
  rw [← c.trajectory]
  have h := c.valid i
  exact ⟨h.sane, _, c.clear.pos, _, _, h.bounds, h.thick_g, h.thick_b⟩

end Studio

namespace Bounds

local notation "T" => g.tree pair run

def room (g : Bounds) : ℤ := g.pad * (2*g.N+2:ℤ)
def shiftCost (i : (T).Row) : ℤ := g.pad * ((T).tier i:ℤ)

lemma shiftCost_mem (i : (T).Row) : shiftCost i ∈ Set.Icc 0 g.room := by
  rw [shiftCost, room]
  have := g.tree_le pair run
  have := tier_le i
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (by omega) (by positivity)⟩

lemma goes_far : 2 + ((T).b:ℤ)*(T).N ≤ g.room := by
  have h : (g.b:ℤ)+2 ≤ g.pad := by
    exact_mod_cast (show (g.b:ℝ)+2 ≤ g.pad by linarith [g.pad_ok, g.kilo])
  change 2 + (g.b:ℤ)*(T).N ≤ g.pad * (2*g.N+2:ℤ)
  have h' : ((T).N:ℤ) ≤ g.N := by exact_mod_cast g.tree_le pair run
  nlinarith

lemma padded (g : Bounds) : 1+(g.pad:ℤ) ≤ g.room := by
  have : (1:ℤ) ≤ g.pad := by
    exact_mod_cast (show (1:ℝ) ≤ g.pad by linarith [g.pad_ok, g.kilo])
  unfold room
  nlinarith

lemma abs_pow {k : ℤ} (hk : |k| ≤ 2*g.room) :
    (g.p.val:ℝ)^k.natAbs ≤ g.shadow := by
  apply le_trans _ g.shear
  apply pow_le_pow_right₀ (by exact_mod_cast g.p.prop.one_lt.le)
  apply Int.ofNat_le.mp
  push_cast
  refine hk.trans ?_
  unfold room; nlinarith

lemma step_pow {i j : (T).Row} {a : ℚ} (ha : StepBound g.p g.pad i j a) :
    ∃ k : ℤ, |k| ≤ shiftCost i - shiftCost j ∧ a = (g.p.val:ℚ)^k := by
  simpa [StepBound, Bound, shiftCost, mul_sub] using ha

lemma step_small {i j : (T).Row} {a : ℚ} (ha : StepBound g.p g.pad i j a) :
    ‖(a:ℝ)‖ ≤ g.shadow := by
  obtain ⟨k, hk, rfl⟩ := step_pow ha
  have d : 1 ≤ (g.p.val:ℝ) := by exact_mod_cast g.p.prop.one_lt.le
  push_cast
  rw [Real.norm_of_nonneg (by positivity)]
  have h : |k| ≤ 2*g.room := by
    linarith [(shiftCost_mem i).1, (shiftCost_mem i).2, (shiftCost_mem j).1]
  apply le_trans _ (abs_pow h)
  rw [← zpow_natCast]
  exact zpow_right_mono₀ d (by omega)

end Bounds
end OAI.NumberTheory.Langlands.LatticeModifications.Engine

