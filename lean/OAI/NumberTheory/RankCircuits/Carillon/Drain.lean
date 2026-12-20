module
public import OAI.NumberTheory.RankCircuits.Carillon.Depot
public import OAI.NumberTheory.RankCircuits.Carillon.Sound
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

/-- No score charge increases, from X to Y. -/
def Drains (D : Instrument E V) (X Y : V.Pt) : Prop :=
  ∀ a, D.dense a Y ≤ D.dense a X

variable {D : Instrument E V} {X Y : V.Pt} {r : Row} {t : ℝˢ}

theorem Drains.rate (h : D.Drains X Y) (r t) : D.rateAt r t Y ≤ D.rateAt r t X :=
  h (j E r t)

theorem Drains.pitch (h : D.Drains X Y) (r t v) :
    D.pitchAt r t v Y ≤ D.pitchAt r t v X :=
  h (axial E r t v)

private theorem fire_single (h : D.Drains X Y) {f : Fuel} (m : f.Has r t) :
    D.rateAt r t X - D.rateAt r t Y ≤ (D.fire f X).val - (D.fire f Y).val := by
  have pe : D.penalty f Y ≤ D.penalty f X := h _
  rw [D.fire_apply,D.fire_apply,Scale.R.val_add,Scale.R.val_add,add_sub_add_comm]
  refine le_add_of_le_of_nonneg ?_ (sub_nonneg.mpr pe)
  rw [rate_apply,rate_apply]
  cases f using Fuel.cases
  · rw [Fuel.has_one] at m; rcases m with ⟨rfl,rfl⟩
    rw [Fuel.total_one,Fuel.total_one]
    exact le_rfl
  rw [Fuel.total_pair,Fuel.total_pair,Scale.R.val_add,Scale.R.val_add,add_sub_add_comm]
  rw [Fuel.has_pair] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact le_add_of_le_of_nonneg le_rfl (sub_nonneg.mpr (h _))
  · exact le_add_of_nonneg_of_le (sub_nonneg.mpr (h _)) le_rfl

theorem rateAt_le_fire (D : Instrument E V) {f : Fuel} (m : f.Has r t) (X) :
    D.rateAt r t X ≤ (D.fire f X).val := by
  rw [fire_apply,Scale.R.val_add]
  refine le_add_of_le_of_nonneg ?_ ((D.penalty f).nonneg X)
  rw [rate_apply]
  cases f using Fuel.cases
  · rw [Fuel.has_one] at m; rcases m with ⟨rfl,rfl⟩; rw [Fuel.total_one]; exact le_rfl
  rw [Fuel.total_pair,Scale.R.val_add]
  rw [Fuel.has_pair] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact le_add_of_le_of_nonneg le_rfl (Loss.nonneg ..)
  · exact le_add_of_nonneg_of_le (Loss.nonneg ..) le_rfl

structure Sloped (D : Instrument E V) (r : Row) (t : ℝˢ) (X : V.Pt) : Prop where
  cap : D.rateAt r t X ≤ Q 459
  drop (Y : V.Pt) : D.Drains X Y →
    D.rateAt r t X - D.rateAt r t Y ≤ Q 459 * len X Y

open Tally
variable [A.BoxCompact] {S : V.Pt} {p : Permit}

theorem Fired.speed {d : Tag} (h : D.Fired p S d X) (dep : D.Depot S) (Y) :
    (D.cost d X).val - (D.cost d Y).val ≤ Q 458 * len X Y := by
  obtain ⟨w,F,c⟩ := h
  have k : D.cost d X - D.cost d Y ≤ topS.res (Q 457) * X.d Y := by
    have m : fid w F Y ≤ fid w F X + X.d Y ^ 2/2 + topS.res (Q 457) * X.d Y := by
      unfold fid; focus_sum; intro i
      have e : X.d (F i) ≤ topS.res (Q 457) := by rtrop [dep.span c.output (c.input i)]
      cash [Pt.d_triangle Y X (F i),Pt.d_comm Y X]
    cash [c.gap Y]
  unfold len; xrtrop only [k,X.d_nonneg Y]

theorem Fired.sloped {f c} (h : D.Fired p S (.burn f c) X)
    (dep : D.Depot S) (m : f.Has r t) : D.Sloped r t X := by
  have k := ((Tag.ok_burn ..).mp h.ok).2
  have lo : (Q 251)⁻¹ ≤ (topS.res c).val := by xrtrop only [k.mod_g,k.1]
  constructor
  · have b := dep.cost h
    rw [cost_burn_apply _ _ k,Scale.R.val_mul] at b
    trop only [lo,b,rateAt_le_fire D m X]
  intro Y g
  have b := h.speed dep Y
  rw [cost_burn_apply _ _ k,cost_burn_apply _ _ k,Scale.R.val_mul,Scale.R.val_mul,
    ← mul_sub] at b
  exact (fire_single g m).trans (by trop only [lo,b,len_nonneg X Y])

end Harp.Instrument
end OAI.NumberTheory.RankCircuits
