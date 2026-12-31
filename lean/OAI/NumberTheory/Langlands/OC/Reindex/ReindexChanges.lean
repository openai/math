module

public import OAI.NumberTheory.Langlands.OC.Reindex
public import OAI.NumberTheory.Langlands.OC.Scale.Rescale
import all OAI.NumberTheory.Langlands.OC.Reindex

/-!
# Reindexings for changes
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC
namespace Reindex

variable {s t : Scale} {F : LField}

theorem rep_divisor {c : ℝ} (r : Reindex s t c) {m : Divisor t F} {d} (h : m.Rep d) :
    (r.divisor m).Rep (fun i v => d (r.along i) v * ((t.K (r.along i) : ℝ) / s.K i)) :=
  r.rep h

theorem same_along (e : s.ι → t.ι) (hU hD) : (same e hU hD).along = e := by
  rfl

variable (s)

def stationary : Reindex s s 1 where
  pos := one_pos
  along := id
  filter := tendsto_id
  tendsto := by
    let e := (@same s s id tendsto_id (.of_forall fun _ => rfl)).tendsto
    rw [same_along] at e
    exact e

theorem stationary_divisor (m : Divisor s F) : (stationary s).divisor m = m := by
  have h := (stationary s).rep_divisor m.isRep
  have e (i) : (s.K ((stationary s).along i) : ℝ) / s.K i = 1 :=
    div_self (show (s.K i : ℝ) ≠ 0 by exact_mod_cast (s.K_pos i).ne')
  simp only [e, mul_one] at h
  exact h.unique m.isRep

variable (c : {x : ℝ // 0 < x})

def rescaling : Reindex s (s.rescale c) c.val :=
  ⟨c.property, id, tendsto_id, s.rescale_ratio c⟩

def undoRescaling : Reindex (s.rescale c) s c.val⁻¹ where
  pos := inv_pos.mpr c.property
  along := id
  filter := tendsto_id
  tendsto := by
    have h := (s.rescale_ratio c).inv₀ (inv_ne_zero c.property.ne')
    simp only [inv_div] at h
    exact h

theorem rescaling_space (X) :
    (rescaling s c).space ((undoRescaling s c).space X) = X := rfl

theorem rescaling_divisor (m : Divisor s F) :
    (rescaling s c).divisor ((undoRescaling s c).divisor m) = m := by
  refine ((rescaling s c).rep_divisor ((undoRescaling s c).rep_divisor m.isRep)).unique ?_
  convert m.isRep using 1
  funext i v
  change m.rep i v * ((s.K i : ℝ) / (s.rescale c).K i) *
    (((s.rescale c).K i : ℝ) / s.K i) = _
  have h : (s.K i : ℝ) ≠ 0 := by exact_mod_cast (s.K_pos i).ne'
  have k : ((s.rescale c).K i : ℝ) ≠ 0 := by exact_mod_cast ((s.rescale c).K_pos i).ne'
  rw [mul_assoc, ← inv_div, inv_mul_cancel₀ (div_ne_zero k h), mul_one]
