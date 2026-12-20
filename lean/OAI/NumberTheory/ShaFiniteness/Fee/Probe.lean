module
public import OAI.NumberTheory.ShaFiniteness.Fee.Block
public import OAI.NumberTheory.ShaFiniteness.Fee.Defs

/-!
# Probe properties
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Fee
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits NSA

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script}

theorem OkMat.good {A : D.Bop} (h : OkMat D A) : A.Good := fun σ => (h σ).1

theorem OkMat.rat {A : D.Bop} (h : OkMat D A) : A.Rat := h.good.rat

theorem OkMat.pure {A : D.Bop} (h : OkMat D A) : A.Pure := fun σ => (h σ).2

namespace Probe

variable {C : Stage} {V : C.Obj} (p : Probe D) (P : BAction D V)

theorem comp_BA : P.act p.B * P.act p.A = 1 := by
  rw [← P.act_mul p.okB.rat p.okA.rat, p.inv₁, P.act_one]

theorem comp_AB : P.act p.A * P.act p.B = 1 := by
  rw [← P.act_mul p.okA.rat p.okB.rat, p.inv₂, P.act_one]

theorem bijective_A : Function.Bijective (P.act p.A) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨P.act p.B, ?_, ?_⟩
  · intro x; rw [← Hom.mul_apply,p.comp_BA,Hom.one_apply]
  · intro x; rw [← Hom.mul_apply,p.comp_AB,Hom.one_apply]

end Probe

def Available (M : Menu) (s : Stamp) (t : Option Stamp) : Prop :=
  ∀ v, t = some v → v ∈ M ∧ v.Thin s

open Classical in
/-- Request a slot; if not prescribed or invalid, return none. -/
def request (M : Menu) (s : Stamp) : Option Stamp → Option M
  | none => none
  | some t => if h : t ∈ M ∧ t.Thin s then some ⟨t,h.1⟩ else none

variable {M : Menu} {s : Stamp}

theorem request_spec {t v} (h : request M s t = some v) :
    t = some v.val ∧ v.val.Thin s := by
  cases t with
  | none => cases h
  | some _ =>
    rw [request] at h
    split at h
    · rename_i hv
      cases h
      exact ⟨rfl,hv.2⟩
    · cases h

@[simp] theorem request_none (M : Menu) (s : Stamp) : request M s none = none := rfl

theorem request_some {t : M} (h : t.val.Thin s) :
    request M s (some t.val) = some t := by
  rw [request,dite_eq_left ⟨t.prop,h⟩]

theorem map_request_val {t} (h : Available M s t) :
    (request M s t).map Subtype.val = t := by
  cases t with
  | none => rfl
  | some t =>
    rw [request_some (t := ⟨t,(h _ rfl).1⟩) (h _ rfl).2]
    rfl

def keep (M : Menu) (s : Stamp) (t : Option Stamp) : ℝ :=
  (request M s t).elim 1 (fun v => 1 - v.val.width / s.width)

theorem keep_nonneg (M : Menu) (s : Stamp) (t) : 0 ≤ keep M s t := by
  unfold keep
  cases h : request M s t with
  | none => exact zero_le_one
  | some v =>
    exact sub_nonneg.mpr ((div_le_one s.width_pos).mpr (request_spec h).2.width_le)

theorem keep_le_one (M : Menu) (s : Stamp) (t) : keep M s t ≤ 1 := by
  unfold keep
  cases request M s t with
  | none => exact le_rfl
  | some v => exact sub_le_self _ (div_pos v.val.width_pos s.width_pos).le

/-- Proportion for probe cuts. -/
def Probe.keep (p : Probe D) (M : Menu) (s : Stamp) : ℝ :=
  ∑ i, (Op.block p.block i : D.R).rank * Fee.keep M s (p.thinner i)

theorem Probe.keep_nonneg (p : Probe D) (M : Menu) (s : Stamp) : 0 ≤ p.keep M s :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Op.rank_nonneg _) (Fee.keep_nonneg ..))

theorem Probe.keep_le_one (p : Probe D) (M : Menu) (s : Stamp) : p.keep M s ≤ 1 := by
  rw [← Op.sum_rank_block (K := D.K) (G := Gate) p.block]
  exact Finset.sum_le_sum (fun _ _ => mul_le_of_le_one_right (Op.rank_nonneg _) (Fee.keep_le_one ..))

end OAI.NumberTheory.ShaFiniteness.Fee
