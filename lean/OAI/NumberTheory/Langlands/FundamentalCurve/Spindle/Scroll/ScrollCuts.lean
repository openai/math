module

import OAI.NumberTheory.Langlands.SplitFinite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll

/-!
# From stable cuts to the tray cells
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}
variable {d : Drum S ι X Y}
namespace Scroll
variable (a : Scroll d)

/-- Bundle of cuts in the flag cells. -/
abbrev Tray := ∀ i, a.F.Cell i

def read (x : Sb Y) : a.Tray :=
  fun i => a.slip i (d.atCut (a.k i) x)

lemma read_inf (x y) : a.read (x ⊓ y) = a.read x ⊓ a.read y := by
  funext i
  simp [read,Drum.atCut,beltAt_inf]

lemma read_bot : a.read ⊥ = ⊥ := funext fun i => by simp [read,Drum.atCut]
lemma read_top : a.read ⊤ = ⊤ := funext fun i => by simp [read,Drum.atCut]

lemma read_le {x y} (hx : d.g.split.Stable x) : a.read x ≤ a.read y ↔ x ≤ y := by
  constructor
  · intro h
    refine hx.le_of_block fun j => ?_
    obtain ⟨i,rfl⟩ := a.k.surjective j
    have e : d.atCut _ x ≤ d.atCut _ y := (a.slip i).le_iff_le.mp (h i)
    exact le_trans (show _ ≤ (d.atCut _ y).val from e) inf_le_left
  · intro h i
    exact (a.slip i).le_iff_le.mpr (show d.atCut _ x ≤ d.atCut _ y from inf_le_inf_right _ h)

lemma read_inj {x y} (hx : d.g.split.Stable x) (hy : d.g.split.Stable y)
    (e : a.read x = a.read y) : x = y :=
  le_antisymm ((a.read_le hx).mp e.le) ((a.read_le hy).mp e.ge)

lemma read_onto (u : a.Tray) : ∃ x, d.g.split.Stable x ∧ a.read x = u := by
  obtain ⟨k,e⟩ := (a.k.symm.piCongrLeft' (d.waist)).surjective
    (fun i => (a.slip i).symm (u i))
  obtain ⟨x,h,m⟩ := beltAt_onto d.g.split k
  refine ⟨x,h,funext fun i => ((a.slip i).eq_symm_apply).mp ?_⟩
  exact (m _).trans (congrFun e i)

def write (u : a.Tray) := (a.read_onto u).choose

lemma stable (u) : d.g.split.Stable (a.write u) := (a.read_onto u).choose_spec.1

lemma back (u) : a.read (a.write u) = u := (a.read_onto u).choose_spec.2

lemma forth {x} (hx : d.g.split.Stable x) : a.write (a.read x) = x :=
  a.read_inj (a.stable _) hx (a.back _)

lemma write_le (u v) : a.write u ≤ a.write v ↔ u ≤ v := by
  rw [← a.read_le (a.stable _), a.back,a.back]

variable [Measured C]

lemma rk_read {x} (hx : d.g.split.Stable x) :
    ∑ i, rk (a.read x i) = rk x := by
  simp only [read,a.size]
  exact (a.k.sum_comp (fun i => rk (d.atCut i x))).trans (rk_beltAt hx).symm

lemma rk_write (u) : rk (a.write u) = ∑ i, rk (u i) := by
  rw [← a.rk_read (a.stable _),a.back]

end Scroll

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
