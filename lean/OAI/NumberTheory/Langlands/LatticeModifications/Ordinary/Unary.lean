module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence
public import OAI.NumberTheory.Langlands.Spec

import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Forward specializing a unary raw plan
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ordinary

open scoped Ac

variable {K : Ac.{0}} [Tensor K] (b : Book K Sigil) {S T : WireSys K}

def offer (f : S.Spec T) (x : (role b S).Plan) : (role b T).Plan :=
  fun a => f.sp (x a)

/-- On sigils of at most one slot, specialization preserves alignment
literally: the single-slot containment conditions commute by incidence
and cylinder-preservation. This avoids a lift-vs-repair argument. -/
lemma offer_on (f : S.Spec T) {x : (role b S).Plan}
    (hb : ∀ a, b.Strong a)
    {s} (hs : ∀ w, w ⊆ s → w ≠ ∅ → Single w)
    (hx : x.On s) :
    (offer b f x).On s := by
  rw [role_iff] at *

  let y : ∀ a, T.pred (b.v a) := offer b f x
  intro w hw
  classical
  change (if Single w then y w ⊓ bound b T w y else bound b T w y) = y w
  by_cases hw0 : w = ∅
  · subst w
    rw [ite_eq_right not_single_empty, bound_empty]
    change ⊤ = f.sp (x ∅)
    rw [hx.empty,f.sp_top]
  rw [ite_eq_left (hs w hw hw0),inf_eq_left,le_bound]
  intro a ha
  have t := f.mono (hx.span hb ha.le hw)
  let e := ((hb s).mul_iso (A:=a) ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset ha.le⟩ hw).iso
  change _ ≤ f.sp (S.map e.hom (S.ten.cyl _ _)) at t
  erw [f.sp_map_iso,f.sp_cyl] at t
  exact t

open Supply

lemma offer_ticket (f : S.Spec T) {x : (role b S).Plan}
    (hb : ∀ a, b.Strong a)
    (p : Ticket) (h : p.shape.slots.card = 1)
    (hx : x.On ({p} : Tray).sigils) :
    (offer b f x).On ({p} : Tray).sigils := by
  refine offer_on b f hb (fun w hw ne => ?_) hx
  have hm : w.forget ⊆ p.badges :=
    (Sigils.forget_mono hw).trans (by simp [Tray.sigils,Tray.badges])
  refine le_antisymm ?_ ?_
  · rw [← h]
    refine Finset.card_le_card ?_
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨k.col,(p.badge_spec (hm hk)).2.1,rfl⟩
  · exact Finset.card_pos.mpr (((Finset.nonempty_iff_ne_empty.mpr ne).image _).image _)

end OAI.NumberTheory.Langlands.LatticeModifications.Ordinary
