module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Reserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots

/-!
# Sparse Era layout leaving hub gap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply Mandate Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y} {g : ℝ}

/-- Expense at the chosen hubs. -/
structure BoothWide (P : Site l y) (g : ℝ) (j : ℚ) (z : Qty) : Prop where
  i : g * j ≤ z P.i
  k : g * j ≤ z P.j

structure LeanGap (L : Layout P) (g : ℝ) : Prop extends L.Weak where
  reserve : ∃ v : ℚ, (v : ℝ) < g ∧ L.Reserve v

lemma exists_gap (good : P.Good) (h : P.Clear g) : ∃ L : Layout P, LeanGap L g := by
  obtain ⟨v,vg,c⟩ := h.excess
  obtain ⟨L,l⟩ := Layout.reserve good c
  exact ⟨L,l.toWeak,v,vg,l⟩

lemma white_single {F : Face} {i : F} {v : ℚ}
    (vg : (v : ℝ) < g)
    {r} (slots : F.slots = {r})
    {x : Qty} (xs : F.supports (x.onSlots F.slots)) (xn : 0 ≤ x)
    {j : ℚ} (hj : 0 < j) (wide : g * j ≤ x i) :
    F.White (x.onSlots F.slots - Pi.single (i:Col) (v*j)) := by
  let z := x.onSlots F.slots - Pi.single (i:Col) (v*j)
  have si := Face.slot_mem i.property
  have pos : 0 < z i := by
    simp only [z,Pi.sub_apply,Qty.onSlots,ite_eq_left si, Pi.single_eq_same, sub_pos]
    have ac : 0 < (j:ℝ) := by exact_mod_cast hj
    exact_mod_cast (mul_lt_mul_of_pos_right vg ac).trans_le wide
  constructor
  · intro c hc
    rw [Pi.sub_apply, xs _ hc, Pi.single_eq_of_ne
      (fun (h : c = i) => hc (h.symm ▸ i.property)), sub_zero]
  · intro c
    by_cases e : c = i
    · subst c; exact pos.le
    rw [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_of_ne e, sub_zero,
      Qty.onSlots]
    split
    · exact xn _
    · exact le_rfl
  · intro r' hr
    rw [slots, Finset.mem_singleton] at si hr
    refine ⟨i.val.2, ?_⟩
    rw [hr, ← si]
    exact pos

lemma LeanGap.white {L : Layout P} (e : LeanGap L g) (good : P.Good)
    {x : Qty} (xx : P.F.White x)
    {j : ℚ} (hj : 0 < j) (w : BoothWide P g j x) :
    P.X.White (x.onSlots P.X.slots - ((L.C+1)*j) • P.X.extend L.hx) ∧
    P.Y.White (x.onSlots P.Y.slots - ((L.C+1)*j) • P.Y.extend L.hy) := by
  obtain ⟨_,vg,l⟩ := e.reserve
  rw [l.ext_x, l.ext_y]
  refine ⟨white_single vg good.left ?_ xx.nonneg hj w.i, white_single vg good.right ?_ xx.nonneg hj w.k⟩
  · intro c hc
    rw [Qty.onSlots]
    split
    · rename_i he
      rw [good.left, Finset.mem_singleton] at he
      refine xx.supports _ (fun h => ?_)
      have hY := (Finset.mem_union.mp h).resolve_left hc
      exact good.sane.diff (he.symm.trans (good.slot_y hY))
    · rfl
  · intro c hc
    rw [Qty.onSlots]
    split
    · rename_i he
      rw [good.right, Finset.mem_singleton] at he
      refine xx.supports _ (fun h => ?_)
      have hX := (Finset.mem_union.mp h).resolve_right hc
      exact good.sane.diff ((good.slot_x hX).symm.trans he)
    · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
