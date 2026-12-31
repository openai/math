module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pulses
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Tap
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Print
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Tap the sides of a mark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory Limits DG Collapse Lab

variable {C : DGCat.{0}} {X Y : C.Obj} {f : X ⟶ Y}

namespace Pulses

variable {E : Type} [AddCommMonoid E] {m : E → Mark C} (l : Mark.Law m)
  {d} (p : Pulses (m d) f)
include l p

theorem pass (e) : Pass (m (d+e)) f := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := l.add d e X
  exact ⟨i.hom ≫ (m e).arrow _ ≫ j.inv, by
    rw [← Category.assoc, a, ← Category.assoc, ← b, Category.assoc, j.hom_inv_id,
      Category.comp_id]⟩

theorem drop {e} (z : (m (d + e)).arrow X = 0) : Drop (m e) f := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := l.add d e X
  unfold Drop
  rw [← cancel_mono ((m e).h.map i.hom), Category.assoc, ← Mark.naturality,
    ← Category.assoc, a, ← b, z, zero_comp, zero_comp]

end Pulses

variable {κ : Type} {M : Lab κ} {V : Venue M}

theorem Pulses.debt_eq {m : Mark V.C} {X Y : V.C.Obj} {f : X ⟶ Y}
    (p : Pulses m f) (s : m.Self)
    {a : Venue.Writer κ} {q} (h : V.Ink m a q)
    (t : IsCharge (C := V.C.triCat) (debt V a q)) :
    debt V a q X = debt V a q Y := by
  obtain ⟨Z,g,r⟩ := V.C.triCat.cone (m.arrow X)
  have z : debt V a q Z = 0 := sub_eq_zero.mpr (h Z (s.square r))
  obtain ⟨i,_⟩ := p
  rw [t.iso i, t r.ext, z, add_zero]

section

variable {E : Type} [AddCommMonoid E] [Module ℚ≥0 E] {m : E → Mark C} (l : Mark.Law m)
include l

theorem plus_side {d : E} {r q : ℚ≥0}
    (p : Pulses (m (r • d)) f) (le : r ≤ q) : Pass (m (q • d)) f := by
  obtain ⟨t,rfl⟩ := exists_add_of_le le
  rw [add_smul]
  exact p.pass l _


theorem minus_side {d e : E} {r q : ℚ≥0}
    (p : Pulses (m (r • d)) f) (le : r ≤ q)
    (h : (m (r • (d + e))).arrow X = 0) : Drop (m (q • e)) f := by
  obtain ⟨t,rfl⟩ := exists_add_of_le le
  apply p.drop l
  rw [add_smul, ← add_assoc, ← smul_add]
  obtain ⟨i,a⟩ := l.add (r • (d + e)) (t • e) X
  rw [← cancel_mono i.hom, a, h, zero_comp, zero_comp]

end

theorem translate_sub_flat {m n : Mark V.C} {v w : κ → ℝ}
    (f : m.Translates V.P v) (g : n.Translates V.P w)
    (flat : ∀ X, Nonempty (X ≅ n.obj X)) : m.Translates V.P (v-w) := by
  intro z hz
  refine ⟨one_pos, fun X => ?_⟩
  let u := z - rc (v-w)
  have b : u ∈ M.ctube := by simpa [u, mem_ctube]
  have e : u - rc w = z - rc v := by dsimp [u]; rw [map_sub, ← sub_add, add_sub_cancel_right]
  have t := (g _ b).fare X
  rw [← V.P.fare_iso _ (flat X).some, e, one_smul] at t
  rw [(f _ hz).fare, ← t]

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
