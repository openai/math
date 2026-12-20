module
public import OAI.NumberTheory.ShaFiniteness.Fee.Suffix
public import OAI.NumberTheory.ShaFiniteness.Op.Perm
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Ortho

/-!
# Web prices in symmetric partitions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

open WC.Bundle

variable {D : Script} (C : Cabinet D) (s : C.menu)
variable {ι : Type} (b : D.S ⟶ᵢ fixed ι) (t : ι → Option Stamp)

theorem integral_block (w) (i) :
    ((C.slot s).can w).Integral ((C.slot s).can w) ((C.slot s).block b i) :=
  (C.full s).integral (Op.good_block ..) w w (by simp)

theorem good_block_suffix (i v) :
    (C.slot s).Good (((C.slot s).block b i).map (C.suffix s v)) :=
  (C.integral_block s b 0 i).rational.map (C.good_suffix s v)

theorem good_web [Finite ι] : (C.slot s).Good (C.web s b t) := by
  let := Fintype.ofFinite ι
  rw [web, ←Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction (C.slot s).good_bot (fun _ hx _ => Plate.Good.sup hx)
    (fun i _ => C.good_block_suffix s b i (t i))

theorem price_web [Fintype ι] (w) :
    ((C.slot s).can w).price (C.web s b t) =
      ∑ i, ((C.slot s).can w).price (((C.slot s).block b i).map (C.suffix s (t i))) :=
  ((C.slot s).block_ortho b).price_iSup (C.integral_block s b w)
    (fun _ => Hom.map_le_range _ _) (fun i => (C.good_block_suffix s b i _).can w)

theorem integral_perm (w) (π : HPerm D.S) :
    ((C.slot s).can w).Integral ((C.slot s).can w) ((C.slot s).vert (Op.perm π)) :=
  (C.full s).integral (Op.good_perm ..) w w (by simp)

def Even : Prop :=
  ∀ i j, ∃ π : HPerm D.S,
    (Op.perm π : D.R) * Op.block b i = Op.block b j * Op.perm π

theorem price_block_eq {X} {i j} {π}
    (e : (Op.perm π : D.R) * Op.block b i = Op.block b j * Op.perm π)
    (stab : ((C.slot s).vert (Op.perm π)).Stable X) (w) :
    ((C.slot s).can w).price (((C.slot s).block b i).map X) =
    ((C.slot s).can w).price (((C.slot s).block b j).map X) := by
  have left (ρ : HPerm D.S) : Function.LeftInverse
      ((C.slot s).vert (Op.perm ρ⁻¹)) ((C.slot s).vert (Op.perm ρ)) := by
    intro x
    rw [←Hom.mul_apply, ← BAction.vert_mul _ (Op.rat_perm ..) (Op.rat_perm ..),
      Op.perm_inv_mul, BAction.vert_one, Hom.one_apply]
  have ri := left π⁻¹
  rw [inv_inv] at ri
  have a := (C.integral_perm s w π).map_iso (C.integral_perm s w π⁻¹) (left π) ri
    (((C.slot s).block b i).map X)
  erw [BAction.block, ← Hom.mul_map, ← BAction.vert_mul _ (Op.rat_perm ..) (Op.rat_block ..),
    e, BAction.vert_mul _ (Op.rat_block ..) (Op.rat_perm ..), Hom.mul_map,
    stab.map_eq (left π).injective] at a
  unfold price
  exact congrArg _ a.symm

theorem price_block_suffix_eq (h : Even b) (i j v) (w) :
    ((C.slot s).can w).price (((C.slot s).block b i).map (C.suffix s v)) =
    ((C.slot s).can w).price (((C.slot s).block b j).map (C.suffix s v)) := by
  obtain ⟨π,e⟩ := h i j
  have stab : ((C.slot s).vert (Op.perm π)).Stable (C.suffix s v) :=
    C.act_suffix s v (D.rat_lift (Op.rat_perm ..))
  exact C.price_block_eq s b e stab w

theorem price_suffix_eq (h : Even b) [Fintype ι] (i v) (w) :
    ((C.slot s).can w).price (C.suffix s v) =
    Fintype.card ι * ((C.slot s).can w).price (((C.slot s).block b i).map (C.suffix s v)) := by
  rw [((C.slot s).block_ortho b).price_eq_sum (C.integral_block s b w)
      ((C.slot s).sum_block b) ((C.good_suffix s v).can w) (fun j => C.block_suffix s b j v)]
  simpa using (Finset.sum_congr (rfl : Finset.univ = _)
    (fun j _ => C.price_block_suffix_eq s b h j i v w))

theorem price_web_lb [Fintype ι] [Nonempty ι] (h : Even b) (w) {x : ℝ}
    (hx : ∀ i, x ≤ ((C.slot s).can w).price (C.suffix s (t i))) :
    x ≤ ((C.slot s).can w).price (C.web s b t) := by
  rw [C.price_web]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card ι by positivity)
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (hx i).trans_eq (C.price_suffix_eq s b h i _ w))

end OAI.NumberTheory.ShaFiniteness.Cabinet
