module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Passive
public import OAI.NumberTheory.Langlands.IsoA.MapFlag

/-! Notation for two edge extensions on a triple tensor power. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections
open scoped Ac
open Arith

/-- The edge from first slot into middle, or into last slot. -/
inductive Tip
  | mid
  | last

namespace Tip

section

variable {C : Ac} [Tensor C]

def iso (e : Tip) (X : C) :
    IsoA ((X ⊗ₒ X) ⊗ₒ X) (X ⊗ₒ X ⊗ₒ X) :=
  match e with
  | mid => tAssoc X X X
  | last => (tAssoc X X X).trans ((IsoA.refl X).tensor (tBraid X X))


theorem iso_last (X : C) :
    (last.iso X).hom = (tAssoc X X X).hom ≫ₐ X ◁ₐ (tBraid X X).hom :=
  rfl

theorem natural {X Y : C} (e : Tip) (f : Mor X Y) :
    ((f ⊗ₐ f) ⊗ₐ f) ≫ₐ (e.iso Y).hom =
    (e.iso X).hom ≫ₐ (f ⊗ₐ (f ⊗ₐ f)) := by
  cases e with
  | mid => exact tAssoc_nat ..
  | last =>
    rw [iso_last, iso_last, ← Mor.seq_assoc, tAssoc_nat,
      Mor.seq_assoc, Mor.seq_assoc, ← tMap_seq, ← tMap_seq,
      tBraid_nat, Mor.seq_aid, Mor.aid_seq]

end

variable {R : Arith} (e : Tip) (A : R.Bundle)

abbrev sq := A.tensor A
abbrev cube := A.tensor (sq A)

theorem iso_map :
    ((sq A).tensor A).map (cube A) (e.iso A.obj).hom = (e.iso A.gen).hom := by
  cases e with
  | mid => exact Bundle.map_tAssoc_hom ..
  | last =>
    rw [iso_last, iso_last, Bundle.map_seq _ (cube A), Bundle.map_tAssoc_hom,
      Bundle.map_tensor, Bundle.map_tBraid_hom, Bundle.map_aid]

/-- Cylinder extending a wire pair to a triple. -/
def cyl : RankHom (sq A).Cut (cube A).Cut :=
  (e.iso A.gen).rankHom.comp (up (sq A) A)

theorem cyl_scale : (e.cyl A).scale = A.rank := by
  rw [cyl, RankHom.comp_scale, IsoA.scale_rankHom, up_scale, one_mul]

def extend (x : (sq A).Cut) (z : A.Cut) : (cube A).Cut :=
  (e.iso A.gen).hom.push (x.tensor z)

theorem extend_top (x : (sq A).Cut) :
    e.extend A x ⊤ = e.cyl A x := by
  rw [extend, ← up_apply]
  rfl

theorem extend_map (B : R.Bundle) (f : Mor A.gen B.gen)
    (x : (sq A).Cut) (z : A.Cut) :
    (f ⊗ₐ (f ⊗ₐ f)).push (e.extend A x z) =
      e.extend B ((f ⊗ₐ f).push x) (f.push z) := by
  rw [extend, extend, ← Mor.seq_push, ← e.natural, Mor.seq_push, Sb.push_tensor]

theorem extend_mono {x y : (sq A).Cut} {z w} (hx : x ≤ y) (hz : z ≤ w) :
    e.extend A x z ≤ e.extend A y w :=
  Mor.push_mono _ (Sb.tensor_mono hx hz)

theorem extend_cyl {x y : (sq A).Cut} (hx : x ≤ y) (z : A.Cut) :
    e.extend A y z ⊓ e.cyl A x = e.extend A x z := by
  have h : y.tensor z ⊓ up (sq A) A x = x.tensor z := by
    rw [Sb.tensor_eq_inf, Sb.tensor_eq_inf, inf_right_comm]
    exact congrArg (· ⊓ _) (inf_eq_right.mpr ((up (sq A) A).monotone hx))
  apply (map_inf (e.iso A.gen).sub _ _).symm.trans
  exact congrArg (e.iso A.gen).sub h


theorem extend_mid (x y z : A.Cut) :
    mid.extend A (x.tensor y) z = x.tensor (y.tensor z) :=
  Sb.assoc_push_tensor ..

theorem extend_last (x y z : A.Cut) :
    last.extend A (x.tensor y) z = x.tensor (z.tensor y) := by
  rw [extend, iso_last, Mor.seq_push, Sb.assoc_push_tensor,
    Sb.push_tensor, Mor.aid_push, Sb.braid_push_tensor]

theorem cyl_mid (x y : A.Cut) :
    mid.cyl A (x.tensor y) = x.tensor (up A A y) := by
  rw [← extend_top, extend_mid, up_apply]

theorem cyl_last (x y : A.Cut) :
    last.cyl A (x.tensor y) = x.tensor (back A A y) := by
  rw [← extend_top, extend_last, back_apply]

end Tip

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
