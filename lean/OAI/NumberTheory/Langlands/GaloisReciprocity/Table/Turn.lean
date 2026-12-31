module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Rank-preserving lattice automorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

structure Turn (L : Type) [Lattice L] [Ranked L] extends iso : L ≃o L where
  rank' (x : L) : rk (toFun x) = rk x

namespace Turn

variable {L : Type} [Lattice L] [Ranked L]

instance : EquivLike (Turn L) L L where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' := by
    rintro ⟨e,_⟩ ⟨f,_⟩ h -
    cases DFunLike.coe_injective (show ⇑e = ⇑f from h)
    rfl

instance : OrderIsoClass (Turn L) L L where
  map_le_map_iff e := e.map_rel_iff'

variable (e f : Turn L)

@[simp] lemma rank (x) : rk (e x) = rk x := e.rank' x

@[simp] lemma iso_apply (x) : e.iso x = e x := rfl

lemma monotone : Monotone e := OrderHomClass.monotone e

@[simp] lemma gap_eq (x y) : gap (e x) (e y) = gap x y := by simp [gap, ← map_inf]
@[simp] lemma rdist_eq (x y) : rdist (e x) (e y) = rdist x y := by simp [rdist]

@[simp] lemma dist_eq [MetricSpace L] [RankMetric L] (x y) :
    dist (e x) (e y) = dist x y := by simp [dist_eq_rdist]

protected def id : Turn L where
  iso := .refl _
  rank' _ := rfl

def trans : Turn L where
  iso := e.iso.trans f.iso
  rank' x := (f.rank (e x)).trans (e.rank x)

def symm : Turn L where
  iso := e.iso.symm
  rank' x := (e.rank _).symm.trans (congrArg rk (e.right_inv x))

@[simp] lemma id_apply (x : L) : Turn.id x = x := rfl

@[simp] lemma trans_apply (x) : e.trans f x = f (e x) := rfl

@[simp] lemma symm_apply (x) : e.symm (e x) = x := e.left_inv x
@[simp] lemma apply_symm (x) : e (e.symm x) = x := e.right_inv x


lemma le_symm {x y} : x ≤ e.symm y ↔ e x ≤ y := OrderIso.le_symm_apply e.iso

end Turn

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
