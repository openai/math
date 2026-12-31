module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalPositive
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.CategoryTheory.Langlands.Contra.ContraTransport
import OAI.NumberTheory.Langlands.OC.TwistLaw.TwistInf
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.OC.BudgetBasic
import OAI.NumberTheory.Langlands.ReversalNeutral

/-!
# Ordinary coordinates on the dual arithmetic

Reverse bundles and transpose matrices; negate twists only after
reversal so budgets are preserved.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

open Arith

variable {s : Scale} {R S : Arith} {F : LField} (r : Reversal R S)

theorem TwistLaw.reverse {t : Divisor s F → R.Twist} (k : TwistLaw t) :
    TwistLaw (fun m => r.positive (t m)) where
  add m n := (congrArg r.positive (k.add m n)).trans (r.positive_add ..)
  mono := r.positive_mono.comp k.mono
  deg m := (r.positive_deg _).trans (k.deg m)
  sup m n := r.scalar_glb (by
    rw [← k.neg, ← k.neg, ← k.neg, neg_sup]
    exact k.inf _ _)

namespace Data

open CategoryTheory.Langlands

/-- Fitting comparison with a reversed bundle. -/
structure Mirror (A : R.Bundle) (B : S.Bundle) where
  iso : IsoA B.gen (r.g A.gen)
  fits : B.Fits (r.bundle A) iso

def Mirror.pair {r : Reversal R S} {A C B D}
    (x : Mirror r A B) (y : Mirror r C D) :
    Mirror r (A.tensor C) (B.tensor D) :=
  ⟨r.mon.pair x.iso y.iso, (x.fits.tensor y.fits).trans (r.fits_mul _ _)⟩

lemma Mirror.budget {r : Reversal R S} {A C B D}
    (x : Mirror r A B) (y : Mirror r C D)
    {f m} (h : C.Budget A f m) :
    B.Budget D (r.g.send x.iso y.iso f) (r.positive m) := by
  have k := x.fits.hom.budget.seq ((r.budget_positive h).seq y.fits.inv.budget)
  rwa [zero_add, add_zero] at k

variable (d : Data s R)

abbrev revAtom (X : Space s) := r.bundle (d.atom X)

/-- Wire packing along the reversal. -/
def mirror (A : Wire s) : Mirror r (d.obj A) (A.bundle (d.revAtom r)) :=
  Shape.rec
    (motive := fun t => ∀ lab : t.pos → Space s,
      Mirror r (d.obj ⟨t,lab⟩) (Wire.bundle ⟨t,lab⟩ (d.revAtom r)))
    (fun _ => ⟨r.unit, r.fits_unit⟩)
    (fun _ => ⟨.refl _, .refl _⟩)
    (fun _ _ l q lab =>
      (l fun j => lab (.inl j)).pair (q fun j => lab (.inr j)))
    A.shape A.lab

/-- Reversed data. -/
def reverse : Data s S where
  atom := d.revAtom r
  map A B M := r.g.send (d.mirror r A).iso (d.mirror r B).iso (d.map B A M.transpose)
  twist m := r.positive (d.twist m)

theorem reverse_map (A B : Wire s) (M : Mat A.space B.space F) :
    (d.reverse r).map A B M =
      r.g.send (d.mirror r A).iso (d.mirror r B).iso (d.map B A M.transpose) := rfl

variable {d}

private theorem map_inv (h : d.Good F) {A B : Wire s}
    {e : IsoA (d.obj A).gen (d.obj B).gen}
    {M : Mat A.space B.space F}
    (he : d.map A B M = e.hom)
    (orth : M.Orthogonal)
    (bud : M.Budget 0) :
    d.map B A M.transpose = e.inv := by
  apply e.hom_isIso.cancel_left.mp
  rw [e.hom_inv, ← he, ← h.seq (B := B) ⟨_,bud⟩ ⟨_,bud.transpose⟩, orth.seq_transpose, h.id]

theorem Good.reverse (h : d.Good F) : (d.reverse r).Good F where
  neutral X := r.neutral_bundle.mpr (h.neutral X)
  rank_reg := (r.rank_bundle _).trans h.rank_reg
  twistLaw := h.twistLaw.reverse r
  budget {A B _ _} bud :=
    (d.mirror r A).budget (d.mirror r B) (h.budget bud.transpose)
  congr {A B M N} hm eq := by
    rw [reverse_map, reverse_map, h.congr hm.transpose
      (show ∀ᶠ i in s.U, M.transpose i = N.transpose i from
        eq.mono fun i e => congrArg Matrix.transpose e)]
  id A := by rw [reverse_map, Mat.transpose_id, h.id, Contra.send_aid]; rfl
  add {A B M N} hm hn := by
    rw [reverse_map, reverse_map, reverse_map,
      show (M + N).transpose = M.transpose + N.transpose from rfl,
      h.add hm.transpose hn.transpose, Contra.send_add]
    rfl
  seq {A B C M N} hm hn := by
    rw [reverse_map, reverse_map, reverse_map, Mat.transpose_seq,
      h.seq (B := B) hn.transpose hm.transpose]
    exact r.g.send_seq ..
  tensor {A B X Y M N} hm hn := by
    rw [reverse_map, reverse_map, reverse_map, Mat.transpose_tensor,
      h.tensor hm.transpose hn.transpose]
    exact r.mon.send_tensor
      (d.mirror r A).iso (d.mirror r B).iso (d.mirror r X).iso (d.mirror r Y).iso _ _
  assoc A B C := by
    rw [reverse_map, map_inv h (h.assoc A B C) (Mat.assoc_orthogonal ..) (Mat.budget_assoc ..)]
    exact r.mon.send_assoc (d.mirror r A).iso (d.mirror r B).iso (d.mirror r C).iso
  braid A B := by
    rw [reverse_map, map_inv h (h.braid A B) (Mat.braid_orthogonal ..) (Mat.budget_braid ..)]
    exact r.mon.send_braid (d.mirror r A).iso (d.mirror r B).iso
  lUnit A := by
    rw [reverse_map, map_inv h (h.lUnit A) (Mat.lUnit_orthogonal ..) (Mat.budget_lUnit ..)]
    exact r.mon.send_lunit (d.mirror r A).iso
  rUnit A := by
    rw [reverse_map, map_inv h (h.rUnit A) (Mat.rUnit_orthogonal ..) (Mat.budget_rUnit ..)]
    exact r.mon.send_runit (d.mirror r A).iso

theorem Full.reverse (h : d.Full) : (d.reverse r).Full where
  good F := (h.good F).reverse r
  incl {F E} le {A B M} hm := by
    rw [reverse_map, reverse_map,
      show (M.map (LField.incl le)).transpose = M.transpose.map (LField.incl le) from rfl,
      h.incl le hm.transpose]
  pull le m := congrArg r.positive (h.pull le m)

end Data

/-- Reversal through duality of bases. -/
def Realization.dual {B E : Base} {r : Reversal B.R E.R}
    (d : Realization s B) (h : B.Dual E r) : Realization s E where
  toData := d.toData.reverse r
  full := d.full.reverse r
  path v t :=
    (congrArg r.positive (d.path v t)).trans ((h.place _ v).positive_twist t)
  scalar {F} x := by
    have e : (Mat.scalar (s := s) fun _ => x).transpose = Mat.scalar fun _ => x := by
      apply Mat.ext
      rintro i ⟨⟩ ⟨⟩
      rfl
    rw [Data.reverse_map, e, d.scalar]
    exact h.scalar _

end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.Base

/-- Ordinary coordinates survive duality. -/
theorem Dual.ordinary {B E : Base} {r} (h : B.Dual E r) (o : B.Ordinary) : E.Ordinary := by
  obtain ⟨s, ⟨d⟩⟩ := o
  exact ⟨s, ⟨d.dual h⟩⟩

end OAI.NumberTheory.Langlands.Base
