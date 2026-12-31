module

public import OAI.NumberTheory.Langlands.SatArrow
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Prod
import OAI.NumberTheory.Langlands.ShortExactA.Three

/-!
# The page category

Each page carries a wire type and an inscription (rational subbundle).
Morphisms carry a wire map, required to preserve the inscriptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

structure Quill (R : Arith) (C : Ac.{0}) [Tensor C] where
  F : TFun C R.C
  ink (X : C) : IsBundle (F X)

namespace Quill

attribute [instance] ink

variable {R : Arith} {C : Ac.{0}} [Tensor C] (q : Quill R C)

open bip

theorem satMono_map {X Y Z W : R.C} {f : Mor X Y} {g : Mor Z W}
    (hf : f.SatMono) (hg : g.SatMono) : (map f g).SatMono := by
  have := hf.bundle
  have := hg.bundle
  exact (ShortExactA.bip ⟨hf.monic, f.exact_range, f.range.proj_epic⟩
    ⟨hg.monic, g.exact_range, g.range.proj_epic⟩).satMono

structure Page where
  X : C
  Y : R.C
  i : Mor Y (q.F X)
  ok : i.SatMono

abbrev full (X : C) : q.Page :=
  ⟨X, q.F X, aid _, (IsoA.refl _).hom_isIso.satMono⟩

def plus (a b : q.Page) : q.Page :=
  ⟨bip a.X b.X, bip a.Y b.Y, map a.i b.i ≫ₐ (q.F.bipIso ..).inv,
    (satMono_map a.ok b.ok).seq (q.F.bipIso ..).inv_isIso.satMono⟩

def hom (a b : q.Page) : AddSubgroup (Mor a.X b.X × Mor a.Y b.Y) where
  carrier := {f | f.2 ≫ₐ b.i = a.i ≫ₐ q.F.map f.1}
  add_mem' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h h'
    simp only [Set.mem_ofPred_eq] at h h'
    simp [Mor.add_seq, Mor.seq_add, h, h']
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨_, _⟩ h
    simp only [Set.mem_ofPred_eq] at h
    simp [h]

theorem hom_nat {a b : q.Page} (f : q.hom a b) :
    f.val.2 ≫ₐ b.i = a.i ≫ₐ q.F.map f.val.1 := f.property

theorem hom_ext {a b : q.Page} {f g : q.hom a b} (h : f.val.1 = g.val.1) : f = g :=
  Subtype.ext (Prod.ext h (b.ok.monic.cancel.mp (by rw [q.hom_nat, q.hom_nat, h])))

def pair {a b : q.Page} (f : Mor a.X b.X) (g : Mor a.Y b.Y)
    (h : g ≫ₐ b.i = a.i ≫ₐ q.F.map f) : q.hom a b := ⟨(f, g), h⟩

/-- Book: category of pages. -/
def D : Ac where
  Carrier := q.Page
  Hom a b := q.hom a b
  id _ := q.pair (aid _) (aid _) (by simp)
  seq f g := q.pair (f.val.1 ≫ₐ g.val.1) (f.val.2 ≫ₐ g.val.2)
    (by rw [Mor.seq_assoc, q.hom_nat, ← Mor.seq_assoc, q.hom_nat, AF.map_seq, Mor.seq_assoc])
  id_seq f := q.hom_ext (Mor.aid_seq f.val.1)
  seq_id f := q.hom_ext (Mor.seq_aid f.val.1)
  seq_assoc f g h := q.hom_ext (Mor.seq_assoc f.val.1 g.val.1 h.val.1)
  add_seq f g h := q.hom_ext (Mor.add_seq f.val.1 g.val.1 h.val.1)
  seq_add f g h := q.hom_ext (Mor.seq_add f.val.1 g.val.1 h.val.1)
  zero := q.full 0
  id_zero := q.hom_ext (Mor.aid_zero C)
  plus := q.plus
  fst := q.pair fst fst (by simp [plus])
  snd := q.pair snd snd (by simp [plus])
  inl := q.pair inl inl (by simp [plus])
  inr := q.pair inr inr (by simp [plus])
  inl_fst a b := q.hom_ext (bip.inl_fst a.X b.X)
  inl_snd a b := q.hom_ext (bip.inl_snd a.X b.X)
  inr_fst a b := q.hom_ext (bip.inr_fst a.X b.X)
  inr_snd a b := q.hom_ext (bip.inr_snd a.X b.X)
  total a b := q.hom_ext (bip.total a.X b.X)

abbrev P : AF q.D C where
  obj a := Page.X a
  map f := (Subtype.val f).1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

abbrev U : AF q.D R.C where
  obj a := Page.Y a
  map f := (Subtype.val f).2
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {a b : q.D}

theorem ext {f g : Mor a b} (h : q.P.map f = q.P.map g) : f = g := q.hom_ext h

def i (a : q.D) : Mor (q.U a) (q.F (q.P a)) := Page.i a

theorem natural (f : Mor a b) :
    q.U.map f ≫ₐ q.i b = q.i a ≫ₐ q.F.map (q.P.map f) := q.hom_nat f

theorem ok (a : q.D) : (q.i a).SatMono := Page.ok a

instance (a : q.D) : IsBundle (q.U a) :=
  IsBundle.of_monic (q.ok a).monic

def arr (f : Mor (q.P a) (q.P b)) (g : Mor (q.U a) (q.U b))
    (h : g ≫ₐ q.i b = q.i a ≫ₐ q.F.map f) : Mor a b := q.pair f g h

abbrev spell (X) (Y) (i : Mor Y (q.F X)) (hi : i.SatMono) : q.D :=
  ⟨X, Y, i, hi⟩

def link (f : IsoA (q.P a) (q.P b)) (g : IsoA (q.U a) (q.U b))
    (h : g.hom ≫ₐ q.i b = q.i a ≫ₐ q.F.map f.hom) : IsoA a b where
  hom := q.arr f.hom g.hom h
  inv := q.arr f.inv g.inv (g.hom_isIso.cancel_left.mp (by
    rw [g.hom_inv_seq, ← Mor.seq_assoc, h, Mor.seq_assoc, ← AF.map_seq]; simp))
  hom_inv := q.ext f.hom_inv
  inv_hom := q.ext f.inv_hom

abbrev J : AF C q.D where
  obj X := q.full X
  map f := q.arr f (q.F.map f) (show q.F.map f ≫ₐ aid _ = aid _ ≫ₐ q.F.map f by simp)
  map_aid _ := q.ext rfl
  map_seq _ _ := q.ext rfl
  map_add _ _ := q.ext rfl

def inc (a : q.D) : Mor a (q.J (q.P a)) :=
  q.arr (aid _) (q.i a) (by rw [AF.map_aid]; rfl)

theorem nat (f : Mor a b) :
    f ≫ₐ q.inc b = q.inc a ≫ₐ q.J.map (q.P.map f) :=
  q.ext ((Mor.seq_aid _).trans (Mor.aid_seq _).symm)

end Quill
end OAI.NumberTheory.Langlands.FundamentalCurve
