module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Series
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair

/-!
# Finite horizontal inset of zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Zoom

variable {t : Terrain}

/-- A finite nonzero horizontal cut. -/
structure Apex (D : Series t) where
  mark : D.H
  modest : Modest mark
  ne : mark ≠ ⊥

namespace Apex
variable {D : Series t} (a : Apex D)

def full : D.F := D.hf a.mark
def strong : D.S := D.hs a.mark

lemma lift_strong : D.sf a.strong = a.full := D.sf_hs _

lemma horiz : D.Horiz a.full := ⟨_,rfl⟩

def active (p : ℕ → t.good) := D.read p 0 a.strong

def arena (M : D.Matches) := M.high a.full

lemma gear (p j) : D.read p j a.strong = a.active p := D.read_hs p j _

attribute [instance] Apex.modest

instance : Modest a.full := a.modest.beam _
instance : Modest a.strong := a.modest.beam _

instance modesta (p) : Modest (a.active p) := (a.modest.beam _).beam _
instance modestm (M) : Modest (a.arena M) := (a.modest.beam _).beam _

abbrev F := Set.Iic a.full
abbrev S := Set.Iic a.strong
abbrev wheel (p) := Set.Iic (a.active p)
abbrev room (M) := Set.Iic (a.arena M)

def lift : Beam a.S a.F := shine _ a.lift_strong
def read (p) (j : ℤ) : Beam a.S (a.wheel p) := shine _ (a.gear p j)

variable (M : D.Matches)

def low : Beam a.F (a.room M) := shine _ (M.iso a.horiz)
def high : Beam a.F (a.room M) := shine _ rfl

@[simp] lemma lift_val (x) : (a.lift x).val = D.sf x.val := rfl
@[simp] lemma read_val (p j x) : (a.read p j x).val = D.read p j x.val := rfl
@[simp] lemma low_val (x) : (a.low M x).val = M.low x.val := rfl
@[simp] lemma high_val (x) : (a.high M x).val = M.high x.val := rfl

lemma full_ne : a.full ≠ ⊥ :=
  fun h => a.ne (D.z.beam_inj _ (h.trans (map_bot D.hf).symm))

instance : Nontrivial a.F :=
  ⟨⊤,⊥,fun e => a.full_ne (congrArg Subtype.val e)⟩

instance : Nontrivial a.S :=
  ⟨⊤,⊥,fun e => top_ne_bot (α:=a.F) (by rw [← map_top a.lift,e,map_bot])⟩

def pair : Pair a.F (a.room M) where
  lo := (a.low M).toBoundedLatticeHom
  hi := (a.high M).toBoundedLatticeHom
  rank_lo := (a.low M).rank
  rank_hi := (a.high M).rank

@[simp] lemma lo_val (x) : ((a.pair M).lo x).val = M.low x.val := rfl
@[simp] lemma hi_val (x) : ((a.pair M).hi x).val = M.high x.val := rfl

lemma flat {x : a.F} (h : D.Horiz x.val) : (a.pair M).Flat x :=
  Subtype.ext (M.iso h)

lemma of_full {x} (h : D.Horiz x) (w : Modest x) (n : x ≠ ⊥) :
    ∃ b : Apex D, b.full = x := by
  obtain ⟨y,rfl⟩ := h
  have e : Weighs y _ := (weighs_beam _).mp w.mass
  exact ⟨⟨y,e.modest,fun hy => n (by rw [hy,map_bot])⟩,rfl⟩

lemma flatStrong {x : a.S} (h : D.Horiz (D.sf x.val)) :
    ∃ y, x.val = D.hs y := by
  obtain ⟨y,e⟩ := h
  exact ⟨y,D.z.beam_inj _ (e.symm.trans (D.sf_hs y).symm)⟩

lemma flat_read {x : a.S} (h : D.Horiz (D.sf x.val)) (p j) :
    a.read p j x = a.read p 0 x := by
  obtain ⟨y,e⟩ := a.flatStrong h
  apply Subtype.ext
  rw [read_val,read_val,e,D.read_hs]

lemma strong_lift {x : a.F} (h : ∃ y, D.sf y = x.val) : ∃ u, a.lift u = x := by
  obtain ⟨y,e⟩ := h
  refine ⟨⟨y,?_⟩,Subtype.ext e⟩
  apply (D.z.beam_le (fun i => pb (D.d i).sf)).mp
  change D.sf y ≤ D.sf a.strong
  rw [a.lift_strong,e]
  exact x.2

lemma horiz_strong {x : a.F} (h : D.Horiz x.val) : ∃ u, a.lift u = x := by
  obtain ⟨y,e⟩ := h
  exact a.strong_lift ⟨_,(D.sf_hs y).trans e⟩

end Apex

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
