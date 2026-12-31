module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Stave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Chorus
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Cast

/-!
# Reading flags by matrix ranges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {z : A} {y : B} {x : P.VertexData A}

structure Decode (s : Stave P a A) (u : P.Cast a A) : Prop where
  leaf (b : a.Block) (v) : (u.1 b).F v = chorus (s.leaf b v)
  tail (i : P.Aux) : (u.2 i).kernel = chorus (s.tail i)

namespace Decode

variable {s s' : Stave P a A} {u u' : P.Cast a A} (h : Decode s u)
include h

lemma unique (h' : Decode s u') : u = u' :=
  Cast.ext (fun b v => (h.leaf b v).trans (h'.leaf b v).symm)
    (fun i => (h.tail i).trans (h'.tail i).symm)

lemma encore (hs : s.Encore s') : Decode s' u where
  leaf b v := by obtain ⟨g,r⟩ := hs.leaf b v; rw [h.leaf, ←r, chorus_mul_unit]
  tail i := by obtain ⟨g,r⟩ := hs.tail i; rw [h.tail, ←r, chorus_mul_unit]

lemma map (f : A →+* B) : Decode (s.map f) (Cast.map f u) where
  leaf b v := by
    change spanMap (broadcast f) ((u.1 b).F v) = _
    rw [h.leaf, chorus_map, s.map_leaf]
  tail i := by
    change spanMap (broadcast f) (u.2 i).kernel = _
    rw [h.tail, chorus_map, s.map_tail]

lemma slide (p : P.Pose a A)
    (hl : ∀ b v, s'.leaf b v = (p.1 b).val * s.leaf b v)
    (ht : ∀ i, s'.tail i = (p.2 i).val * s.tail i) :
    Decode s' (Cast.slide p u) where
  leaf b v := by rw [hl, ←chorus_mul, ←h.leaf]; rfl
  tail i := by rw [ht, ←chorus_mul, ←h.tail]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Decode
