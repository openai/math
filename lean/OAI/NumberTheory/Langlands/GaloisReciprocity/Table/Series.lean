module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Beam
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Pair

/-!
# Sequences of desks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections.Packet

variable {P Q : Palette}

/-- Unary beam from a palette embedding. -/
def pb (f : P.Emb Q) : Beam P.Single Q.Single where
  toBoundedLatticeHom := (f.hom Mat.one).toBoundedLatticeHom
  rank' := f.rk_app

@[simp] lemma pb_apply (f : P.Emb Q) (x) : pb f x = f x := rfl

/-- Sequence of desks with scaling regime. -/
structure Series (t : Terrain) where
  z : Zoom
  d : ℕ → Desk t

variable {t : Terrain}

namespace Series
variable (D : Series t)

abbrev F := D.z.View (fun i => (D.d i).F.Single)
abbrev S := D.z.View (fun i => (D.d i).S.Single)
abbrev H := D.z.View (fun i => (D.d i).H.Single)

abbrev wheel (p : ℕ → t.good) := D.z.View (fun i => ((D.d i).wheel (p i)).Single)

abbrev sf : BoundedLatticeHom D.S D.F := D.z.beam (fun i => pb (D.d i).sf)
abbrev hs : BoundedLatticeHom D.H D.S := D.z.beam (fun i => pb (D.d i).hs)
abbrev hf : BoundedLatticeHom D.H D.F := D.z.beam (fun i => pb (D.d i).hf)

abbrev read (p : ℕ → t.good) (j : ℤ) : BoundedLatticeHom D.S (D.wheel p) :=
  D.z.beam (fun i => pb ((D.d i).read (p i) j))

abbrev turn (p : ℕ → t.good) (j : ℤ) :=
  D.z.beam (fun i => pb ((D.d i).turn (p i) j))

@[simp] lemma sf_hs (x) : D.sf (D.hs x) = D.hf x := by
  obtain ⟨x,rfl⟩ := D.z.exists_rep x; rfl

lemma turn_read (p i j x) : D.turn p i (D.read p j x) = D.read p (i+j) x := by
  obtain ⟨x,rfl⟩ := D.z.exists_rep x
  exact D.z.agree (Filter.Eventually.of_forall fun k => (D.d k).turn_read ..)

lemma read_periodic (p j x) : D.read p (j+t.N) x = D.read p j x := by
  obtain ⟨x,rfl⟩ := D.z.exists_rep x
  exact D.z.agree (Filter.Eventually.of_forall fun k => (D.d k).periodic ..)

lemma read_hs (p j x) : D.read p j (D.hs x) = D.read p 0 (D.hs x) := by
  obtain ⟨x,rfl⟩ := D.z.exists_rep x
  exact D.z.agree (Filter.Eventually.of_forall fun k => (D.d k).horizontal ..)

def Horiz (x : D.F) : Prop := ∃ y, D.hf y = x

lemma horiz_iff (x : D.F) :
    D.Horiz x ↔ ∃ u, D.z.see u = x ∧ ∀ i, (D.d i).Horiz (u i) := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨v,rfl⟩ := D.z.exists_rep y
    exact ⟨fun i => (D.d i).hf (v i), rfl, fun i => ⟨_,rfl⟩⟩
  · rintro ⟨u,rfl,hu⟩
    choose v hv using hu
    exact ⟨D.z.see v, congrArg D.z.see (funext hv)⟩

lemma horiz_top : D.Horiz ⊤ := ⟨_,map_top _⟩
lemma horiz_bot : D.Horiz ⊥ := ⟨_,map_bot _⟩

variable {D}

lemma Horiz.sup {x y} (h : D.Horiz x) (k : D.Horiz y) : D.Horiz (x ⊔ y) := by
  rcases h with ⟨_,rfl⟩; rcases k with ⟨_,rfl⟩; exact ⟨_,map_sup _ ..⟩

lemma Horiz.inf {x y} (h : D.Horiz x) (k : D.Horiz y) : D.Horiz (x ⊓ y) := by
  rcases h with ⟨_,rfl⟩; rcases k with ⟨_,rfl⟩; exact ⟨_,map_inf _ ..⟩

variable (D)

/-- A sequence of averaged pairs. -/
structure Matches where
  q : ∀ i, (D.d i).Pair

namespace Matches
variable {D} (M : D.Matches)

abbrev ambient := D.z.View (fun i => (M.q i).ambient.Single)
abbrev low : BoundedLatticeHom D.F M.ambient := D.z.beam (fun i => pb (M.q i).low)
abbrev high : BoundedLatticeHom D.F M.ambient := D.z.beam (fun i => pb (M.q i).high)

lemma iso {x} (h : D.Horiz x) : M.low x = M.high x := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨x,rfl⟩ := D.z.exists_rep y
  exact D.z.agree (Filter.Eventually.of_forall fun i => (M.q i).horizontal ..)

end Matches
end Series

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
