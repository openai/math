module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chip

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


namespace Clasp
open Space Shape Topology

variable (c : Clasp S)

/-- Compatible everywhere, on a full inspector over a branch test. -/
structure Band {A : R.Alg} (i : Inspector S A) (z : c.Z A) : Prop where
  low : (S.forget le_top).app i.x = c.f.app z
  rel (P : Prism R.k) (φ : A ⟶ P.R) : c.rel P (i.map φ) (c.Z.map φ z)

/-- Detection coloring attached to a scan. -/
def Pigment {D : Setting R} {α : Type} (k : D.Stone → α)
    (p : Scan D (Reed.colors c.act α)) : Prop :=
  ∀ (P : Prism R.k) {i : Inspector S P.R} {z}, c.rel P i z →
    ∀ d h, (colors.read (p.pick i d)).color (𝟙 P.R) z h P.star = k d

structure Bow : Prop where
  branch : Branch c.f
  low {P : Prism R.k} {i : Inspector S P.R} {z} :
    c.rel P i z → (S.forget le_top).app i.x = c.f.app z
  map {P Q : Prism R.k} {i : Inspector S P.R} {z}
    (h : c.rel P i z) (φ : P.R ⟶ Q.R) : c.rel Q (i.map φ) (c.Z.map φ z)
  act {P : Prism R.k} {i : Inspector S P.R} {z}
    (h : c.rel P i z) {a : S.Actor ⊤ P.R} (ha : a.Fits 0)
    (v : (S.gd c.l).arr P.R) (hv : v.actor = Actor.lower le_top a) (e) :
    c.rel P (ha.actInspector i) (c.act.act v z e)
  ratio {P : Prism R.k} {i : Inspector S P.R} {z j} :
    c.rel P i z → c.rel P (j • i) z → j ∈ c.U
  cover {A : R.Alg} (x : S.atlas ⊤ A) (z : c.Z A)
    (e : (S.forget le_top).app x = c.f.app z) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      IsQuotientMap (primeMap φ) ∧ ∃ i : Inspector S B,
        i.x = (S.atlas ⊤).map φ x ∧ c.Band i (c.Z.map φ z)
  chip {D : Setting R} {α : Type} {k : D.Stone → α} :
    Coded c.U k → ∃ p, c.Pigment k p

namespace Bow
variable {c} (h : c.Bow)

include h in
lemma glimpse {P : Prism R.k} (x : S.atlas ⊤ P.R) (z : c.Z P.R)
    (e : (S.forget le_top).app x = c.f.app z) :
    ∃ (Q : Prism R.k) (φ : P.R ⟶ Q.R) (i : Inspector S Q.R),
      i.x = (S.atlas ⊤).map φ x ∧ c.rel Q i (c.Z.map φ z) := by
  obtain ⟨B,_,φ,w,i,hi,r⟩ := h.cover x z e
  obtain ⟨p,-⟩ := w.surjective P.star
  obtain ⟨Q,g,-⟩ := Prism.of_prime p
  exact ⟨Q,φ ≫ g,i.map g, by rw [Inspector.map_x, hi, Space.map_comp],
    by rw [Space.map_comp]; exact r.rel Q g⟩

end Bow
end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
