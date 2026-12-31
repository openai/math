module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectScale
public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder

/-!
# Sealed rectangles

Passive payload needed by Era buyer: output is image of a rectangular limit.
Functors below implement tensor stabilization by product spectators, then change
of coordinates and whiskering by monoidal functor multiplications.

Part of rectilinear KH activation: P4, line 395.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise

open scoped Ac
open Pair

section
variable {D : Ac} [Tensor D] [Abel D] [Measured D]
  {X Y X' Y' Z Z' : D}

def Sealed (m : Mor (X ⊗ₒ Y) Z) (p : Sb Z) : Prop :=
  ∃ x, RectApprox x 0 ∧ m.push x = p

namespace Sealed
variable {m : Mor (X ⊗ₒ Y) Z} {p : Sb Z}

theorem pull (s : Sealed m p) (h : m.Monic) :
    RectApprox (m.pull p) 0 := by
  obtain ⟨x,a,rfl⟩ := s
  rwa [h.pull_push]

variable [TensorMeasured D]

theorem push {n : Mor (X' ⊗ₒ Y') Z'} (s : Sealed m p)
    (a : Mor X X') (b : Mor Y Y') (c : Mor Z Z') (e : m ≫ₐ c = a ⊗ₐ b ≫ₐ n) :
    Sealed n (c.push p) := by
  obtain ⟨x,g,rfl⟩ := s
  refine ⟨_,g.push a b,?_⟩
  rw [← Mor.seq_push, ← e, Mor.seq_push]

/-- Product battery for padding before another slot-pair multiplication. -/
theorem pad (s : Sealed m p) (U V : D) :
    Sealed ((tInterchange X U Y V).hom ≫ₐ m ▷ₐ (U ⊗ₒ V))
      ((tRight (U ⊗ₒ V)).sub p) := by
  obtain ⟨x,g,rfl⟩ := s
  let z := padR V (padL U x)
  have r : RectApprox z 0 := by simpa using (g.left U).right V
  let i := (tBraid U X).hom
  refine ⟨_,r.push i (aid _),?_⟩
  rw [Mor.seq_push, right_push]
  congr 1
  have e :
      (tAssoc _ Y V).hom ≫ₐ i ▷ₐ (Y ⊗ₒ V) ≫ₐ (tInterchange X U Y V).hom =
      ((tAssoc U X Y).hom ≫ₐ (tBraid U _).hom) ▷ₐ V ≫ₐ (tAssoc _ U V).hom := by
    unfold i tInterchange
    strings
  unfold z
  rw [← Mor.seq_push, padR, ← Mor.seq_push, e]
  rw [Mor.seq_push, ← right_push, Mor.seq_push, padL, (tAssoc ..).hom_epic.push_pull,
    braid_left_sub, ← assoc_sub_l, (tAssoc ..).hom_epic.push_pull]

/-- Factored change of coordinates after padding. -/
theorem pad_push {U V W : D} {n : Mor (X' ⊗ₒ Y') Z'} (s : Sealed m p)
    (w : IsoA (U ⊗ₒ V) W)
    (a : Mor (X ⊗ₒ U) X') (b : Mor (Y ⊗ₒ V) Y') (c : Mor (Z ⊗ₒ W) Z')
    (e : (tInterchange ..).hom ≫ₐ m ⊗ₐ w.hom ≫ₐ c = a ⊗ₐ b ≫ₐ n) :
    Sealed n (c.push ((tRight W).sub p)) := by
  have epi : (Z ◁ₐ w.hom).Epic := ((tLeft Z).iso w).hom_epic
  rw [← epi.push_pull ((tRight W).sub p), iso_pull_spectator, ← Mor.seq_push]
  refine (s.pad U V).push a b _ ?_
  rw [← e]
  rw [Mor.seq_assoc, ← Mor.seq_assoc (_ ⊗ₐ _), wr_seq_wl]

end Sealed

variable {C : Ac} [Tensor C]

abbrev realize (F : TFun C D) {L R S : C} (m : Mor (L ⊗ₒ R) S) :
    Mor (F L ⊗ₒ F R) (F S) := (F.mul _ _).hom ≫ₐ F.map m

theorem Sealed.on_pad [TensorMeasured D] {F : TFun C D} {L R S U V W : C}
    {m : Mor (L ⊗ₒ R) S} {p : Sb (F S)}
    (s : Sealed (realize F m) p)
    {n : Mor (U ⊗ₒ V) W} (w : n.IsIso) :
    Sealed (realize F ((tInterchange ..).hom ≫ₐ m ⊗ₐ n))
      ((F.mul _ W).hom.push ((tRight (F W)).sub p)) := by
  let j : IsoA (F U ⊗ₒ F V) (F W) := (F.mul U V).trans (F.iso w.iso)
  refine s.pad_push j (F.mul ..).hom (F.mul ..).hom (F.mul ..).hom ?_
  have : j.hom = realize F n := rfl
  rw [this]
  unfold realize tInterchange
  strings [F]

end

section Faces
variable {C D : Ac} [Tensor C] [Tensor D]
variable {L R S L' R' S' U V W : C}

abbrev zip (m : Mor (L ⊗ₒ R) S) (n : Mor (U ⊗ₒ V) W) :
    Mor ((L ⊗ₒ U) ⊗ₒ R ⊗ₒ V) (S ⊗ₒ W) :=
  (tInterchange ..).hom ≫ₐ m ⊗ₐ n

/-- A commutative face in a bilinear diagram. -/
def Pane (m : Mor (L ⊗ₒ R) S) (m' : Mor (L' ⊗ₒ R') S')
    (a : Mor L L') (b : Mor R R') (c : Mor S S') : Prop :=
  m ≫ₐ c = a ⊗ₐ b ≫ₐ m'

namespace Pane
variable {m : Mor (L ⊗ₒ R) S} {m' : Mor (L' ⊗ₒ R') S'}
  {a : Mor L L'} {b : Mor R R'} {c : Mor S S'} (p : Pane m m' a b c)
include p

lemma seq {n : Mor (U ⊗ₒ V) W} {d : Mor L' U} {e : Mor R' V} {f : Mor S' W}
    (q : Pane m' n d e f) :
    Pane m n (a ≫ₐ d) (b ≫ₐ e) (c ≫ₐ f) := by
  unfold Pane at *
  rw [← Mor.seq_assoc, p, Mor.seq_assoc, q, ← Mor.seq_assoc, tMap_seq_tMap]

lemma spectator (n : Mor (U ⊗ₒ V) W) :
    Pane (zip m n) (zip m' n) (a ▷ₐ U) (b ▷ₐ V) (c ▷ₐ W) := by
  unfold Pane zip at *
  rw [Mor.seq_assoc, tMap_seq_tMap, p]
  unfold tInterchange
  strings

lemma map (F : TFun C D) :
    Pane (realize F m) (realize F m') (F.map a) (F.map b) (F.map c) := by
  unfold Pane at *
  unfold realize
  rw [Mor.seq_assoc, ← AF.map_seq, p, AF.map_seq, ← Mor.seq_assoc,
    ← F.mul_nat, Mor.seq_assoc]

omit p
variable (m) (n : Mor (U ⊗ₒ V) W)

lemma mul_inv (F : TFun C D) :
    Pane (realize F (zip m n)) (zip (realize F m) (realize F n))
      (F.mul ..).inv (F.mul ..).inv (F.mul ..).inv := by
  unfold Pane realize zip tInterchange
  strings [F]

lemma braid : Pane (zip m n) (zip n m)
    (tBraid ..).hom (tBraid ..).hom (tBraid ..).hom := by
  unfold Pane zip tInterchange
  strings

end Pane

lemma realize_seq {E : Ac} [Tensor E]
    (F : TFun C D) (G : TFun D E) (m : Mor (L ⊗ₒ R) S) :
    realize (F.seq G) m = realize G (realize F m) := by
  change ((G.mul ..).hom ≫ₐ G.map (F.mul ..).hom) ≫ₐ G.map (F.map m) = _
  rw [Mor.seq_assoc, ← AF.map_seq]

end Faces
end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
