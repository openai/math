module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsString
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Fin.Basic

/-!
# Native boxes

Paper 4 (tag:native). Prescribe depths at all vertices and auxiliary
panels. The depth at vertex 0 is redundant for nonempty words in the native
case (given the action of Frobenius on depths). We allow any value there
between the second depth and `p` times the last depth.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

namespace Profile

variable (P) in
abbrev BoxIdx := P.Vertex ⊕ P.Aux

variable (P) in
def outIdx : P.Panel → P.BoxIdx
  | .inl i => .inl i.succ
  | .inr i => .inr i

/-- Depths for native boxes. -/
structure Native (p : ℝ) (d : P.BoxIdx → ℝ) : Prop where
  pos (i) : 0 < d i
  leg (i : P.Leg) : d (.inl i.succ) ≤ d (.inl i.castSucc)
  cut : d (.inl 0) ≤ p * d (.inl (Fin.last _))

namespace Native

variable {p : ℝ} {d : P.BoxIdx → ℝ}

lemma antitone (h : Native p d) : Antitone (d ∘ Sum.inl) := by
  exact Fin.antitone_iff_succ_le.mpr h.leg

lemma last_le (h : Native p d) (j : P.Vertex) :
    d (.inl (Fin.last _)) ≤ d (.inl j) :=
  h.antitone (Fin.le_last j)

lemma le_zero (h : Native p d) (j : P.Vertex) :
    d (.inl j) ≤ d (.inl 0) :=
  h.antitone (Fin.zero_le _)

lemma const {s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) :
    Native p (fun _ : P.BoxIdx => s) :=
  ⟨fun _ => hs, fun _ => le_rfl, le_mul_of_one_le_left hs.le hp⟩

end Native
end Profile

namespace Tags.String

variable {D : Tags P A R}

/-- Same box through the given depths. -/
structure Box (I : ℝ → Ideal R) (d : P.BoxIdx → ℝ) (x y : D.String) : Prop where
  lat (j : P.Vertex) : Coset.Close (I (d (.inl j))) (x.lat j) (y.lat j)
  aux (i : P.Aux) : Coset.Close (I (d (.inr i))) (x.aux i) (y.aux i)

namespace Box

variable {I : ℝ → Ideal R} {d d' : P.BoxIdx → ℝ} {x y z : D.String}

lemma post (h : Box I d x y) (i : P.Panel) :
    Coset.Close (I (d (P.outIdx i))) (x.post i) (y.post i) := by
  cases i
  · exact h.lat _
  · exact h.aux _

@[refl, simp] lemma refl (I : ℝ → Ideal R) (d : P.BoxIdx → ℝ) (x : D.String) :
    Box I d x x :=
  ⟨fun _ => .refl .., fun _ => .refl ..⟩

@[symm] lemma symm (h : Box I d x y) : Box I d y x :=
  ⟨fun j => (h.lat j).symm, fun i => (h.aux i).symm⟩

@[trans] lemma trans (h : Box I d x y) (h' : Box I d y z) : Box I d x z :=
  ⟨fun j => (h.lat j).trans (h'.lat j), fun i => (h.aux i).trans (h'.aux i)⟩

lemma mono (h : Box I d x y) (anti : Antitone I) (le : d' ≤ d) : Box I d' x y :=
  ⟨fun j => (h.lat j).mono (anti (le _)), fun i => (h.aux i).mono (anti (le _))⟩

end Box
end Tags.String
end OAI.NumberTheory.Langlands.LatticeModifications
