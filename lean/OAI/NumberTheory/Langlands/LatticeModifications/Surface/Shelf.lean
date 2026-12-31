module

public import OAI.NumberTheory.Langlands.LatticeModifications.Surface

/-! # Constant-height saturation of a surface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Surface

variable {X : Type*} [TopologicalSpace X] {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  (P : Surface X A) (D : Set X) (w : ℝ)

/-- A rich surface whose constant ceilings have linear pressure at rate `w`. -/
structure Shelf : Prop where
  rich : P.Rich D
  isOpen : IsOpen D
  height {c : ℝ} : 0 ≤ c → rk (P.env D fun _ => c) = c * w

namespace Shelf
variable {P D w}

lemma forms (h : P.Shelf D w) (c : ℝ) : P.Forms (P.env D fun _ => c) D (fun _ => c) :=
  h.rich.forms (Soft.const h.isOpen _)

lemma wider {E : Set X} (h : P.Shelf D w) (k : P.Shelf E w) (s : D ⊆ E)
    {c : ℝ} (hc : 0 ≤ c) :
    (P.env D fun _ => c) = P.env E fun _ => c :=
  eq_of_le_of_rk_ge ((h.forms _).extend (k.forms _) s) ((k.height hc).trans (h.height hc).symm).le

lemma extend_const {E : Set X} (h : P.Shelf D w) (k : P.Shelf E w) (s : D ⊆ E)
    {c : ℝ} {a : A} (ha : P.Covers a D fun _ => c) :
    P.Covers a E fun _ => c := by
  rcases le_total 0 c with hc|hc
  · rwa [← (k.forms _).le_iff, ← h.wider k s hc, (h.forms _).le_iff]
  · exact P.covers_free fun _ _ => hc

end Shelf
end OAI.NumberTheory.Langlands.LatticeModifications.Surface
