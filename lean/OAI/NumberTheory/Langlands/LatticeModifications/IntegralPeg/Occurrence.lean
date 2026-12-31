module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Spots
public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Factor

/-!
More detail on sheets of a point marking: finiteness, cosets and orientations.
-/

@[expose] public section
open CategoryTheory Filter
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]

abbrev Full (σ : Equiv.Perm E) (w : List (Step n E)) :=
  uBranch p k σ w ⊤ ⊤ (baseAlg k)

variable {p k n E} {σ : Equiv.Perm E} {w : List (Step n E)}

def names (d : Full p k n E σ w) (x : pt k ⟶ marked p k σ w) :=
  (result ..).app d = x.app default

def carriers (x y : pt k ⟶ marked p k σ w) : Set (J p k n σ) :=
  {j | x ≫ marked.translate j w = y}

def circle (t : ℕ) (i : J p k n σ) : Set (J p k n σ) :=
  {j | i⁻¹ * j ∈ J.congruence p k n σ t}

def sheetsAt (x : pt k ⟶ marked p k σ w) (t l : ℕ) (d : Full p k n E σ w) :
    Set (uBranch p k σ w t l (baseAlg k)) :=
  {z | (result ..).app z = x.app default ∧
       (atlas ..).app z = (atlas ..).app (shed t l d)}

variable [ChowBM k] [Biv (Space k)] [Orientation k] [MarkerOrientation p k n E]

structure Illuminated (x y : pt k ⟶ marked p k σ w) (t l : ℕ) : Prop where
  co : IsCompact (carriers x y) ∧ IsOpen (carriers x y)
  spot (d : Full p k n E σ w) (h : names d y) :
    (sheetsAt x t l d).Finite ∧
    (shed t l ∘ reel d) ⁻¹' (sheetsAt x t l d) = carriers x y ∧
    ∀ z ∈ sheetsAt x t l d, ∃ i, {j | shed t l (reel d j) = z} = circle t i
  light {b : ℕ} (hy : marked.MapsBounded y b) :
    ∀ᶠ (s : ℕ) in atTop, ∀ᶠ (m : ℕ) in atTop,
      MarkRange w b s m ∧ l ≤ m ∧
      ∀ i, x ≫ marked.translate i w = y →
        ∃ f : over s m y ⟶ over t m x,
          Polish f ∧ BFlat f 0 ∧
          ∀ d : Full p k n E σ w, ∀ h : names d y,
            (f.app ⟨(shed s m d,default),h⟩).val.1 = shed t m (reel d i)

variable (p k n E σ w)

structure Occurrence : Prop where
  realizes (y : pt k ⟶ marked p k σ w) :
    (∃ b, marked.MapsBounded y b) ∧ (∃ d, names d y)
  named (d : Full p k n E σ w) : ∃ y, names d y
  lift {x : pt k ⟶ marked p k σ w} {a t l : ℕ}
    (r : MarkRange w a t l) (hx : marked.MapsBounded x a)
    (z : over t l x (baseAlg k)) :
    ∃ d, shed t l d = z.val.1
  illuminates {x y : pt k ⟶ marked p k σ w} {a t l : ℕ}
    (r : MarkRange w a t l) (hx : marked.MapsBounded x a) :
    Illuminated x y t l

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
