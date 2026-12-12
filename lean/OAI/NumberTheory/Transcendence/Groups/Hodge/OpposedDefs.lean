module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Opposition of filtrations; Deligne subspaces

The linear definition underlying mixed Hodge structures. Three filtrations are opposed
if on each weight grading `n`, and for `p+q=n+1`, the images of `F^p` and `G^q` are
complementary. In `IsOpposed` this is written without taking quotients. We include
finiteness and monotonicity of the filtrations in the predicate.

`delignePiece` defines the canonical (asymmetric) Deligne splitting by the usual formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `W` (increasing), `F` and `G` (decreasing): three opposed filtrations. Includes the
condition that all three are finite (reach zero and the full space). -/
structure IsOpposed (W F G : ℤ → Submodule ℂ V) : Prop where
  monoW : Monotone W
  antiF : Antitone F
  antiG : Antitone G
  botW : ∃ n, W n = ⊥
  topW : ∃ n, W n = ⊤
  botF : ∃ p, F p = ⊥
  topF : ∃ p, F p = ⊤
  botG : ∃ q, G q = ⊥
  topG : ∃ q, G q = ⊤
  disjoint (n p q : ℤ) : p + q = n + 1 →
    (W (n-1) ⊔ (W n ⊓ F p)) ⊓ (W (n-1) ⊔ (W n ⊓ G q)) ≤ W (n-1)
  spanning (n p q : ℤ) : p + q = n + 1 →
    W n ≤ W (n-1) ⊔ (W n ⊓ F p) ⊔ (W n ⊓ G q)

variable (W F G : ℤ → Submodule ℂ V)

/-- Auxiliary sum in Deligne's formula. In weight ≤`n` this will complement `F^p`. -/
def deligneTail (W G : ℤ → Submodule ℂ V) (n p : ℤ) : Submodule ℂ V :=
  ⨆ j ≤ n, W j ⊓ G (j - p + 1)

/-- Deligne bigrading, defined even before checking opposition.
At `(p,q)` with `n=p+q`, intersect `W_n ∩ F^p` with
`(W_n ∩ G^q) + ∑_{j≤n} (W_j ∩ G^{j-p+1})`. -/
def delignePiece (i : ℤ × ℤ) : Submodule ℂ V :=
  let n := i.1 + i.2
  (W n ⊓ F i.1) ⊓ ((W n ⊓ G i.2) ⊔ deligneTail W G n i.1)

/-- Deligne splitting by Hodge index alone. -/
def deligneColumn (p : ℤ) : Submodule ℂ V :=
  ⨆ q : ℤ, delignePiece W F G (p,q)

lemma delignePiece_le_W (i : ℤ × ℤ) :
    delignePiece W F G i ≤ W (i.1 + i.2) :=
  le_trans inf_le_left inf_le_left

lemma delignePiece_le_F (i : ℤ × ℤ) :
    delignePiece W F G i ≤ F i.1 :=
  le_trans inf_le_left inf_le_right

lemma deligneColumn_le_F (p : ℤ) :
    deligneColumn W F G p ≤ F p :=
  iSup_le fun q => delignePiece_le_F W F G (p,q)

variable {W F G}

/-- Interchange the decreasing filtrations. -/
lemma IsOpposed.swap (h : IsOpposed W F G) : IsOpposed W G F where
  monoW := h.monoW
  antiF := h.antiG
  antiG := h.antiF
  botW := h.botW
  topW := h.topW
  botF := h.botG
  topF := h.topG
  botG := h.botF
  topG := h.topF
  disjoint n p q hpq := by
    rw [inf_comm]
    exact h.disjoint _ _ _ ((add_comm q p).trans hpq)
  spanning n p q hpq := by
    rw [sup_right_comm]
    exact h.spanning _ _ _ ((add_comm q p).trans hpq)

variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']
variable {W' F' G' : ℤ → Submodule ℂ V'}
variable {σ : ℂ →+* ℂ} [RingHomSurjective σ]
variable (f : V →ₛₗ[σ] V')

lemma map_deligneTail_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hG : ∀ q, (G q).map f ≤ G' q) (n p : ℤ) :
    (deligneTail W G n p).map f ≤ deligneTail W' G' n p := by
  simp only [deligneTail, Submodule.map_iSup]
  exact iSup₂_mono fun _ _ =>
    (Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _))

/-- Deligne's formula respects (semi)linear maps of triple-filtered spaces. -/
lemma map_delignePiece_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (i : ℤ × ℤ) :
    (delignePiece W F G i).map f ≤ delignePiece W' F' G' i := by
  simp only [delignePiece]
  refine (Submodule.map_inf_le f).trans (inf_le_inf
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hF _))) ?_)
  rw [Submodule.map_sup]
  exact sup_le_sup
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _)))
    (map_deligneTail_le f hW hG _ _)

lemma map_deligneColumn_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (p : ℤ) :
    (deligneColumn W F G p).map f ≤ deligneColumn W' F' G' p := by
  simp only [deligneColumn, Submodule.map_iSup]
  exact iSup_mono fun _ => map_delignePiece_le f hW hF hG _

end OAI.NumberTheory.Transcendence.Groups
