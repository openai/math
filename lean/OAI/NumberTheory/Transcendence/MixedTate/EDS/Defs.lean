module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Shuffle
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs

/-!
# The numerical EDS completeness statement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

/-! ## The generators -/

/-- Inner recursion for `stuffle`. -/
def stuffStep (i : ℕ) (u : List ℕ) (tail : List ℕ → List (List ℕ)) :
    List ℕ → List (List ℕ)
  | [] => [i::u]
  | j::v =>
    (tail (j::v)).map (i :: ·) ++
    (stuffStep i u tail v).map (j :: ·) ++
    (tail v).map ((i+j+1) :: ·)

/-- Stuffle product of words, as a list of words to be added.
Our indices start at 0, so the merge of `i` and `j` is `i+j+1`. -/
def stuffle : List ℕ → List ℕ → List (List ℕ)
  | [] => fun v => [v]
  | i::u => stuffStep i u (stuffle u)

@[simp] lemma stuffle_nil_left (v) : stuffle [] v = [v] := rfl
@[simp] lemma stuffle_nil_right (u) : stuffle u [] = [u] := by cases u <;> rfl
lemma stuffle_cons_cons (i j u v) :
    stuffle (i::u) (j::v) =
      (stuffle u (j::v)).map (i :: ·) ++
      (stuffle (i::u) v).map (j :: ·) ++
      (stuffle u v).map ((i+j+1) :: ·) := rfl


variable {K : Type*} [Field K]

def IsReg (reg : H1 K →ₐ[K] H0 K) : Prop :=
  reg (y K) = 0 ∧ ∀ v, reg (forget K v) = v

/-- Generator for `u` arbitrary, `v` admissible. -/
def rel (reg : H1 K →ₐ[K] H0 K) (u : List ℕ) (v : Index) : H0 K :=
  reg (Y K u * Y K v.val - ((stuffle u v.val).map (Y K)).sum)

/-- EDS generators, with an optional value for the word `xy`. -/
def rels (reg : H1 K →ₐ[K] H0 K) (special : Option K) : Set (H0 K) :=
  {a | ∃ u v, a = rel reg u v} ∪
    {a | ∃ c, special = some c ∧ a = Z K twoIndex - c • 1}

open MvPolynomial

/-- Relations in the polynomial presentation. -/
def polyRels (S : Set (H0 K)) : Set (MvPolynomial Index K) :=
  {X unitIndex - 1} ∪
  {a | ∃ u v, a = X u * X v - extend X (Z K u * Z K v)} ∪
  extend X '' S

def value (i : Index) : ℂ :=
  Hoffman.mzv (index i.val)

variable [Algebra K ℂ]

def Evaluates (z : H0 K →ₐ[K] ℂ) : Prop :=
  ∀ i, z (Z K i) = value i

/-- Numerical EDS completeness over `K`.
Includes the setup (polynomiality, regularization and evaluation),
both kernel descriptions (on the shuffle algebra and in variables).
The argument controls whether we add a specialization relation. -/
structure Complete (special : Option K) : Prop where
  polynomiality : ∃ e : Polynomial (H0 K) ≃ₐ[K] H1 K, e Polynomial.X = y K ∧
      ∀ v, e (Polynomial.C v) = forget K v
  regularization : ∃! reg : H1 K →ₐ[K] H0 K, IsReg reg
  evaluation : ∃! z : H0 K →ₐ[K] ℂ, Evaluates z
  kernel : ∀ reg : H1 K →ₐ[K] H0 K, IsReg reg →
      ∀ z : H0 K →ₐ[K] ℂ, Evaluates z →
        RingHom.ker z = Ideal.span (rels reg special)
  presentation : ∀ reg : H1 K →ₐ[K] H0 K, IsReg reg →
      RingHom.ker (aeval (R := K) value) = Ideal.span (polyRels (rels reg special))

variable (K)

def Ordinary : Prop := Complete (none : Option K)

def Specialized : Prop :=
  ∃ c : K, algebraMap K ℂ c = (Real.pi : ℂ)^2 / 6 ∧ Complete (some c)

/-- Cases of `cor:mzv-shuffle` without specifying a value of `xy`. -/
def OverNumbers : Prop := Ordinary ℚ ∧ Ordinary qbar

/-! Compatibility with the positive-entry convention. -/

@[simp] lemma index_nil : index [] = [] := rfl
@[simp] lemma index_cons (i : ℕ) (u) : index (i::u) = index u ++ [i+1] := by simp [index]

lemma index_pos (u : List ℕ) : ∀ k ∈ index u, 0 < k := by simp [index]

lemma admissible_index (u : List ℕ) : Hoffman.Admissible (index u) ↔ Conv u := by
  rw [Hoffman.Admissible, and_iff_right (index_pos u)]
  rcases u with _ | ⟨(_|i),u⟩ <;> simp

lemma index_injective : Function.Injective index := by
  refine Function.LeftInverse.injective (g := fun w => w.reverse.map Nat.pred) ?_
  intro u
  simp [index, Function.comp_def]

lemma exists_index {w} (h : ∀ k ∈ w, 0 < k) : ∃ u, index u = w := by
  refine ⟨w.reverse.map Nat.pred, ?_⟩
  suffices w.map (Nat.succ ∘ Nat.pred) = w by simpa [index] using this
  exact (List.map_congr_left (g := id) fun k hk => Nat.succ_pred_eq_of_pos (h k hk)).trans
    (List.map_id w)

lemma exists_Index {w} (h : Hoffman.Admissible w) : ∃ i : Index, index i.val = w := by
  obtain ⟨u, rfl⟩ := exists_index h.1
  exact ⟨⟨u, (admissible_index _).1 h⟩, rfl⟩

lemma sum_index (u : List ℕ) : (index u).sum = (spell u).length := by
  induction u with
  | nil => simp
  | cons i u ih => simp [ih]; omega

end OAI.NumberTheory.Transcendence.MixedTate.EDS
