module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Isolation

/-!
# Clear dials and isolated changes

Dials are tuples of clear ages in a box. A swap with scalar ages at an
isolated coordinate lives on that coordinate's age grid. When the
scalar values simultaneously depend on a single variable, the same
works after mapping that variable to isolated ages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections MeasureTheory
open scoped Classical

variable {ι : Type} {R : Arith} [R.Coherent]

/-- Scalar dial. -/
def still {L : Type*} [CompleteLattice L] (a : ι → ℝ) (i : ι) : Score L :=
  .constant (a i)

structure Dial (Y : R.Bundle) (c : ι → ℝ) (A : ι → Score Y.Cut) : Prop where
  clear (i) : Y.ClearRay (A i)
  range (i) : (A i).InRange 0 (c i)

variable {Y : R.Bundle} {c a : ι → ℝ} {A B : ι → Score Y.Cut}

lemma Dial.upper (h : Dial Y c A) (i) : A i ≤ .constant (c i) := (h.range i).2

lemma monotone_still {L : Type*} [CompleteLattice L] :
    Monotone (still (L := L) (ι := ι)) := by
  intro a b h i t
  simp only [still, Score.ge_constant]
  by_cases ht : t ≤ a i
  · simp [ht,ht.trans (h i)]
  · simp [ht]

lemma dial_still (h : Y.Neutral) (ha : a ∈ Set.Icc 0 c) :
    Dial Y c (still a) where
  clear _ := h.clearRay_const _
  range i := ⟨monotone_still ha.1 i, monotone_still ha.2 i⟩

lemma Dial.swap (h : Dial Y c A) (k : Dial Y c B) (s : Finset ι) :
    Dial Y c (swapIn A B s) where
  clear := swapIn_pred s h.clear k.clear
  range := swapIn_pred (P := fun i z => Score.InRange z 0 (c i)) s h.range k.range

lemma Dial.sup (h : Dial Y c A) (k : Dial Y c B) (hy : Y.Neutral) :
    Dial Y c (A ⊔ B) where
  clear i :=
    ((h.clear i).pairGrid (k.clear i) hy).ray
      (((A i).realizes_fst (B i)).sup ((A i).realizes_snd (B i)))
  range i := ⟨le_sup_of_le_left (h.range i).1,sup_le (h.upper i) (k.upper i)⟩

lemma Dial.inf (h : Dial Y c A) (k : Dial Y c B) (hy : Y.Neutral) :
    Dial Y c (A ⊓ B) where
  clear i :=
    ((h.clear i).pairGrid (k.clear i) hy).ray
      (((A i).realizes_fst (B i)).inf ((A i).realizes_snd (B i)))
  range i := ⟨le_inf (h.range i).1 (k.range i).1, inf_le_of_left_le (h.upper i)⟩

variable {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {f : Ω → ι → ℝ}

section

variable {L : Type*} [CompleteLattice L] [Ranked L]

def Shows (D : Grid Ω L) (A : ι → Score L) (f : Ω → ι → ℝ) : Prop :=
  ∀ i, D.Realizes (A i) (fun ω => f ω i)

variable {D : Grid Ω L} {A : ι → Score L}

lemma Shows.meas (h : Shows D A f) : Measurable f :=
  Measurable.of_eval fun i => (h i).meas

lemma Shows.mono (h : Shows D A f) : Monotone f :=
  fun _ _ hle i => (h i).mono hle

variable [CutOK L]

lemma shows_still (D : Grid Ω L) (a : ι → ℝ) :
    Shows D (still a) (fun _ => a) :=
  fun i => D.realizes_constant (a i)

lemma shows_isolated (a : ι → ℝ) (i : ι)
    (h : D.Realizes (A i) (fun ω => f ω i)) :
    Shows D (swapIn (still a) A {i}) (fun ω => swapIn a (f ω) {i}) := by
  intro j
  by_cases hj : j = i
  · simpa [hj,swapIn] using h
  · simpa [hj,swapIn,still] using D.realizes_constant (a j)

end

lemma Dial.ae_box [Countable ι] (h : Dial Y c A)
    {D : Grid Ω Y.Cut} (hf : Shows D A f) :
    ∀ᵐ ω ∂D.law, f ω ∈ Set.Icc 0 c := by
  have hi i := ((hf i).inRange_iff _ _).mp (h.range i)
  exact (ae_all_iff.mpr hi).mono fun _ he => ⟨fun i => (he i).1,fun i => (he i).2⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
