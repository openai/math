module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Whisker
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Diagonal sums of period pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide.Valid

open scoped Ac

variable {ι : Type} [Fintype ι]

private theorem exact_of_split {C : Ac} [Abel C] {X Y : C} {Z T : ι → C}
    {p : Mor X X} {q : Mor X Y}
    (a : ∀ i, Mor X (Z i)) (b : ∀ i, Mor (Z i) X)
    (t : ∑ i, a i ≫ₐ b i = aid X)
    (c : ∀ i, Mor Y (T i)) (d : ∀ i, Mor (T i) Y)
    {f : ∀ i, Mor (Z i) (Z i)} {g : ∀ i, Mor (Z i) (T i)} (e : ∀ i, ExactA (f i) (g i))
    (hp : ∀ i, b i ≫ₐ p = f i ≫ₐ b i)
    (hq : ∀ i, b i ≫ₐ q = g i ≫ₐ d i)
    (hq' : ∀ i, q ≫ₐ c i = a i ≫ₐ g i) : ExactA p q := by
  have all (x : El X) : ∑ i, b i (a i x) = x := by simpa using Mor.congr t x
  intro x
  constructor
  · intro h
    have zero (i) : g i (a i x) = 0 := by simpa [h] using Mor.congr (hq' i).symm x
    choose y hy using fun i => (e i).exists_of_eq_zero (zero i)
    refine ⟨∑ i, b i (y i), ?_⟩
    rw [Mor.map_sum]
    exact Eq.trans (Finset.sum_congr rfl fun i _ => by
      simpa [hy] using Mor.congr (hp i) (y i)) (all x)
  · rintro ⟨y, rfl⟩
    rw [← all y, Mor.map_sum, Mor.map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : b i ≫ₐ p ≫ₐ q = 0 := by
      rw [← Mor.seq_assoc, hp, Mor.seq_assoc, hq, ← Mor.seq_assoc, (e i).seq_eq_zero, Mor.zero_seq]
    simpa using Mor.congr h (a i y)

variable {B : Bench} {H K : Heart} {u : B.Eye H} {v : B.Eye K}
    {s : Slide u v} {r : ℝ}

lemma diagonal (h : s.Valid r) {X : B.N} {Z : ι → B.N}
    (a : ∀ i, B.Arr X (Z i)) (b : ∀ i, B.Arr (Z i) X)
    (t : ∑ i, a i ≫ₐ b i = aid _)
    {p q : B.Arr X X} {f g : ∀ i, B.Arr (Z i) (Z i)} (e : ∀ i, s.Fits (f i) (g i))
    (hp : ∀ i, b i ≫ₐ p = f i ≫ₐ b i)
    (hp' : ∀ i, p ≫ₐ a i = a i ≫ₐ f i)
    (hq : ∀ i, b i ≫ₐ q = g i ≫ₐ b i)
    (hq' : ∀ i, q ≫ₐ a i = a i ≫ₐ g i) :
    s.Fits p q := by
  have tot : ∑ i, v.map (a i) ≫ₐ v.map (b i) = aid _ := by
    simpa using! congrArg v.view.map t
  unfold Fits at *
  refine ⟨?_, ?_, ?_, h.epic _⟩
  · refine exact_of_split _ _ tot (fun i => v.map (a i)) (fun i => v.map (b i))
      (fun i => (e i).pd) ?_ ?_ ?_ <;> simp only [← Eye.map_seq, hp, hq, hq', implies_true]
  · refine exact_of_split _ _ tot (fun i => v.map (a i)) (fun i => v.map (b i))
      (fun i => (e i).dp) ?_ ?_ ?_ <;> simp only [← Eye.map_seq, hp, hp', hq, implies_true]
  · refine exact_of_split _ _ tot (fun i => s.incl.map (u.map (a i))) _
      (fun i => (e i).pq) ?_ (fun i => h.natural _) (fun i => (h.natural _).symm)
    simp only [← Eye.map_seq, hp, implies_true]

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide.Valid
