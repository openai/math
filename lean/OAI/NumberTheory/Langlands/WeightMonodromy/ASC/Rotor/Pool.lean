module

public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.Combinatorics.Langlands.Bump
import Mathlib.Tactic.Linarith

/-!
# Diagonal exactness: tuple estimates

Abstract price of a tuple of age profiles on different labels. If
supermodular, and if the price for changing coordinate i amid scalar
background t is b t times the change in mean, get increment bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

variable {ι : Type*} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Age profiles. -/
abbrev Ages (L : Type*) [CompleteLattice L] [Ranked L] [CutOK L] (a : ℝ) :=
  Set.Icc (0 : Score2 L) (Score2.constant a)

/-- Tuple estimate hypotheses, with coefficient `b` (uniform among labels).
The age cap is `a`. No constraint outside profiles. -/
structure Pool (P : (ι → Score2 L) → ℝ) (a b : ℝ) : Prop where
  cap : 0 ≤ a
  rate : 0 ≤ b
  zero : P 0 = 0
  blend {x y} (hx : ∀ i, x i ∈ Ages L a) (hy : ∀ i, y i ∈ Ages L a) :
    P x + P y ≤ P (x ⊓ y) + P (x ⊔ y)
  amid {x y} (hx : ∀ i, x i ∈ Ages L a) (hy : ∀ i, y i ∈ Ages L a)
      {t} (ht : t ∈ Set.Icc 0 a) (i : ι)
      (tx : ∀ j, j ≠ i → x j = .constant t) (ty : ∀ j, j ≠ i → y j = .constant t) :
    P y - P x = b * t * ((y i).mean - (x i).mean)

theorem cmono {t s : ℝ} (h : t ≤ s) :
    Score2.constant (L := L) t ≤ Score2.constant s :=
  Score.constant_mono h

theorem const_ages {t a : ℝ} (h : t ∈ Set.Icc 0 a) :
    Score2.constant t ∈ Ages L a := ⟨cmono h.1, cmono h.2⟩

/-- Diagonal increments. -/
structure Basin (D : Score2 L → ℝ) (a B : ℝ) : Prop where
  cap : 0 ≤ a
  rate : 0 ≤ B
  zero : D 0 = 0
  blend {x y} (hx : x ∈ Ages L a) (hy : y ∈ Ages L a) :
    D x + D y ≤ D (x ⊓ y) + D (x ⊔ y)
  mono {x y} (hx : x ∈ Ages L a) (hy : y ∈ Ages L a) (h : x ≤ y) : D x ≤ D y
  step {x y} (hx : x ∈ Ages L a) (hy : y ∈ Ages L a) (h : x ≤ y)
      {t} (ht : t ∈ Set.Icc 0 a) (yt : y ≤ .constant t) :
    D y - D x ≤ B * t * (y.mean - x.mean)

namespace Pool

open Combinatorics.Langlands

variable {P : (ι → Score2 L) → ℝ} {a b t : ℝ} {x y : ι → Score2 L}

private theorem bump_nonneg (hP : Pool P a b) {i}
    (hx : ∀ j, x j ∈ Ages L a) (hy : ∀ j, y j ∈ Ages L a) (h : Bump i x y) :
    P x ≤ P y := by
  classical
  let v (j : ι) := if j = i then y j else 0
  have za : 0 ∈ Set.Icc 0 a := ⟨le_rfl, hP.cap⟩
  have vi : ∀ j, v j ∈ Ages L a := fun j => by
    unfold v; split
    · exact hy j
    · exact const_ages za
  have xv : x ⊔ v = y := by
    funext j; rw [Pi.sup_apply]; unfold v; split
    · exact sup_eq_right.mpr (h.le j)
    · exact (sup_eq_left.mpr (hx j).1).trans (h.eq ‹_›)
  have meet : ∀ j, (x ⊓ v) j ∈ Ages L a := fun j =>
    ⟨le_inf (hx j).1 (vi j).1, inf_le_left.trans (hx j).2⟩
  have empty (j : ι) (hj : j ≠ i) : (x ⊓ v) j = 0 := by
    rw [Pi.inf_apply, show v j = 0 from ite_eq_right hj]
    exact inf_eq_right.mpr (hx j).1
  have amid := hP.amid meet vi za i empty (fun _ hj => ite_eq_right hj)
  rw [mul_zero, zero_mul, sub_eq_zero] at amid
  have hblend := hP.blend hx vi
  rw [xv, amid] at hblend
  linarith only [hblend]

private theorem bump_cost (hP : Pool P a b) {i}
    (hx : ∀ j, x j ∈ Ages L a) (hy : ∀ j, y j ∈ Ages L a) (h : Bump i x y)
    (ht : t ∈ Set.Icc 0 a) (yt : ∀ j, y j ≤ .constant t) :
    P y - P x ≤ b * t * ((y i).mean - (x i).mean) := by
  classical
  let v (j : ι) := if j = i then x j else Score2.constant t
  have vi : ∀ j, v j ∈ Ages L a := fun j => by
    unfold v; split
    · exact hx j
    · exact const_ages ht
  have yv : y ⊓ v = x := by
    funext j; rw [Pi.inf_apply]; unfold v; split
    · exact inf_eq_right.mpr (h.le j)
    · exact (inf_eq_left.mpr (yt j)).trans (h.eq ‹_›).symm
  have join : ∀ j, (y ⊔ v) j ∈ Ages L a := fun j =>
    ⟨(hy j).1.trans le_sup_left, sup_le (hy j).2 (vi j).2⟩
  have full (j : ι) (hj : j ≠ i) : (y ⊔ v) j = .constant t := by
    rw [Pi.sup_apply, show v j = .constant t from ite_eq_right hj]
    exact sup_eq_right.mpr (yt j)
  have amid := hP.amid vi join ht i (fun _ hj => ite_eq_right hj) full
  rw [Pi.sup_apply, show v i = x i from ite_eq_left rfl, sup_eq_left.mpr (h.le i)] at amid
  have hblend := hP.blend hy vi
  rw [yv] at hblend
  linarith only [amid, hblend]

private theorem corner (hx : ∀ i, x i ∈ Ages L a) (hy : ∀ i, y i ∈ Ages L a)
    {z} (hz : CornerOf x y z) (i) : z i ∈ Ages L a := by
  rcases hz i with h|h <;> rw [h]
  · exact hx i
  · exact hy i

theorem mono [Finite ι] (hP : Pool P a b)
    (hx : ∀ i, x i ∈ Ages L a) (hy : ∀ i, y i ∈ Ages L a) (h : x ≤ y) : P x ≤ P y := by
  refine Bump.walk h (fun z => P x ≤ P z) le_rfl ?_
  intro i u v hu hv hb _ _ _ ih
  exact ih.trans (bump_nonneg hP (corner hx hy hu) (corner hx hy hv) hb)

theorem step [Fintype ι] (hP : Pool P a b)
    (hx : ∀ i, x i ∈ Ages L a) (hy : ∀ i, y i ∈ Ages L a) (h : x ≤ y)
    (ht : t ∈ Set.Icc 0 a) (yt : ∀ i, y i ≤ .constant t) :
    P y - P x ≤ b * t * (∑ i, (y i).mean - ∑ i, (x i).mean) := by
  refine Bump.walk h (fun z => P z - P x ≤ b * t * (∑ i, (z i).mean - ∑ i, (x i).mean))
    (by simp) ?_
  intro i u v hu hv hb _ _ _ ih
  have hc := bump_cost hP (corner hx hy hu) (corner hx hy hv) hb ht
    (fun j => (hv.right h j).trans (yt j))
  have eq : (v i).mean - (u i).mean = ∑ j, (v j).mean - ∑ j, (u j).mean := by
    rw [← Finset.sum_sub_distrib]
    symm
    refine Fintype.sum_eq_single i ?_
    intro j hji; rw [← hb.eq hji, sub_self]
  rw [eq] at hc
  linarith only [ih, hc]

theorem basin [Finite ι] (hP : Pool P a b) :
    Basin (fun x => P (fun _ => x)) a (b * Nat.card ι) where
  cap := hP.cap
  rate := mul_nonneg hP.rate (Nat.cast_nonneg ..)
  zero := hP.zero
  blend hx hy := hP.blend (fun _ => hx) (fun _ => hy)
  mono hx hy h := hP.mono (fun _ => hx) (fun _ => hy) (fun _ => h)
  step hx hy h _ ht yt := by
    let := Fintype.ofFinite ι
    apply le_trans (hP.step (fun _ => hx) (fun _ => hy) (fun _ => h) ht (fun _ => yt))
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
      nsmul_eq_mul, nsmul_eq_mul]
    linarith only

end Pool

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
