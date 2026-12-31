module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Tube
public import OAI.NumberTheory.Langlands.SparseDefs
import Mathlib.Tactic.LinearCombination

/-!
# Sheets

Abstraction for dispatching Book points along a layout; here at the level of
the Jordan limit, insulated from the category theory underlying the arenas.
A sheet has tags (labeling the layout; e.g., vertices of a side). For
each tag at each step, specify a Book point. This determines a point in
the tube. Its pairings, even though they can be unbounded, can be computed
by averaging local pairings (`Sheet.pair`).

* `Paper`: alphabet sequence, with entropy rate at each step
* `Ink`: assignments of Book points to tags
* `Model`: local Book for computations
* `Sheet`: way of evaluating Ink into a tube

The intended construction of the average additionally involves the masses
of blocks in a split and choosing one model per tag. A final normalization
close to one at each step ensures our simple average-rate identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

structure Paper where
  Ω : ℕ → Type
  [fin : ∀ n, Finite (Ω n)]
  [ne : ∀ n, Nonempty (Ω n)]
  rate : ℕ → ℝ
  rate_pos : ∀ n, 0 < rate n

attribute [instance] Paper.fin Paper.ne

abbrev Tags := ℕ → Type

abbrev Route (I J : Tags) := ∀ n, I n → J n

abbrev oneTag : Tags := fun _ => Unit

abbrev Ink (P : Paper) (I : Tags) := ∀ n, I n → BookPoint (P.Ω n)

variable {P : Paper} {I J : Tags}

def Budgeted (x : Ink P I) : Prop :=
  ∃ c : ℝ, ∀ n i, (x n i).energy ≤ c * Real.log (Nat.card (P.Ω n))

/-- Pull a tagged family. -/
def along {X : ℕ → Type*} (f : Route I J) (x : ∀ n, J n → X n) :
    ∀ n, I n → X n := fun n i => x n (f n i)

theorem Budgeted.along {x : Ink P J} (h : Budgeted x) (f : Route I J) :
    Budgeted (along f x) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n i => hc n (f n i)⟩

structure Model (P : Paper) (n : ℕ) where
  X : Type
  [metric : MetricSpace X]
  [zero : Zero X]
  [cat : CAT0Cone X]
  book : Book (P.Ω n) X
  sparse : book.Sparse

attribute [instance] Model.metric Model.zero Model.cat

/-- Normalization. -/
def Paper.mass (P : Paper) (b : ℕ → ℝ) : H := sn (P.rate * b)

theorem Paper.mass_zero (P : Paper) : P.mass 0 = 0 := by simp [mass]

theorem Paper.mass_add (P : Paper) (a b : ℕ → ℝ) :
    P.mass (a + b) = P.mass a + P.mass b := by simp [mass, mul_add]

theorem Paper.mass_mono (P : Paper) : Monotone P.mass :=
  fun _ _ h => sn_mono (fun n => mul_le_mul_of_nonneg_left (h n) (P.rate_pos n).le)

structure Sheet (T : Tube.{0}) (P : Paper) (I : Tags) where
  ev : Ink P I → Pt T
  avg : ((n : ℕ) → I n → Model P n → ℝ) →+ H
  mono : Monotone avg
  rate (b : ℕ → ℝ) : avg (fun n _ m => m.book.rate * b n) = P.mass b
  pair {x y : Ink P I} (hx : Budgeted x) (hy : Budgeted y) :
    ev x ⬝ ev y = avg (fun n i m => pairing (m.book (x n i)) (m.book (y n i)))

variable {T V : Tube.{0}}

namespace Sheet

/-- Change of layout. `f` maps fine indices to coarse indices. Besides
closeness we have accuracy on pairings, even against growing tests. -/
structure Finer (S : Sheet T P I) (C : Sheet T P J) (f : Route I J) : Prop where
  near {x : Ink P J} : Budgeted x → Near (C.ev x) (S.ev (along f x))
  pair {x : Ink P J} {y : Ink P I} (hx : Budgeted x) (hy : Budgeted y) :
    C.ev x ⬝ S.ev y = S.ev (along f x) ⬝ S.ev y

/-- Copying through a grading. -/
def Copies (S : Sheet T P I) (g : Beam T V) (D : Sheet V P I) : Prop :=
  ∀ ⦃x : Ink P I⦄, Budgeted x → Near (g (S.ev x)) (D.ev x)

variable (S : Sheet T P I) {x y z : Ink P I} {b : ℕ → ℝ}

theorem pair_le (hx : Budgeted x) (hy : Budgeted y)
    (h : ∀ n i (m : Model P n),
      pairing (m.book (x n i)) (m.book (y n i)) ≤ m.book.rate * b n) :
    S.ev x ⬝ S.ev y ≤ P.mass b := by
  rw [S.pair hx hy, ← S.rate]
  exact S.mono h

theorem le_pair (hx : Budgeted x) (hy : Budgeted y)
    (h : ∀ n i (m : Model P n),
      m.book.rate * b n ≤ pairing (m.book (x n i)) (m.book (y n i))) :
    P.mass b ≤ S.ev x ⬝ S.ev y := by
  rw [S.pair hx hy, ← S.rate]
  exact S.mono h

theorem pair_eq (hx : Budgeted x) (hy : Budgeted y)
    (h : ∀ n i (m : Model P n),
      pairing (m.book (x n i)) (m.book (y n i)) = m.book.rate * b n) :
    S.ev x ⬝ S.ev y = P.mass b := by
  rw [S.pair hx hy, ← S.rate]
  exact congrArg S.avg (by ext; apply h)

theorem near (hx : Budgeted x) (hy : Budgeted y) (hb : P.mass b = 0)
    (h : ∀ n i (m : Model P n),
      dist (m.book (x n i)) (m.book (y n i)) ^ 2 ≤ m.book.rate * b n) :
    Near (S.ev x) (S.ev y) := by
  rw [near_iff, ← sub_nonpos, ← hb, S.pair hx hx, S.pair hy hy, S.pair hx hy, ← S.rate,
    two_mul, ← map_add, ← map_add, ← map_sub]
  apply S.mono
  intro n i m
  simpa only [Pi.sub_apply, Pi.add_apply, dist_sq_eq (m.book (x n i)) (m.book (y n i)),
    pairing_self, two_mul] using h n i m

theorem near_add (hx : Budgeted x) (hy : Budgeted y) (hz : Budgeted z)
    (h : ∀ n i (m : Model P n),
      coneAdd (m.book (x n i)) (m.book (y n i)) = m.book (z n i)) :
    Near (S.ev x + S.ev y) (S.ev z) := by
  rw [near_iff, add_self_pr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_pr ..) zero_le_two)
  rw [S.pair hx hx, S.pair hy hy, S.pair hx hy, S.pair hz hz, S.pair hx hz, S.pair hy hz]
  simp only [two_mul, ← map_add]
  apply S.mono
  intro n i m
  simp only [Pi.add_apply, ← h n i m, pairing_coneAdd_self]
  generalize m.book (x n i) = a, m.book (y n i) = c
  rw [pairing_comm a (coneAdd ..), pairing_comm c (coneAdd ..)]
  linear_combination 2 * (pairing_coneAdd_ge a c a + pairing_coneAdd_ge a c c + pairing_comm a c)

theorem near_smul (k : ℕ) (hx : Budgeted x) (hy : Budgeted y)
    (h : ∀ n i (m : Model P n),
      dilate k (m.book (x n i)) = m.book (y n i)) :
    Near (k • S.ev x) (S.ev y) := by
  rw [near_iff, smul_pr, pr_smul, smul_pr, S.pair hx hx, S.pair hy hy, S.pair hx hy]
  rw [two_mul]
  simp only [← nsmul_eq_mul, ← map_nsmul, ← map_add]
  apply S.mono
  intro n i m
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [← h n i m, pairing_dilate _ _ (Nat.cast_nonneg k),
    pairing_dilate_right _ _ (Nat.cast_nonneg k), nsmul_eq_mul]
  exact le_rfl

theorem near_zero (hx : Budgeted x)
    (h : ∀ n i (m : Model P n), m.book (x n i) = 0) :
    Near (S.ev x) 0 := by
  symm
  simpa using S.near_smul 0 hx hx (fun n i m => by simp [h])

end Sheet

/-- Atlas of sheets in one arena and level. Each arrow must be a refinement;
we don't need composition. -/
structure Atlas (T : Tube.{0}) (P : Paper) where
  Shape : Tags → Type
  center : Shape oneTag
  sheet {I : Tags} : Shape I → Sheet T P I
  Arrow {I J : Tags} : Shape I → Shape J → Route I J → Prop
  arrow_center {I : Tags} (D : Shape I) : Arrow D center (fun _ _ => ())
  finer {I J : Tags} {D : Shape I} {E : Shape J} {f : Route I J} :
    Arrow D E f → (sheet D).Finer (sheet E) f

namespace Atlas

variable {A : Atlas T P}

abbrev root (A : Atlas T P) := A.sheet A.center

theorem toRoot (D : A.Shape I) :
    (A.sheet D).Finer A.root (fun _ _ => ()) :=
  A.finer (A.arrow_center D)

end Atlas
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
