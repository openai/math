module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Sweep
public import OAI.NumberTheory.Langlands.WeightMonodromy.Realize
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Window survey: readings for matrices over the period quotient

P7, for `two:p:rank`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open EN
open scoped Ac
set_option autoImplicit false

/-!
We specify readings by the **macro** band recipe (join of joint pulls over
the J rotations). Proofs will implement and analyze them by decomposing
into microbands.

`WindowTheorem` is for input to period rank. For all Radial banks and Radial base optics,
all finite alphabet samples with the indicated field properties, and all
late sweep parameters, the readings have the stated recipe (uniquely and
independently of auxiliary larger sample C and lifts), and give the survey with
the required accuracy. Existence of the optics and alphabets is separate.
-/

open MT Filter

variable {B : Bank} {p : ℕ} [Fact p.Prime]

/-- Properties of the length-one alphabet. Registers carry the stack over it. -/
structure Alphabet (A : Sample p 1) (d : ℕ) : Prop where
  card : Nat.card A = p^d
  width : A.width = d * Real.log p
  frob (x : A) : x^(p^d) = x
  field_ok : IsField A

variable (O : Optic B p .base) (A : Sample p 1) (w : Sweep) (η : ℝ)

/-- Length m alphabet register. -/
abbrev Register := Stack p w.m A

/-- Band image, in negative log radii, all angles. -/
def panel (p : ℕ) (w : Sweep) (η : ℝ) : Image := fun x ↦
  let t := w.t + (2*w.m) * Real.log p
  if t ≤ x.2 ∧ x.2 < t + w.span * Real.log p then η else 0

/-- Image under the projection of an arbitrary Ainf lift. -/
def represents (C : Sample p 1) (x : AinfC p) (b : Register C w) : Prop :=
  Stack.map p w.m C.embed b = WChip.proj p w.m (2*w.m) x

/-- The word rotation by Frobenius steps. -/
def rotation {C : Sample p 1} (inc : A ≤ C) (n : ℕ) : Register A w →+* Register C w :=
  (Stack.map p w.m (Sample.incl inc)).comp (Stack.map p w.m (iterateFrobenius A p n))

variable {m k : Type} [Fintype k]

/-- Formula for fixed sample and entries (for finite row sets).

* For each rotation: jointly pull the product of `m` copies of the macro band
  emitter, along matrix after rotation. We write this pull via the rule
  for emission into a product (row-wise conjunction;
  cf. `Em.emit_pair_iff`). As in `Pulls` the pull is on floor zero.
* Take the join of these `J` readings. -/
def Recipe {C : Sample p 1} (inc : A ≤ C) (b : Matrix m k (Register C w))
    (X : Probe B (k → Register A w)) : Prop :=
  ∃ Y : Fin w.J → Probe B (k → Register A w),
    (∀ (l) {D : L} (z : State B.geo D) (y : D → k → Register A w),
      Sees (Y l) z y ↔ Sees (Em.c B.geo (labOf (k → Register A w)) 0) z y ∧
      ∀ i, Sees (O.stack C w.m (panel p w η)) z
        (fun a ↦ ∑ j, b i j * rotation A w inc (l.val * w.span) (y a j))) ∧
    (∀ Z, X ≤ Z ↔ ∀ l, Y l ≤ Z)

/-- Reading as in the recipe. To be used only where this is well defined
(`WindowDay` below). -/
def reading (F : Matrix m k (Seam p)) : Probe B (k → Register A w) :=
  Classical.epsilon fun X ↦
    ∀ (x : Matrix m k (AinfC p)), (∀ i j, toSeam p (x i j) = F i j) →
      ∀ {C : Sample p 1} (inc : A ≤ C) (b : Matrix m k (Register C w)),
        (∀ i j, represents w C (x i j) (b i j)) →
        Recipe O A w η inc b X

/-- Squared-speed unit. -/
def unitSize (p : ℕ) (w : Sweep) := (w.d : ℝ) * (w.m * Real.log p)

/-- Normalized squared distances from readings. -/
def windowRuler : Ruler (Seam p) where
  d F H :=
    dist (reading O A w η F) (reading O A w η H) ^ 2 /
      (η ^ 2 * unitSize p w)

/-- Survey ranges over Radial banks and Radial base optics, and alphabet samples. -/
def windowSurvey (p : ℕ) [Fact p.Prime] : Survey p :=
  fun w η ↦ {R | ∃ (B : Bank) (O : Optic B p .base) (A : Sample p 1),
    B.Radial ∧ O.Radial ∧ Alphabet A w.d ∧ R = windowRuler O A w η}

/-- At a good sweep point and temperature.

* Sizes and window fit as required.
* Readings determined by the recipe, for **all** lifts and all representatives
  over samples extending the alphabet. Representatives exist simultaneously
  for any finite family.
* Normalization for full-row-rank (right-invertible) matrices.
* For ordinary matrices the reading is a pull of the whole-register anchor. -/
structure WindowDay : Prop where
  card : Real.log (Nat.card (Register A w)) = unitSize p w
  fit {C : Sample p 1} : A ≤ C → WFit .base C w.m (panel p w η)
  reps {ι : Type} [Finite ι] (x : ι → AinfC p) (C₀ : Sample p 1) :
    ∃ (C : Sample p 1), C₀ ≤ C ∧ A ≤ C ∧ ∀ i, ∃ b, represents w C (x i) b
  recipe {m k : Type} [Fintype m] [Fintype k]
    (F : Matrix m k (Seam p))
    (x : Matrix m k (AinfC p)) (lift : ∀ i j, toSeam p (x i j) = F i j)
    {C : Sample p 1} (inc : A ≤ C) (b : Matrix m k (Register C w))
    (rep : ∀ i j, represents w C (x i j) (b i j))
    (X : Probe B (k → Register A w)) :
    Recipe O A w η inc b X ↔ X = reading O A w η F

  norm {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (F : Matrix m k (Seam p)) : Full F →
    dist (reading O A w η F) (Em.c B.geo _ 0) ^ 2 =
      η ^ 2 * (Fintype.card m * unitSize p w)
  ordinary {m k : Type} [Fintype m] [Fintype k]
    (F : Matrix m k ℤ_[p]) :
    Pulls (reading O A w η (F.map (algebraMap ℤ_[p] (Seam p))))
      (Em.c B.geo (labOf (m → Register A w)) η)
      (fun y i ↦ ∑ j, (PadicInt.toZModPow w.m (F i j)).val • y j)

/-- Late points are good, and the survey is accurate. -/
structure WindowTheorem (p : ℕ) [Fact p.Prime] : Prop where
  day (H : ℝ) :
    ∀ᶠ m in atTop, ∀ (w : Sweep) (η : ℝ), w.m = m → w.adapted H η →
      ∀ {B : Bank} [B.Radial] (O : Optic B p .base) [O.Radial] (A : Sample p 1),
        Alphabet A w.d → WindowDay O A w η
  accuracy : Accuracy p (windowSurvey p)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
