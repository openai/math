module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Staves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
import OAI.NumberTheory.Langlands.RateJoin

/-!
# Supplements interpreting arithmetic measurements

In pressure's arithmetic measurement:
* evaluated formula for the finite-duration rectangle at every evaluation;
* how to view even the large mixed-rate labels in a single physical slot.

Works directly on recipe inputs, not qualifying that poses, waveforms,
or the arithmetic ingredients exist/satisfy all conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Duration

open ArithmeticIntersections Arith

section
variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
variable (J : SGFun K.groupoid (Row.core C))
variable {S : LMS C} {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
variable {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
variable {L : Ω → LMS C}

private def Matches (s : S.Sections μ L) (e : Ω) {A : Row C}
    (x : S A) (y : L e A) : Prop :=
  s.Good x ∧ x ≤ 0 ∧ s.rep x e = y

variable {s : S.Sections μ L} {e : Ω}

private lemma Matches.act {A B : Row C} (i : A.Iso B) {x : S A} {y : L e A}
    (h : Matches s e x y) :
    Matches s e (S.act i x) ((L e).act i y) := by
  refine ⟨h.1.act i, (S.act_mono i h.2.1).trans (S.act_zero _).le, ?_⟩
  rw [h.1.rep_act, h.2.2]

private lemma Matches.mul {A B : Row C} {x : S A} {y : L e A}
    {x' : S B} {y' : L e B} (h : Matches s e x y) (h' : Matches s e x' y') :
    Matches s e (S.mul x x') ((L e).mul y y') := by
  refine ⟨h.1.mul h'.1, (S.mul_mono h.2.1 h'.2.1).trans (S.mul_zero_zero ..).le, ?_⟩
  rw [h.1.rep_mul h'.1, h.2.2, h'.2.2]

variable {ι : Type} [DecidableEq ι] {κ : ι → Lab K}
variable (x : ∀ i, S (J.row (κ i))) (y : ∀ i, L e (J.row (κ i)))

private lemma fold_matches {a} (t : Tree a) (h : ∀ i ∈ a, Matches s e (x i) (y i)) :
    Matches s e (fold J x t) (fold J y t) := by
  induction t with
  | nil =>
    rw [fold, fold]
    exact ⟨s.good_zero _, le_rfl, s.rep_zero_exact ..⟩
  | single i =>
    rw [fold, fold]
    exact (h i (Finset.mem_singleton_self i)).act _
  | cat g _ _ ih ik =>
    rw [fold, fold]
    have w := (ih fun i hi => h i (g.left hi)).mul (ik fun i hi => h i (g.right hi))
    exact (w.act _).act _

private lemma batch_matches (a) (h : ∀ i ∈ a, Matches s e (x i) (y i)) :
    Matches s e (batch J x a) (batch J y a) :=
  fold_matches _ _ _ _ h

end

section
variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [Coherent B.R] (f : Festival B T R) {p : Nat.Primes}

/-- Evaluate the recipe on a leaf, directly at one evaluation. -/
def leafAt (e : (B.prime p).Eval) {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {h : Chassis c} {m : Micro} {l : m.Leaf}
    (x : Chip) (s : h.Songs p m l) (q t : ℝ) :=
  let y := (f.choir e).player f.tuner (f.sky.gen.pull (R 1)) x s t
  clip 0 (shift (f.lift.fiber 1 e y) (-((m.peak ^ 2 + q) * t))) (m.M * t)

variable [f.lift.Sound]

private lemma leaf_matches (e : (B.prime p).Eval)
    {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c} {m : Micro} {l : m.Leaf}
    (x : Chip) (s : h.Songs p m l) (q t : ℝ) (ht : 0 ≤ t) {k} (hp : f.Plays k x s t) :
    Matches (B.prime p).sections e (tail f x s q t) (leafAt f e x s q t) := by
  let b := m.M * t
  let z := -((m.peak ^ 2 + q) * t)
  let W := f.lift.row 1 (h.leafLab R x m l)
  have g := f.lift.sections 1 _ hp.reg
  have g₀ := (B.prime p).sections.good_zero W
  have g₁ := g₀.shift (-b)
  have g₂ := g.shift z
  refine ⟨g₁.sup (g₂.inf g₀), sup_le ?_ inf_le_right, ?_⟩
  · exact (shift_mono le_rfl (neg_nonpos.mpr (mul_nonneg m.M_pos.le ht))).trans
      (shift_zero _).le
  · simp only [tail, leafAt, clip]
    rw [g₁.rep_sup (g₂.inf g₀), g₂.rep_inf g₀, g₀.rep_shift, g.rep_shift,
      LMS.Sections.rep_zero_exact, f.lift.eval _ _ _ hp.reg, hp.eval]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    (r : Station I l y) (A : Badges) (d : I → Badge → ℝ)

/-- Direct formula at every evaluation, under the conditions in Playback. -/
theorem rectangle_evaluated (i) (X : r.poses A i) {k : ℕ}
    (h : ∀ (j : r.threads ⊤ A i), ∀ t : ℝ, 0 ≤ t →
      f.Plays k (r.x j.1) (r.route ⊤ A i X j) t)
    (hd : ∀ b ∈ A, 0 ≤ d i b) (e : (B.prime p).Eval) :
    rectangle f r A d i X ≤ 0 ∧
    (B.prime p).sections.rep (rectangle f r A d i X) e =
      batch (reg f) (fun j : Sigil =>
        if hb : j.1.slot ∈ A.slots then
          let m := (r.lens i).layer j
          batch (reg f)
            (fun w => leafAt f e (r.x j.1) (X.songs (r.s i) j.1 hb m w)
              (m.fee ((r.s i).score j.1) w) (d i j.1))
            (((⊤ : Reserve).bits j.1).leaves m)
        else 0) (r.word A i) := by
  unfold rectangle
  refine (batch_matches _ _ _ _ ?_).2
  intro j hj
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
  have hs : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
  dsimp only [signal]
  rw [dite_eq_left hs, dite_eq_left hs]
  unfold chip
  refine batch_matches _ _ _ _ fun w hw => ?_
  exact leaf_matches _ _ _ _ _ _ (hd _ hb)
    (h ⟨⟨b, hb⟩, w, hw⟩ _ (hd _ hb))

end

section
open Lab Filter

abbrev fineRate (n : ℕ) : PosReal :=
  ⟨(n.factorial : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)⟩

variable {K : LabelKit} {R : RateAtlas K}

/-- Can present the label at a common slot rate 1/(n!), for any sufficiently
large n. Thus even a finite list can use the same rate. -/
def Repackable (R : RateAtlas K) (L : Lab K) :=
  ∀ᶠ n in atTop, ∃ A, Nonempty (Gate L (R (fineRate n) A))

private lemma slots {a w : PosReal} (A) {k} (h : RateCopies k a w) :
    ∃ B, Nonempty (Gate (R w A) (R a B)) := by
  induction h with
  | one => exact ⟨_, ⟨Gate.refl _⟩⟩
  | step _ g ih =>
    obtain ⟨B, ⟨b⟩⟩ := ih
    refine ⟨A.prod B, ⟨?_⟩⟩
    exact ((R.join g A).symm.trans ((Gate.refl _).prod b)).trans ((R a).mul A B)

private lemma repackable_rat {q : ℚ} (h : 0 < (q : ℝ)) (A) : Repackable R (R ⟨q, h⟩ A) := by
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos hn
  apply slots A (k := q.num.toNat * d)
  change (_ : ℝ) * (n.factorial : ℝ)⁻¹ = q
  have qp : 0 < q := by exact_mod_cast h
  have qn : (q.num.toNat : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr qp.le)
  rw [Nat.cast_mul, qn, Rat.cast_def, ← div_eq_mul_inv]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_pos.ne')
    (Nat.cast_ne_zero.mpr q.den_pos.ne')).mpr
  rw [hd, Nat.cast_mul, mul_assoc, mul_comm (d : ℝ)]

private lemma Repackable.prod {A B} (h : Repackable R A) (k : Repackable R B) :
    Repackable R (A.prod B) := by
  filter_upwards [h, k] with n ha hb
  obtain ⟨_, ⟨a⟩⟩ := ha
  obtain ⟨_, ⟨b⟩⟩ := hb
  exact ⟨_, ⟨(a.prod b).trans ((R _).mul _ _)⟩⟩

private lemma Repackable.pack {ι : Type} [Finite ι] {A : ι → Lab K} (h : ∀ i, Repackable R (A i)) :
    Repackable R (pack A) := by
  classical
  let := Fintype.ofFinite ι
  refine EN.tensPi_induct (.pack A) (fun _ L _ => Repackable R L) ?_
    (fun i _ _ _ _ ih => (h i).prod ih) ?_
  · exact Eventually.of_forall fun n => ⟨_, ⟨(R _).unit⟩⟩
  · intro L e _ ih
    filter_upwards [ih] with n hn
    obtain ⟨_, ⟨a⟩⟩ := hn
    exact ⟨_, ⟨e.symm.trans a⟩⟩

theorem leaf_repackable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {h : Chassis c} {x m l} : Repackable R (h.leafLab R x m l) := by
  apply Repackable.prod
  · exact repackable_rat ..
  · exact Repackable.pack fun _ => repackable_rat ..

theorem word_repackable {p : Nat.Primes} {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*}
    (r : Station I l y) (P : Reserve) (A : Badges) (i : I) :
    Repackable R (r.lab R P A i) := by
  apply Repackable.pack
  intro
  apply Repackable.pack
  exact fun _ => leaf_repackable

end

end Duration

end OAI.NumberTheory.Langlands.LatticeModifications
