module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Recipe
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank

/-!
# Actual cash semantics through joins

For the sample inscription, in common-window array joins (cf. `box:offers`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Duration Supply Filter ArithmeticIntersections Arith

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}

omit [HaveSys] in
private lemma pile_congr {X : Type*} [Lattice X] {ι : Type*} {o : X} {a : Finset ι} {v w : ι → X}
    (h : ∀ i ∈ a, v i = w i) : pile o a v = pile o a w :=
  le_antisymm (pile_mono _ fun _ hi => (h _ hi).le) (pile_mono _ fun _ hi => (h _ hi).ge)

variable [LengthComplete B.R.G]
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}

variable (f : Festival B T R) (t : Terrain l y) (w : Sigils) (d : Badge → ℝ)
  (h : t.venue.Pose Z → ℝ) (a : Finset (t.venue.Pose Z))

/-- The join **in arithmetic**, as in `Duration.offer`. -/
def stack := choosePile 0 a (fun P => plate f t w P d) h

lemma stack_bound : IsScalarBound 0 (stack f t w d h a) :=
  choosePile_bound _ (fun _ => plate_bound ..) ..

lemma printout_mem (P : t.venue.Pose Z)
    (hd : ∀ b ∈ w.forget, 0 ≤ d b) {Ω hgt : ℝ} (hn : 0 ≤ Ω) (hw : hgt ≤ Ω) :
    printout f t w P d hgt ∈ Set.Icc 0 (shift 0 Ω) :=
  ⟨le_sup_right, sup_le ((shift_mono_left _ (plate_nonpos _ _ _ _ _ hd)).trans
    (shift_mono_right _ hw)) (le_shift _ hn)⟩

lemma stack_mem (hd : ∀ b ∈ w.forget, 0 ≤ d b) {Ω : ℝ}
    (hn : 0 ≤ Ω) (hw : ∀ P ∈ a, h P ≤ Ω) :
    stack f t w d h a ∈ Set.Icc 0 (shift 0 Ω) :=
  ⟨le_pile .., pile_le.mpr ⟨le_shift _ hn, fun P hp =>
    (printout_mem _ _ _ _ _ hd hn (hw P hp)).2⟩⟩

variable [Complete B.R]

lemma stack_good : (B.prime p).sections.Good (stack f t w d h a) :=
  (B.prime p).allBounded (stack_bound ..)

variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
  [(B.prime p).Central]
variable (e : EncoreSeat (B.prime p)) (Ω : ℝ)

/-- The join of samples equals the readout of the actual arithmetic join. -/
theorem cash_stack (hd : ∀ b ∈ w.forget, 0 ≤ d b) (hn : 0 ≤ Ω) (hw : ∀ P ∈ a, h P ≤ Ω) :
    cash (row f e S w) (a.sup (fun P => (inscription f e l y).sample t w P d Ω (h P))) =
      read f e (stack f t w d h a) := by
  erw [cash_pile _ hn, stack, Duration.read,
    rep_choosePile _ (B.prime p).allBounded _ (fun P => plate_bound ..),
    choosePile_map _ e.s.emb.map_sup e.s.emb.map_shift, e.s.emb.map_zero,
    choosePile]
  refine pile_congr fun P hP => ?_
  erw [Function.comp_apply, cash_inscription _ _ _ _ _ _ hd hn (hw _ hP), read_printout]
  rfl

/-- In particular rank of this join is the true length of that join. -/
theorem rank_stack (hd : ∀ b ∈ w.forget, 0 ≤ d b) (hn : 0 ≤ Ω) (hw : ∀ P ∈ a, h P ≤ Ω) :
    rk (a.sup (fun P => (inscription f e l y).sample t w P d Ω (h P))) =
      gap ((B.prime p).sections.rep (stack f t w d h a) e.s.e) 0 := by
  rw [← e.s.emb.gap_map, e.s.emb.map_zero, ← Duration.read, ← cash_stack _ _ _ _ _ _ _ _ hd hn hw, gap_cash]
  have dim : (row f e S w).dim = 1 := (e.s.rows.row_dim _).trans (f.lift.dim ..)
  rw [dim, inv_one, one_mul]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
