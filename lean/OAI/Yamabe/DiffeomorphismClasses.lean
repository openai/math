module

public import OAI.Yamabe.ExoticSphere
import OAI.Yamabe.RoundObstruction.EndpointInvariance
import OAI.Yamabe.Manifolds.Orientation.Basic
import OAI.Yamabe.Manifolds.AtlasLocalDifferential

/-!
An orientation-preserving diffeomorphism preserves the count, which strictly
increases with the index. The two signs of a pulled-back orientation bound
the size of each unoriented diffeomorphism class.
-/

open scoped Manifold ContDiff

namespace OAI.Yamabe

open Surgery Manifolds

/-- With suitable orientations, the fillings are pairwise distinct up to
orientation-preserving diffeomorphism. -/
public theorem injective_of_orientation_preserving_diffeomorphism :
    ∃ o : ∀ j, Orientation (filling j),
      (∀ j, (o j).Regular) ∧
      ∀ i j (φ : filling i ≃ₘ⟮𝓡 4, 𝓡 4⟯ filling j), (o i).PreservesOrientation (o j) φ → i = j := by
  -- Use orientations admitting the respective counts;
  -- such orientations exist by calibration.
  choose o P q h using fun j ↦ (filling_is_calibrated_and_exotic j).2.1.exists_countedEndpoint
  refine ⟨o, fun j ↦ (h j).1, ?_⟩
  intro i j φ pos
  apply TorusCap.fillingDegreeFormula_injective
  exact (h i).2.count_eq_of_oriented_diffeomorphism (h j).2 (filling_homeomorphic i) φ.toHomeomorph
    (Smooth.of_contMDiff φ.contMDiff) (Smooth.of_contMDiff φ.symm.contMDiff) pos

variable {i j : ℕ}

private abbrev FillingDiffeomorph (i j : ℕ) :=
  filling i ≃ₘ⟮𝓡 4, 𝓡 4⟯ filling j

private theorem smooth_of_diffeomorphism (φ : FillingDiffeomorph i j) : Smooth 1 φ :=
  (Smooth.of_contMDiff (n := ⊤) φ.contMDiff).of_le le_top

/-- A diffeomorphism preserves orientation up to sign. -/
private theorem preserves_orientation_up_to_sign (φ : FillingDiffeomorph i j)
    {o : Orientation (filling i)} (ho : o.Regular) {p : Orientation (filling j)} (hp : p.Regular) :
    ∃ a : ℤˣ, (a • o).PreservesOrientation p φ := by
  have inv (x) : LocalInverseAt 1 φ φ.symm x :=
    ⟨smooth_of_diffeomorphism φ x, smooth_of_diffeomorphism φ.symm _,
      .of_forall φ.symm_apply_apply, .of_forall φ.apply_symm_apply⟩
  have bij := fun x ↦ (inv x).diff_bijective
  obtain ⟨a, ha⟩ := (hp.pull (smooth_of_diffeomorphism φ) bij).eq_smul ho
  exact ⟨a, ha ▸ p.preservesOrientation_pull bij⟩

/-- Pullback to a fixed representative injects its diffeomorphism class into the
two possible orientation signs. -/
private theorem finite_diffeomorphism_class (k : ℕ) :
    {j | Nonempty (FillingDiffeomorph k j)}.Finite := by
  obtain ⟨o, good, separate⟩ := injective_of_orientation_preserving_diffeomorphism
  let S := {j | Nonempty (FillingDiffeomorph k j)}
  let φ (j : S) : FillingDiffeomorph k j := Classical.choice j.prop
  choose a pos using fun j ↦ preserves_orientation_up_to_sign (φ j) (good _) (good _)
  suffices Function.Injective a from Finite.of_injective _ this
  intro i j he
  -- Same sign implies the composite is positive.
  apply Subtype.ext
  apply separate i j ((φ i).symm.trans (φ j))
  apply (pos j).comp _ (smooth_of_diffeomorphism (φ j)) (smooth_of_diffeomorphism (φ i).symm)
  rw [← he]
  exact (pos i).inverse (smooth_of_diffeomorphism (φ i)).smoothOn
    (smooth_of_diffeomorphism (φ i).symm).smoothOn uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
    (fun _ _ ↦ trivial) (fun _ _ ↦ (φ i).apply_symm_apply _)

/-- Subsequence avoiding a symmetric relation with finite fibers. -/
private theorem exists_subsequence_of_finite_fibers (R : ℕ → ℕ → Prop) (symm : ∀ {i j}, R i j → R j i)
    (fin : ∀ i, {j | R i j}.Finite) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧ ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  -- After each index, skip past its entire fiber.
  choose b last using fun k ↦ (fin k).bddAbove
  let f : ℕ → ℕ := Nat.rec 0 fun _ k ↦ max k (b k) + 1
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i ↦
    Nat.lt_succ_of_le (le_max_left (f i) _)
  have sep {i j} (h : i < j) (r : R (f i) (f j)) : False := by
    have past : max (f i) (b (f i)) < f j := mono.monotone (show i + 1 ≤ j from h)
    exact past.not_ge ((last _ r).trans (le_max_right ..))
  exact ⟨f, rfl, mono, fun _ _ ne r ↦
    ne.lt_or_gt.elim (fun h ↦ sep h r) (fun h ↦ sep h (symm r))⟩

/-- Infinitely many fillings distinct up to diffeomorphism
(no orientation restriction). -/
public theorem exists_pairwise_nondiffeomorphic_subsequence :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧
      ∀ i j, i ≠ j → ¬ Nonempty (filling (f i) ≃ₘ⟮𝓡 4, 𝓡 4⟯ filling (f j)) :=
  exists_subsequence_of_finite_fibers (fun i j ↦ Nonempty (FillingDiffeomorph i j))
    (fun ⟨φ⟩ ↦ ⟨φ.symm⟩) finite_diffeomorphism_class

end OAI.Yamabe
