module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fold
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BitInsertion
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldAmbient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action

/-!
# Consistent larger exposures
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Spinning

open StateBlocks
open scoped Kronecker

section
open AmbientSpace.BitInsertionLaws

variable [AmbientSpace.BitInsertionLaws] [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma first (j n : ℕ) (x : AmbientSpace A t (StateBlocks (n+1) × ι)) :
    x.fold j (n+1) = AmbientSpace.fold (j+1) n
      (AmbientSpace.insertBit j (x.reindex (wirePeel (peelFirst n)))) := by
  induction n with
  | zero =>
    have e : peelFirst 0 = peel 0 := Equiv.ext fun _ => Prod.ext rfl (Subsingleton.elim ..)
    rw [fold_peel, e, fold_zero, fold_zero]
  | succ n ih =>
    rw [fold_peel, ih, insertBit_reindex, insertBit_insertBit le_rfl]
    conv => rhs; rw [fold_peel, insertBit_reindex]
    simp only [reindex_comp]
    congr 4
    exact Equiv.ext fun _ => rfl

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma det_addBit {n : ℕ} (e : StateBlocks (n+1) ≃ Bool × StateBlocks n)
      (g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ) :
    (addBit e g).det = g.det ^ 2 := by
  simp only [addBit, Matrix.det_submatrix_equiv_self, Matrix.det_kronecker]
  simp

end

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]
variable [AmbientSpace.AmbientFacts] [CoreFacts] [ActionFacts]

-- As for actUnit in PrefixActions.holds, now for act (using the action API).
lemma holds_act {g : Matrix ι ι ℝ} (hg : |g.det| = 1) {p} (hp : BatchCode g p)
    {x : StateSpace A t ι} {f} (h : AmbientSpace.Holds f x.val) :
    AmbientSpace.Holds (fun n => run (p n) (f n)) (x.act g).val :=
  (AmbientSpace.holds_of_tendsto ((implement hg hp x).mono_left AmbientSpace.filt_le)).congr_dist
    (by simp only [dist_run]; exact (AmbientSpace.holds_rho (lives x)).zero h)

variable [FoldLaw]
omit [AmbientSpace.AmbientFacts] [CoreFacts] [ActionFacts] [DecidableEq ι] in
lemma holds_fold {n} (j) {x : StateSpace A t (StateBlocks n × ι)} {f} (h : AmbientSpace.Holds f x.val) :
    AmbientSpace.Holds (fun k => (radial k).fold j n (f k)) (x.fold j n).val := by
  rw [val_fold]; exact AmbientSpace.Blocks.holds_fold _ _ h

variable [CodeFacts]

lemma fold_repeated (j n) {g : Matrix ι ι ℝ} (hg : |g.det| = 1)
    (x : StateSpace A t (StateBlocks n × ι)) :
    (x.act ((1 : Matrix (StateBlocks n) (StateBlocks n) ℝ) ⊗ₖ g)).fold j n =
      (x.fold j n).act g := by
  let G := (1 : Matrix (StateBlocks n) (StateBlocks n) ℝ) ⊗ₖ g
  have u : |G.det| = 1 := by unfold G; rw [Matrix.det_kronecker]; simp [abs_pow, hg]
  let d (k : ℕ) : box (StateBlocks n × ι) k ≃ (StateBlocks n → box ι k) :=
    ((radial (ι := ι) k).byCopies n).toEquiv
  have b : BatchCode G (fun k =>
      (d k).trans ((Arena.repeated n (code g k)).trans (d k).symm)) := by
    obtain ⟨K,h⟩ := batch_code hg
    obtain ⟨L,l⟩ := CodeLaw.power ι (StateBlocks n) K
    exact ⟨L, fun k => l hg (h k)⟩
  have f := AmbientSpace.holds_rep x.val
  apply ext
  refine AmbientSpace.Holds.unique ?_ (holds_act hg (batch_code hg) (holds_fold j f))
  refine (holds_fold j (holds_act u b f)).congr (.of_forall fun k => ?_)
  erw [DigitBand.fold_eq, DigitBand.fold_eq, ← Arena.foldMany_run]
  rw [run_seq, run_seq]
  exact congrArg (A.foldMany j n) (run_inv' (X := A.S) (d k) _)

lemma spin_repeated (j n : ℕ) {g : Matrix ι ι ℝ} (h : |g.det| = 1) (x : StateSpace A t ι) :
    spin j n ((1 : Matrix (StateBlocks n) (StateBlocks n) ℝ) ⊗ₖ g) x = x.act g := by
  rw [spin, fold_repeated _ _ h, fold_spread]

variable [AmbientSpace.BitInsertionLaws] [TensorFacts]

-- Also for Poise.compare.
omit [AmbientSpace.AmbientFacts] [CoreFacts] [CodeFacts] in
lemma compare_joint (j n k) (e : StateBlocks (n+1) ≃ Bool × StateBlocks n)
    (a : ∀ y : AmbientSpace A t (StateBlocks (n+1) × ι),
      y.fold j (n+1) = AmbientSpace.fold k n (AmbientSpace.insertBit j (y.reindex (wirePeel e))))
    {g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ}
    (h : g.det ≠ 0)
    (rep : ∀ y : StateSpace A t (StateBlocks 1 × StateBlocks n × ι),
      (y.act ((1 : Matrix (StateBlocks 1) (StateBlocks 1) ℝ) ⊗ₖ g)).fold j 1 =
        (y.fold j 1).act g)
    (x : StateSpace A t ι) :
    spin j (n+1) (addBit e g) x = spin k n g x := by
  let r := (wirePeel (ι := ι) e).trans (single.prodCongr (.refl _))
  have s (y : StateSpace A t (StateBlocks (n+1) × ι)) :
      y.fold j (n+1) = fold k n (fold j 1 (y.reindex r)) := by
    apply ext
    rw [val_fold, a, AmbientSpace.insertBit, AmbientSpace.BitInsertionLaws.reindex_comp,
      val_fold, val_fold, val_reindex]
  have e' : Matrix.reindex r r (addBit e g) =
      (1 : Matrix (StateBlocks 1) (StateBlocks 1) ℝ) ⊗ₖ g := by
    ext z w
    let u := single.prodCongr (.refl (StateBlocks n × ι))
    let v := wirePeel (ι := ι) e
    let M := (1 : Matrix Bool Bool ℝ) ⊗ₖ g
    change M (v (v.symm (u.symm z))) (v (v.symm (u.symm w))) = _
    simp [M, u, Matrix.kroneckerMap_apply, Matrix.one_apply]

  have nz : (addBit e g).det ≠ 0 := by
    rw [det_addBit]
    exact pow_ne_zero _ h
  rw [← fold_spread j (n+1) x, spin, spread_fold, s, ← act_reindex nz, e',
    rep, s, spin, spread_fold]

lemma compare (j n k) (e : StateBlocks (n+1) ≃ Bool × StateBlocks n)
    (a : ∀ y : AmbientSpace A t (StateBlocks (n+1) × ι),
      y.fold j (n+1) = AmbientSpace.fold k n (AmbientSpace.insertBit j (y.reindex (wirePeel e))))
    {g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ}
    (h : |g.det| = 1) (x : StateSpace A t ι) :
    spin j (n+1) (addBit e g) x = spin k n g x := by
  exact compare_joint j n k e a (abs_ne_zero.mp (by rw [h]; norm_num)) (fold_repeated _ _ h) x

lemma spin_longer (j n : ℕ) {g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ}
      (h : |g.det| = 1) (x : StateSpace A t ι) :
    spin j (n+1) (addBit (StateBlocks.peel n) g) x = spin j n g x := by
  exact compare j n _ _ (AmbientSpace.BitInsertionLaws.fold_peel j n) h x

lemma spin_earlier (j n : ℕ) {g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ}
      (h : |g.det| = 1) (x : StateSpace A t ι) :
    spin j (n+1) (addBit (peelFirst n) g) x = spin (j+1) n g x := by
  exact compare j n _ _ (first j n) h x

end Spinning

theorem SpinLaw.of_prerequisites [AmbientSpace.AmbientFacts] [AmbientSpace.BitInsertionLaws] [CoreFacts] [TensorFacts]
  [FoldLaw] [CodeFacts] [ActionFacts] : SpinLaw where
  det_addBit := Spinning.det_addBit
  spin_longer := Spinning.spin_longer
  spin_earlier := Spinning.spin_earlier
  spin_repeated := Spinning.spin_repeated

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
