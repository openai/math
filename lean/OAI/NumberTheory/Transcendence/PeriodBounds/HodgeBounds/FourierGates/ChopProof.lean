module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Chop
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ArchimedeanSpecialization
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorMaps

/-!
# Orthogonal active cuts

Adapts `Schanuel.Window.Frame`, including its (private) reassociation
formula from Mathlib kronecker lemmas. Tail computation adapts from
`SurfaceEnergy.JetCost.Wide` leak naturality.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Matrix
open scoped Kronecker NNReal

variable {ι : Type} [OperatorBounds] {F : Pod ι}
variable {A B X Y : Safe F.C.mood}

namespace Chop
variable (op : Chop F A B)

private lemma exists_sends (x : Hall F.C (A ◇ X)) : ∃ y, op.sends x y := by
  cases op with
  | push M d e =>
    let m := (BoundedSurj.orth d e).kron_one X
    obtain ⟨z, hz⟩ := Zone.mem_range_toCell.mpr (x.cured.floats (x := x.toCell) m)
    exact ⟨z, by rw [sends,hz]; exact m.pushes x.toCell⟩
  | pull M d e =>
    let m := (BoundedInj.orth d.symm e).kron_one X
    obtain ⟨z,hz⟩ := Zone.mem_range_toCell.mpr (x.cured.buoys (y := x.toCell) m)
    exact ⟨z, by rw [sends,hz]; exact m.pulls x.toCell⟩

private lemma unique {x : Hall F.C (A ◇ X)} {y y' : Hall F.C (B ◇ X)}
    (h : op.sends x y) (k : op.sends x y') : y = y' := by
  apply Zone.isometry_toCell.injective
  cases op <;> rw [sends] at h k <;> exact h.unique k

private lemma dist_le {x x' : Hall F.C (A ◇ X)} {y y' : Hall F.C (B ◇ X)}
    (h : op.sends x y) (k : op.sends x' y') :
    dist y y' ≤ √(F.W.ratio A.bulk B.bulk) * dist x x' := by
  have e : F.W.ratio (A ◇ X).bulk (B ◇ X).bulk = F.W.ratio A.bulk B.bulk := by
    unfold Pace.ratio
    apply congrArg
    funext i
    change (A ◇ X).dim i / (B ◇ X).dim i = A.dim i / B.dim i
    rw [Frame.dim_prod, Frame.dim_prod, mul_div_mul_right _ _ (X.dim_pos i).ne']
  rw [← e, ← Zone.dist_toCell, ← Zone.dist_toCell (x := x)]
  cases op <;> rw [sends] at h k <;> exact h.dist_le k

omit [OperatorBounds] in
private lemma frame_mat (X Y : Safe F.C.mood) (M : Mats B.toFrame A) (i : ι) :
    (assocG : (B ◇ X) ◇ Y ⇝ _).mat i *
      (((M i ⊗ₖ 1) ⊗ₖ 1) * (assocG : (A ◇ X) ◇ Y ⇝ _).back i)
        = M i ⊗ₖ (1 : Matrix (X i × Y i) _ ℂ) := by
  rw [← one_kronecker_one (m := X i) (n := Y i), ← Matrix.kronecker_assoc,
    Equiv.reindex_pmat, Matrix.mul_assoc]

private lemma tensor {x : Hall F.C (A ◇ X)} {y : Hall F.C (B ◇ X)}
    (h : op.sends x y) (z : Hall F.C Y) :
    op.sends (run assocG (x ⊠ z)) (run assocG (y ⊠ z)) := by
  cases op <;> rw [sends] at h <;>
    rw [sends, Zone.toCell_run, Zone.toCell_run, Zone.toCell_pack, Zone.toCell_pack]
  case push M _ _ =>
    let g := (assocG : (A ◇ X) ◇ Y ⇝ _).toDoor
    refine ((((Cell.pushes_run g _).inverse g.backward).trans
      (h.pack_left z.toCell)).trans (Cell.pushes_run _ _)).congr ?_
    exact frame_mat X Y M
  case pull M _ _ =>
    let g := (assocG : (B ◇ X) ◇ Y ⇝ _).toDoor
    refine ((((Cell.pulls_run g _).inverse g.forward).trans
      (h.pack_left z.toCell)).trans (Cell.pulls_run _ _)).congr ?_
    exact frame_mat X Y M

omit [OperatorBounds] in
private lemma tail_mat (g : X ⇝ Y) (M : Mats B.toFrame A) (i : ι) :
    (idG ⨷ g : B ◇ X ⇝ _).mat i *
      ((M i ⊗ₖ 1) * (idG ⨷ g : A ◇ X ⇝ _).back i)
        = M i ⊗ₖ (1 : Matrix (Y i) _ ℂ) := by
  change (1 ⊗ₖ g.mat i) * ((M i ⊗ₖ 1) * (1 ⊗ₖ g.back i)) = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, g.forward]

private lemma side {x : Hall F.C (A ◇ X)} {y : Hall F.C (B ◇ X)}
    (h : op.sends x y) (f : X ⇝ Y) :
    op.sends (run (idG ⨷ f) x) (run (idG ⨷ f) y) := by
  cases op <;> rw [sends] at h <;> rw [sends, Zone.toCell_run, Zone.toCell_run]
  case push M _ _ =>
    let g := (idG ⨷ f : A ◇ X ⇝ _).toDoor
    refine ((((Cell.pushes_run g _).inverse g.backward).trans h).trans
      (Cell.pushes_run _ _)).congr ?_
    exact tail_mat f M
  case pull M _ _ =>
    let g := (idG ⨷ f : B ◇ X ⇝ _).toDoor
    refine ((((Cell.pulls_run g _).inverse g.forward).trans h).trans
      (Cell.pulls_run _ _)).congr ?_
    exact tail_mat f M

private def bend : BentMap F A B where
  fn x := (op.exists_sends x).choose
  rate := ⟨_, Real.sqrt_nonneg (F.W.ratio A.bulk B.bulk)⟩
  lip := LipschitzWith.of_dist_le_mul (fun x y => op.dist_le
    (op.exists_sends x).choose_spec (op.exists_sends y).choose_spec)
  pair x y := op.unique (op.exists_sends _).choose_spec
    (op.tensor (op.exists_sends x).choose_spec y)
  tail x f := op.unique (op.exists_sends _).choose_spec
    (op.side (op.exists_sends x).choose_spec f)

private lemma bend_sends (x : Hall F.C (A ◇ X)) :
    op.sends x (op.bend.fn x) :=
  (op.exists_sends x).choose_spec

variable [Stabilize.{1,1}] {c : Pitch F} {s : c.Stock}

private lemma fits : op.Fits (op.act (s := s) (X := X)) := by
  refine Classical.epsilon_spec ⟨op.bend.act, op.bend.continuous, fun t x y h => ?_⟩
  rw [op.bend.act_bends, op.unique (op.bend_sends x) h]

private lemma eq : op.act (s := s) (X := X) = op.bend.act := by
  funext x
  refine Pitch.Stock.induction (isClosed_eq op.fits.1 op.bend.continuous) ?_ x
  intro t z
  rw [op.fits.2 _ _ _ (op.bend_sends z), op.bend.act_bends]

private lemma laws : op.Laws where
  registry x := ⟨_, op.bend_sends x, fun _ h => op.unique h (op.bend_sends x)⟩
  tensor _ _ z h := op.tensor h z
  fits := op.fits
  solo x y h := by rw [op.eq, op.bend.act_solo, op.unique (op.bend_sends x) h]
  attach h _ _ x y := by rw [op.eq, op.eq, op.bend.act_attach]
  support T _ := by rw [op.eq]; exact op.bend.act_span T

end Chop

omit [OperatorBounds] in
public theorem cuts : Cuts :=
  fun op => op.laws

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
