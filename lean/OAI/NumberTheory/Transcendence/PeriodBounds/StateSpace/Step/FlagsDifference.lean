module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionInteger
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor

/-!
# Difference shear on any two aligned bands

Triangularity as in Beta.LabelBlocks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

open DigitBand

variable {ι : Type}

def twice (B : DigitBand ι) := B.pull (Sum.elim id id)

variable [Digit]

def sep (B : DigitBand ι) : Labels (twice B) ≃+ Labels B × Labels B :=
  (twice B).divide

def subtractor (X : Type) [AddCommGroup X] : X × X ≃+ X × X where
  toEquiv := diffChart X
  map_add' _ _ := Prod.ext (add_sub_add_comm ..) rfl

def delta (B : DigitBand ι) : Labels (twice B) ≃+ Labels (twice B) :=
  (sep B).trans ((subtractor _).trans (sep B).symm)

lemma tri {B L H : DigitBand ι} (p : (twice B).Parts (twice L) (twice H)) :
    Triangular p.split p.split (delta B).symm (delta L).symm (delta H).symm := by
  refine p.good.triangular p.good (delta B).symm.toAddMonoidHom _ _ ?_ ?_
  · intro x
    funext k
    cases k with
    | inl i => exact map_add (Word.good_split (p (.inl i))).proj (x (.inl i)) (x (.inr i))
    | inr _ => rfl
  · intro x
    funext k
    cases k with
    | inl i => exact (map_add (Word.good_split (p (.inl i))).incl (x (.inl i)) (x (.inr i))).symm
    | inr _ => rfl

lemma crop_delta [Arena.Facts] {A : Arena} {C B : DigitBand ι}
    (h : twice C ≤ twice B)
    {x : A (Labels (twice B))} {l r : ℝ} (hx : Arena.Caps l r x) :
    crop h (run (delta B).toEquiv x) = run (delta C).toEquiv (crop h x) :=
  RoundTrip.crop_tri h (delta B).toEquiv (delta C).toEquiv (delta (B.low C.lo)).toEquiv
    (delta (B.high C.lo)).toEquiv
    (delta (B.high C.hi)).toEquiv
    (tri (B := B) (L := B.low C.lo) (H := B.high C.lo) ((twice B).cut (twice C).lo))
    (tri (B := B.high C.lo) (L := C) (H := B.high C.hi) (finish h)) hx

open Matrix

def diffMat (ι R : Type) [DecidableEq ι] [CommRing R] :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 1 (-1) 0 1

variable [Fintype ι] [DecidableEq ι]

omit [Digit] in
lemma diffDet (R : Type) [CommRing R] : (diffMat ι R).det = 1 := by simp [diffMat]

omit [Digit] in
lemma diffUnit : IsUnit (diffMat ι ℤ).det := by rw [diffDet]; exact isUnit_one

lemma aut (J : Region) :
    (J.aut (diffUnit (ι := ι))).toEquiv = (delta (J.all ι)).toEquiv := by
  let e := sep (J.all ι)
  apply Equiv.ext; intro x
  obtain ⟨⟨u,v⟩,rfl⟩ := e.symm.surjective x
  apply e.injective
  have h := J.divide_op (diffMat ι ℤ) u v
  refine h.trans ?_
  change (J.op 1 u + J.op (-1) v, J.op 0 u + J.op 1 v) =
    e (e.symm (diffChart _ (e (e.symm (u,v)))))
  have neg : J.op (-1) v = -v := by
    rw [Region.op_eq, Matrix.map_neg, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (Matrix.neg_mulVec (α := Word J) _ _).trans (congrArg Neg.neg (Matrix.one_mulVec _))
    exact map_neg _
  rw [Region.op_one, neg, Region.op_zero_matrix, zero_add, Region.op_one,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, diffChart_apply]
  exact Prod.ext (sub_eq_add_neg u v).symm rfl

def whirl {A : Arena} {t : Therm} (x y : StateSpace A t ι) : StateSpace A t (ι ⊕ ι) :=
  (x.tensor y).act (diffMat ι ℝ)

omit [Digit] in
lemma det_ne : (diffMat ι ℝ).det ≠ 0 := by rw [diffDet]; exact one_ne_zero

variable [AmbientSpace.AmbientFacts] [CoreFacts] [CodeFacts] [ActionFacts] [Arena.Facts]
variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma restrict_diff (x : StateSpace A t (ι ⊕ ι)) (B : DigitBand ι) :
    (x.act (diffMat ι ℝ)).restrict (twice B) =
      run (delta B).toEquiv (x.restrict (twice B)) := by
  have e : diffMat ι ℝ = (diffMat ι ℤ).map Int.cast := by
    ext (_|_) (_|_) <;> simp [diffMat, Matrix.one_apply]
  rw [e]
  apply RoundTrip.restrict_via diffUnit
  intro n h y hy
  rw [aut]
  exact crop_delta (B := radial n) h hy

variable [TensorFacts]

lemma restrict_whirl (x y : StateSpace A t ι) (B : DigitBand ι) :
    (whirl x y).restrict (twice B) =
      run ((diffChart _).trans (sep B).symm.toEquiv) (x.restrict B ⊠ y.restrict B) := by
  rw [whirl, restrict_diff, restrict_tensor]
  change run ((sep B).toEquiv ⨟ (diffChart _ ⨟ invG (sep B).toEquiv))
    (run (invG (sep B).toEquiv) (x.restrict B ⊠ y.restrict B)) = _
  rw [run_seq, run_inv']
  rfl

variable [AmbientSpace.GradeBaseFacts]

lemma readout (x y : StateSpace A t ι) (B : DigitBand ι) :
    let w := AmbientSpace.embed t ((whirl x y).restrict (twice B))
    w.gradeQ = AmbientSpace.embed t (Arena.lowOut (x.restrict B) (y.restrict B)) ∧
    w.gradeK = AmbientSpace.embed t (Arena.highOut (x.restrict B) (y.restrict B)) := by
  let f := diffChart (Labels B)
  let g := (sep B).toEquiv
  let p := f.trans g.symm
  have h q k : g (p (f.symm (q,k))) = (q,k) := by simp [p]
  dsimp only
  rw [AmbientSpace.gradeQ_embed, AmbientSpace.gradeK_embed, restrict_whirl]
  let a := x.restrict B ⊠ y.restrict B
  have l := (Arena.gradeQ_run f g p (.refl _) (.refl _) h a).trans (run_id _)
  have r := (Arena.gradeK_run f g p (.refl _) (.refl _) h a).trans (run_id _)
  exact ⟨congrArg (AmbientSpace.embed t) l, congrArg (AmbientSpace.embed t) r⟩

end Rotor

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
