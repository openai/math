module

public import OAI.NumberTheory.Langlands.RateJoin
public import OAI.NumberTheory.Langlands.KitFun.Powers

/-!
# Refinement gates

For `RateCopies k a w` (i.e. `w = k*a`) we give the identification
`R w A ≃ R a (A^k)` required by Paper 1 (`realization:physical-states`),
*including* coherence under iterated refinement.

As in `realization:registers` we use the lexicographic order coming from
grouping consecutive repetitions: `(A^k)^m` in `m` blocks of size `k`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab

variable {K : LabelKit} {A B : Lab finiteKit} {k m : ℕ}

abbrev slotCopies (k : ℕ) : KitFun finiteKit finiteKit := KitFun.power (Fin k)

namespace slotCopies

def one (A : Lab finiteKit) : Gate A (slotCopies 1 A) where
  toEquiv := {
    toFun x _ := x
    invFun f := f 0
    left_inv _ := rfl
    right_inv _ := funext (Fin.forall_fin_one.mpr rfl) }
  isMap' := trivial

def cons (k : ℕ) (A : Lab finiteKit) : Gate (A.prod (slotCopies k A)) (slotCopies (k+1) A) where
  toEquiv := Fin.consEquiv (fun _ => A)
  isMap' := trivial

def nest (m k : ℕ) (A : Lab finiteKit) :
    Gate (slotCopies (m*k) A) (slotCopies m (slotCopies k A)) where
  toEquiv := (finProdFinEquiv.symm.arrowCongr (.refl _)).trans (Equiv.curry _ _ _)
  isMap' := trivial

end slotCopies

namespace RateAtlas

variable (R : RateAtlas K) {a b w : PosReal}

/-- Characterization of the unpacking isomorphism by all its readings. -/
def Splits (h : RateCopies k a w) (A)
    (f : Gate (R w A) (R a (slotCopies k A))) : Prop :=
  ∀ x t i, (R a).read t (f x) i = (R a).read t (R.pick h i A x)

lemma splits_one (a) (A) :
    R.Splits (.refl a) A ((R a).gate (slotCopies.one A)) := by
  intro x t i
  rw [KitFun.read_gate, pick_one']
  rfl

lemma splits_step (h : RateCopies k a b) (g : a+b=w) (A) {f} (hf : R.Splits h A f) :
    R.Splits (h.step g) A <|
      (R.join g A).symm.trans <|
      ((Gate.refl _).prod f).trans <|
      ((R a).mul _ _).trans <|
      (R a).gate (slotCopies.cons k A) := by
  intro x t i
  obtain ⟨x, rfl⟩ := (R.join g A).surjective x
  change (R a).read t ((R a).gate (slotCopies.cons k A) ((R a).mul _ _
    (((R.join g A).symm (R.join g A x)).1, f ((R.join g A).symm (R.join g A x)).2))) i = _
  rw [KitFun.read_gate, KitFun.read_mul, Gate.symm_apply_apply]
  cases i using Fin.cases with
  | zero => rw [pick_zero R h g]; rfl
  | succ i =>
    rw [pick_succ R h g]
    exact hf x.2 t i

lemma exists_splits (h : RateCopies k a w) (A) : ∃ f, R.Splits h A f := by
  induction h with
  | one => exact ⟨_, R.splits_one _ _⟩
  | step h g ih => exact ⟨_, R.splits_step h g A ih.choose_spec⟩

/-- Refinement gate for `k` copies. -/
def unpack (h : RateCopies k a w) (A) : Gate (R w A) (R a (slotCopies k A)) :=
  (R.exists_splits h A).choose

lemma splits_unpack (h : RateCopies k a w) (A) :
    R.Splits h A (R.unpack h A) :=
  (R.exists_splits h A).choose_spec

lemma read_unpack (h : RateCopies k a w) (A x t i) :
    (R a).read t (R.unpack h A x) i = (R a).read t (R.pick h i A x) :=
  R.splits_unpack h A x t i

lemma project_unpack (h : RateCopies k a w) (A x i) :
    (R a).map (show Map (slotCopies k A) A from ⟨fun x => x i, trivial⟩)
      (R.unpack h A x) = R.pick h i A x := by
  apply (R a).read_ext
  intro t
  rw [KitFun.read_map]
  exact R.read_unpack h A x t i

lemma unpack_eq (h : RateCopies k a w) (A) {f} (hf : R.Splits h A f) :
    R.unpack h A = f :=
  Gate.ext fun x => (R a).read_ext fun t => funext fun i =>
    (R.read_unpack h A x t i).trans (hf x t i).symm

lemma unpack_one (a) (A) :
    R.unpack (.refl a) A = (R a).gate (slotCopies.one A) :=
  R.unpack_eq _ _ (R.splits_one a A)

lemma unpack_step (h : RateCopies k a b) (g : a+b=w) (A) :
    R.unpack (h.step g) A =
      (R.join g A).symm.trans (
      ((Gate.refl _).prod (R.unpack h A)).trans (
      ((R a).mul _ _).trans (
      (R a).gate (slotCopies.cons k A)))) :=
  R.unpack_eq _ _ (R.splits_step h g A (R.splits_unpack h A))

lemma unpack_map (h : RateCopies k a w) (f : Map A B) (x) :
    R.unpack h B ((R w).map f x) =
      (R a).map ((slotCopies k).map f) (R.unpack h A x) := by
  refine (R a).read_ext fun t => funext fun i => ?_
  rw [read_unpack, pick_map, KitFun.read_map, KitFun.read_map]
  exact congrArg f (R.read_unpack h A x t i).symm

lemma unpack_gate (h : RateCopies k a w) (e : Gate A B) :
    ((R w).gate e).trans (R.unpack h B) =
      (R.unpack h A).trans ((R a).gate ((slotCopies k).gate e)) :=
  Gate.ext (R.unpack_map h e.toMap)

lemma unpack_mul (h : RateCopies k a w) (A B) :
    ((R w).mul A B).trans (R.unpack h (A.prod B)) =
      ((R.unpack h A).prod (R.unpack h B)).trans (
      ((R a).mul _ _).trans (
      (R a).gate ((slotCopies k).mul A B))) := by
  refine Gate.ext fun x => (R a).read_ext fun t => funext fun i => ?_
  simp only [Gate.trans_apply, Gate.prod_apply, KitFun.read_gate, KitFun.read_mul,
    read_unpack, pick_mul]
  exact Prod.ext (R.read_unpack h A x.1 t i).symm (R.read_unpack h B x.2 t i).symm

lemma unpack_unit (h : RateCopies k a w) :
    (R w).unit.trans (R.unpack h finiteKit.unit) =
      (R a).unit.trans ((R a).gate (slotCopies k).unit) :=
  Gate.ext fun _ => (R a).read_ext fun _ => funext fun _ => rfl

/-- Coherence of successive refinements. -/
lemma unpack_trans (h : RateCopies m a b) (g : RateCopies k b w) (A) :
    (R.unpack g A).trans (R.unpack h (slotCopies k A)) =
      (R.unpack (h.trans g) A).trans ((R a).gate (slotCopies.nest m k A)) := by
  refine Gate.ext fun x => (R a).read_ext fun t => funext fun j => funext fun i => ?_
  simp only [Gate.trans_apply, read_unpack, KitFun.read_gate]
  let proj : Map (slotCopies k A) A := ⟨fun x => x i, trivial⟩
  change proj ((R a).read t _) = (R a).read t (R.unpack (h.trans g) A x)
    (finProdFinEquiv (j,i))
  rw [read_unpack, ← KitFun.read_map, ← pick_map, R.project_unpack, pick_pick]

end RateAtlas
end OAI.NumberTheory.Langlands
