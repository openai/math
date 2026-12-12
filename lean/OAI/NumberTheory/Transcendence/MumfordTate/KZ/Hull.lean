module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.PIRep
public import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-!
# A field-generation principle for PI oracles

If we have PI oracles on all finite tuples from some represented class
of numbers, the same is true for the field they generate.
We represent elements of the field abstractly: instead of giving a
field expression it suffices to give an algorithm to obtain the element
in any represented field equipped with the required generators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-- A representation on ℂ (e.g. KZ-period presentation) has PI oracles
if we can compute generators of the relation ideal for each finite tuple. -/
def oracles (atom : ℂ → ETask) : ETask :=
  ALL (ι : Type) [ERep ι] [Fintype ι] (x : ι → ℂ),
    finData ι ⟶ₑ (INPUT i, atom (x i)) ⟶ₑ PIOracle x

def ambientOps [ERep ℂ] := fieldOps ℂ ∧ₑ getE (algebraMap qbar ℂ)

namespace PIHull

abbrev TupleC := Σ k, Fin k → ℂ

def realize (atom : ℂ → ETask) (z : ℂ) (p : TupleC) : ETask :=
  getE p.1 ∧ₑ (INPUT i, atom (p.2 i)) ∧ₑ
    (ALL [ERep ℂ], ambientOps ⟶ₑ getE p.2 ⟶ₑ getE z)

def generated (atom : ℂ → ETask) (z : ℂ) : ETask :=
  SOME p, realize atom z p

@[implicit_reducible] def rep (atom : ℂ → ETask) : ERep ℂ := ⟨generated atom⟩

theorem atom : Can (ALL a z, a z ⟶ₑ generated a z) := by
  eff_intro' a z
  eff_use ⟨1, fun _ => z⟩
  unfold realize
  dsimp
  eff_split
  · eff
  eff_split
  · eff
  · eff_intro _ _ h
    eff_apply h 0
    eff

/-- Flatten finitely many calls to the hull into a single tuple. -/
theorem gather :
    Can (ALL (a : ℂ → ETask) (ι : Type) [ERep ι] [Fintype ι] (x : ι → ℂ),
      finData ι ⟶ₑ (INPUT i, generated a (x i)) ⟶ₑ
      SOME p : TupleC, getE p.1 ∧ₑ (INPUT i, a (p.2 i)) ∧ₑ
        (ALL [ERep ℂ], ambientOps ⟶ₑ getE p.2 ⟶ₑ getE x)) := by
  eff_intro' a ι x +_ +h
  eff_obtain f (hf) := can_choose ι (fun _ => TupleC) (fun i => realize a (x i))
  · eff
  · eff_apply h
  eff_obtain n e := can_equiv_fin (Σ i, Fin (f i).1)
  · eff
  eff_use ⟨n, fun j => (f (e j).1).2 (e j).2⟩
  dsimp
  eff_split
  · eff
  eff_split
  · eff_intro j
    eff_apply hf (e j).1 eff_snd eff_fst (e j).2 <;> eff
  · eff_intro inst _ uv i
    eff_apply hf i eff_snd eff_snd
    · eff
    · eff
    · eff_intro j
      eff_via (fun p => (f (e p).1).2 (e p).2) (e.symm ⟨i, j⟩)
      · eff_apply uv (e.symm ⟨i, j⟩)
        eff
      · dsimp; rw [e.apply_symm_apply]

theorem const :
    Can (ALL a z,
      (ALL [ERep ℂ], ambientOps ⟶ₑ getE z) ⟶ₑ generated a z) := by
  eff_intro' a z
  eff_use ⟨0, Fin.elim0⟩
  eff_split
  · dsimp; eff
  eff_split
  · eff_intro i
    eff_abort
    exact Fin.elim0 i
  · eff

theorem binary :
    Can (ALL a x y z,
      generated a x ⟶ₑ generated a y ⟶ₑ
      (ALL [ERep ℂ], ambientOps ⟶ₑ getE x ⟶ₑ getE y ⟶ₑ getE z) ⟶ₑ
      generated a z) := by
  eff_intro a x y z _ _ h
  eff_obtain p (hp) := gather a Bool (fun b => if b then x else y)
  · eff
  · eff_intro b
    eff_destruct! b with [] [] <;> simp <;> eff
  eff_use p
  eff_split
  · eff
  eff_split
  · eff_apply hp eff_snd eff_fst
  · eff_intro inst _ _
    eff_have f := hp eff_snd eff_snd
    · eff
    · eff
    eff_apply h
    · eff
    · eff_apply f true; eff
    · eff_apply f false; eff

private theorem binaryLift :
    Can (ALL (a : ℂ → ETask) (f : ℂ → ℂ → ℂ),
      (ALL [ERep ℂ], ambientOps ⟶ₑ getE f) ⟶ₑ
      letI := rep a; getE f) := by
  eff_intro a f _ (x, hx) (y, hy)
  eff_apply binary a x y (f x y)
  · eff_apply hx
  · eff_apply hy
  · eff

private theorem unaryLift :
    Can (ALL (a : ℂ → ETask) (f : ℂ → ℂ),
      (ALL [ERep ℂ], ambientOps ⟶ₑ getE f) ⟶ₑ
      letI := rep a; getE f) := by
  eff_intro a f _ (x, hx)
  eff_apply binary a x x (f x)
  · eff_apply hx
  · eff_apply hx
  · eff

theorem ops : Can (ALL a, letI := rep a; ambientOps) := by
  eff_intro a
  eff_split
  · eff_split
    · eff_split
      · eff_split
        · eff_split
          · eff_apply const a 0; eff
          · eff_apply binaryLift; eff
        · eff_split
          · eff_apply const a 1; eff
          · eff_apply binaryLift; eff
      · eff_apply unaryLift; eff
    · eff_apply unaryLift; eff
  · eff_intro z
    eff_apply const a (algebraMap qbar ℂ z)
    eff

private lemma coeff : Can (coeffData qbar) := by
  eff_use none
  · eff
  · rfl

theorem oracle [PIAPI] :
    Can (ALL a, ringOps qbar ⟶ₑ oracles a ⟶ₑ oracles (generated a)) := by
  eff_intro' a +_ +h ι x +_ +hx
  eff_obtain p (hp) := gather a ι x
  · eff
  · eff_apply hx
  let := piRep p.2
  eff_have o := h (Fin p.1) p.2
  · eff
  · eff_apply hp eff_snd eff_fst
  eff_have := PIAPI.setup _ p.2
  · eff
  · eff
  · eff_apply o
  eff_have hx' := hp eff_snd eff_snd
  · eff
  · eff
  unfold PIOracle
  eff_apply PIAPI.oracle _ p.2 _ x qbar
  · eff
  · eff_apply o
  · eff
  · eff_apply hx'
  · eff_apply coeff

end PIHull

/-- Any representation with PI oracles admits equality tests. -/
theorem oracles.eq [PIAPI] :
    Can (ALL (a : ℂ → ETask), oracles a ⟶ₑ ALL x y, a x ⟶ₑ a y ⟶ₑ getE (x = y)) := by
  eff_intro a h x y _ _
  let t := fun b : Bool => if b then x else y
  eff_apply PIAPI.eq Bool t x y
  · eff
  · eff_apply h Bool t
    · eff
    · eff_intro b
      eff_destruct! b with [] [] <;> simp [t] <;> eff
  · eff_apply PIAPI.coord Bool t true <;> eff
  · eff_apply PIAPI.coord Bool t false <;> eff

theorem oracles.reduce :
    Can (ALL (a b : ℂ → ETask), oracles b ⟶ₑ (ALL z, a z ⟶ₑ b z) ⟶ₑ oracles a) := by
  eff_intro' a b +h +f ι x +_ +hx
  eff_apply h ι x
  · eff
  · eff_intro i
    eff_apply f
    eff_apply hx i
    eff

end OAI.NumberTheory.Transcendence.Effective
