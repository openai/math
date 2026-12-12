module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.JointHits
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Chop

/-!
# One step or many?

Factor a step into its scalar steps.
Using the method of Schanuel.Circuit.Bundle, cf. also
Schanuel.Register (similar rules at mesoscopic level).

For packed experiments (*Arithmetic estimates* §H/§K):
external step = packed external steps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit BundleLabels

variable [Digit] (A : Arena) (t : Therm)

def noteStep (K : Region) (c : ℤ) : A (Word K) :=
  run (Word.split (K.cut c)).symm (A.anchor _ t.l ⊠ A.anchor _ t.u)

lemma steps_eq {ι : Type} [Finite ι] (B : DigitBand ι) (c : ι → ℤ) :
    B.steps A t c = packPi (fun i => noteStep A t (B i) (c i)) := by
  cases nonempty_fintype ι
  apply label_injective
  rw [DigitBand.steps, DigitBand.Parts.splice, A.anchor_pi, A.anchor_pi,
    label_run, label_pack, label_packPi, label_packPi, label_packPi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [noteStep, label_run, label_pack]; rfl

/-- Return type expressed as raw columns (rather than Labels)
for use with flat packs etc. -/
def podium (I : Type) [Finite I] (K : Region) (c : ℤ) : A (I → Word K) :=
  (K.all I).step A t c

lemma podium_eq (I : Type) [Finite I] (K : Region) (c : ℤ) :
    podium A t I K c = packPi (fun _ => noteStep A t K c) :=
  steps_eq A t (K.all I) _

lemma podium_chop (I : Type) [Finite I] (K : Region) (c : ℤ) :
    podium A t I K c =
      run (K.chop I c).symm (A.anchor _ t.l ⊠ A.anchor _ t.u) := rfl

namespace ArithmeticLayout

variable {ι : Type} {I : ι → Type} {X Y C : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup C] {K : Region} [Finite ι] [∀ i, Finite (I i)]
    (e : ArithmeticLayout (fun i => I i × Bool → Word K) X Y C)

lemma echo_step (c : ℤ) :
    e.echo (fun i => podium A t (I i × Bool) K c) =
      run e.flat.symm.toEquiv (podium A t (Sigma I × Bool) K c) := by
  cases nonempty_fintype ι
  let := fun i => Fintype.ofFinite (I i)
  apply label_injective
  simp only [podium_eq, echo, label_run, label_packPi,
    Fintype.prod_prod_type, Fintype.prod_sigma]
  rfl

lemma echo_step_chop (c : ℤ) :
    e.echo (fun i => podium A t (I i × Bool) K c) =
      run (e.flat.toEquiv.trans (K.chop _ c)).symm
        (A.anchor _ t.l ⊠ A.anchor _ t.u) := by
  rw [echo_step, podium_chop, ← run_seq]
  rfl

end ArithmeticLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
