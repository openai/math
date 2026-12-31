module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic
public import OAI.LinearAlgebra.Langlands.Complexif.Norm
import OAI.NumberTheory.Langlands.QuatStr.Rank

/-!
# Complex weights

In the cross coordinates we combine real and imaginary parts by
restricting to the positive eigenspace (`E` with its complex structure).
The combination retains all information on quaternionic operators.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open LinearAlgebra.Langlands

/-- Complex weights (we allow general real operators for convenience). -/
abbrev CWeight (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  (Fin n → ℂ) × (PairIdx n → E →L[ℝ] E)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Weight

/-- Quaternionic in cross coordinates. -/
@[expose] def Commutes (Q : QuatStr E) (w : Weight n E) : Prop :=
  ∀ p, Q.Commutes (w.2 p)

private def cast : Weight n E →L[ℝ] CWeight n E where
  toFun w := (fun i => (w.1 i : ℂ), w.2)
  map_add' := by intros; simp [← Pi.add_def]
  map_smul' := by
    intros
    refine Prod.ext ?_ rfl
    ext1
    simp [Complex.real_smul]
  cont := by fun_prop

/-- Restriction of a complexified weight. -/
def restr : Complexif (Weight n E) →L[ℂ] CWeight n E :=
  Complexif.liftL cast

lemma restr_fst (w : Complexif (Weight n E)) (i : Fin n) :
    (restr w).1 i = ⟨w.re.1 i, w.im.1 i⟩ := by
  rw [restr, Complexif.liftL_apply]
  change (w.re.1 i : ℂ) + Complex.I * (w.im.1 i : ℂ) = _
  apply Complex.ext <;> simp

lemma restr_snd (w : Complexif (Weight n E)) (p : PairIdx n) :
    (restr w).2 p = w.re.2 p + Complex.I • w.im.2 p := by
  rw [restr, Complexif.liftL_apply]
  rfl

lemma restr_inj (Q : QuatStr E) {w v : Complexif (Weight n E)}
    (hwr : Commutes Q w.re) (hwi : Commutes Q w.im)
    (hvr : Commutes Q v.re) (hvi : Commutes Q v.im)
    (h : restr w = restr v) : w = v := by
  have hf (i : Fin n) : w.re.1 i = v.re.1 i ∧ w.im.1 i = v.im.1 i := by
    have e : (restr w).1 i = (restr v).1 i := by rw [h]
    rw [restr_fst, restr_fst] at e
    exact ⟨congrArg Complex.re e, congrArg Complex.im e⟩
  have hs (p : PairIdx n) : w.re.2 p = v.re.2 p ∧ w.im.2 p = v.im.2 p :=
    QuatStr.plusI_inj (hwr p) (hwi p) (hvr p) (hvi p) (by rw [← restr_snd, ← restr_snd, h])
  exact Complexif.ext
    (Prod.ext (funext fun i => (hf i).1) (funext fun p => (hs p).1))
    (Prod.ext (funext fun i => (hf i).2) (funext fun p => (hs p).2))

end Weight

variable [CompleteSpace E] (Q : QuatStr E)

/-- Weight of a complexified tensor, in restricted coordinates. -/
@[expose]
def wtTC : Complexif (Tens n E) →L[ℂ] CWeight n E :=
  Weight.restr ∘L Complexif.mapL (wtT Q)

lemma wtTC_fst (t : Complexif (Tens n E)) (i : Fin n) :
    (wtTC Q t).1 i = ⟨(wtT Q t.re).1 i, (wtT Q t.im).1 i⟩ :=
  Weight.restr_fst _ _

lemma wtTC_snd (t : Complexif (Tens n E)) (p : PairIdx n) :
    (wtTC Q t).2 p = (wtT Q t.re).2 p + Complex.I • (wtT Q t.im).2 p :=
  Weight.restr_snd _ _

end OAI.NumberTheory.Langlands.HeckeLFunctions
