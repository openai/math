module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceBasic
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Age clocks on slots

Definitions around the prefix aspect of a slot. Assuming `F.SlotLaw`,

* `F.age X`: score in [−1,0], the earlier the higher.
* `F.layer X d`: a table of depths (as fractions) on a static flag,
  cut at those depths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky}

namespace Shape

variable (X : Shape K)

/-- Prefix subslot (clip fraction to [0,1]). -/
def head (t : ℝ) : Shape K :=
  ⟨X.side, (min t 1).toNNReal • X.thick⟩

theorem thick_head (t : ℝ) (z : K.Z) :
    (X.head t).thick z = max (min t 1) 0 * X.thick z := rfl

theorem head_starts (t : ℝ) : (X.head t).Starts X :=
  .of_forall fun z => by
    rw [thick_head]
    exact mul_le_of_le_one_left (X.thick.nonneg_apply z)
      (max_le (min_le_right ..) zero_le_one)

end Shape

namespace Surface

variable {S : Static} (F : Surface K S)

/-- Early prefix cut at age `t` (fraction, clipped to [0,1]). -/
def early (X : Shape K) (t : ℝ) {A} : (F.slot X).Cut A :=
  F.into (X.head_starts t) ⊤

/-- Negative relative age on a slot: upper levels are precisely early prefixes. -/
def age (X : Shape K) {A} : (F.slot X).Flag A :=
  Classical.epsilon (fun T => ∀ t, Score.ge T.toScore t = F.early X (-t))

/-- Layer `d`: early prefix cut at fraction `d` (implicitly clipped). -/
def layer (X : Shape K) {A} (d : S.Flag A) : (F.slot X).Cut A :=
  (F.age X + (F.slot X).play d).ge 0

end Surface

end OAI.NumberTheory.Langlands.GaloisReciprocity
