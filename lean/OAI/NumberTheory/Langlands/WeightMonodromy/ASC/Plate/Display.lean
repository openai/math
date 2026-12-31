module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Plate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Age
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Paste

/-!
# Display static arrays on plates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Plate

open GaloisReciprocity

variable {K : Sky} {S : Static} {A : Alphabet}
  (b : Plate) (F : Surface K S) (s : Side)

/-- Flag displaying a static array on the labels of a plate. -/
def display (f : K.G → S.Flag A) : (F.slot (b.X K s)).Flag A :=
  Classical.epsilon fun T => ∀ g,
    (F.res (b.col_mask s g)).flag T = (F.slot (b.col s g)).play (f g)

theorem flag_display [Finite K.G] (h : F.SlotLaw) (f : K.G → S.Flag A) (g : K.G) :
    (F.res (b.col_mask s g)).flag (b.display F s f) =
      (F.slot (b.col s g)).play (f g) := by
  let := Fintype.ofFinite K.G
  let split := h.split (b.partition K s)
  let D g := (F.slot (b.col s g)).play (f g)
  let p T := ∀ g : K.G, (F.res (b.col_mask s g)).flag T = D g
  have hp : ∃ T, p T := ⟨split.paste D, fun i => split.flag_paste D i⟩
  exact Classical.epsilon_spec hp g

/-- Wind the display with an age slope. -/
def wind (κ : ℝ) (f : K.G → S.Flag A) : (F.slot (b.X K s)).Flag A :=
  (F.age (b.X K s)).scale κ + b.display F s f

/-- Layer displaying a static array's depths. -/
def layer (f : K.G → S.Flag A) : (F.slot (b.X K s)).Cut A :=
  (b.wind F s 1 f).ge 0

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Plate
