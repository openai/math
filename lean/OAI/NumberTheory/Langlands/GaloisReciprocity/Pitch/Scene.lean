module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Paste
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin

/-!
# Scenes

P8 shared pitch geometry: drawing and acting by static data varying pane-by-pane in
a split screen. For stages (pointed scenes with potential fresh factors), common
quantities of interest are costs (negative pairing) and motions (dist under gate).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

/-- A screen equipped with pane decomposition data, used with a proof of Sound.
Pane index is typically a location label. There can be empty panes. -/
structure Scene (S : Static) (ι : Type) extends Screen S where
  pane : ι → Screen S
  res (i) : Beam toScreen (pane i)
  wt : ι → ℝ

variable {S : Static} {ι : Type} [Fintype ι] {A B : Alphabet}

namespace Scene

variable (X : Scene S ι)

/-- Pane decomposition is a weighted direct product. -/
abbrev Sound := Split X.toScreen X.pane X.res X.wt

open Classical in
/-- Assemble flags, junk if not sound. -/
def paste (F : ∀ i, (X.pane i).Flag A) : X.Flag A :=
  if h : X.Sound then h.paste F else 0

/-- Draw varying static flags. -/
def draw (D : ι → S.Flag A) : X.Flag A :=
  X.paste fun i => (X.pane i).play (D i)

/-- Transport by pane-varying ports. -/
def route (f : ι → Port A B) (F : X.Flag A) : X.Flag B :=
  X.paste fun i => (X.pane i).run (f i) ((X.res i).flag F)

/-- Transport by pane-varying gates. -/
def act (g : ι → A.Gate B) : X.Flag A → X.Flag B := X.route fun i => (g i).port

namespace Sound

variable {X} (h : X.Sound)
include h

theorem res_paste (F : ∀ i, (X.pane i).Flag A) (i) :
    (X.res i).flag (X.paste F) = F i := by
  rw [Scene.paste, dite_eq_left h, Split.flag_paste]

theorem res_draw (D : ι → S.Flag A) (i) :
    (X.res i).flag (X.draw D) = (X.pane i).play (D i) := h.res_paste _ i

theorem res_route (f : ι → Port A B) (F : X.Flag A) (i) :
    (X.res i).flag (X.route f F) = (X.pane i).run (f i) ((X.res i).flag F) := h.res_paste _ i

theorem res_act (g : ι → A.Gate B) (F : X.Flag A) (i) :
    (X.res i).flag (X.act g F) = (X.pane i).run (g i).port ((X.res i).flag F) := h.res_route _ F i

end Sound
end Scene

/-- Pointed scene. Often the point itself results from adjoining earlier factors. -/
structure Stage (S : Static) (ι : Type) (A : Alphabet) extends Scene S ι where
  point : toScene.Flag A

namespace Stage

variable (T : Stage S ι A)

def base (D : S.Flag B) : T.Flag (A.prod B) :=
  T.adjoin T.point D

/-- Negative pairing after adjoining a fresh factor. -/
def cost (D : S.Flag B) (F : ι → S.Flag (A.prod B)) : ℝ :=
  -(T.base D).pair (T.draw F)

/-- Displacement after adjoining a fresh factor. -/
def motion (D : S.Flag B) (g : ι → (A.prod B).Gate (A.prod B)) : ℝ :=
  dist (T.base D) (T.act g (T.base D))

end Stage

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
