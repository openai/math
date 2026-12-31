module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Pad
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.BasicEnergy
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps

/-!
# Finite depth-activation criterion

The last ingredient needed to pass from the single-cut pressure laws
to the full table law (`Pad`) is external additivity, on finite
scores only. Here we specify that ingredient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

open Tiles
variable {K : Sky} {S : Static} (F : Surface K S)

/-- Depth predicate for a table of scores (in units [0,1]). -/
def deep {L : Shape K} {A : Alphabet} (p : Pixel L) (x : p.pane → S.Flag A) :
    (F.slot L).Cut A :=
  (F.age L + p.paint F x).ge 0

/-- External additivity of normalized responses to finite tables. -/
def DepthAdd : Prop :=
  ∀ {L : Shape K}, L.Active → ∀ p : Pixel L, (∀ i, (p.shape i).Regular) →
    ∀ {A B C : Alphabet} {q : Port A C} {r : Port B C}, q.Apart r →
    ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → s+t ≤ 1 →
    ∀ (x : p.pane → S.Flag A) (y : p.pane → S.Flag B),
      (∀ i, (x i).InRange 0 s) → (∀ i, (y i).InRange 0 t) →
      (∀ i, (Set.range (x i).ge).Finite) → (∀ i, (Set.range (y i).ge).Finite) →
      F.resp (F.deep p (fun i => S.run q (x i) + S.run r (y i))) =
        F.board.run q (F.resp (F.deep p x)) + F.board.run r (F.resp (F.deep p y))

/-- The pad criterion (proved in DepthWidth). -/
def DepthAPI : Prop :=
  ∀ {K : Sky} {S : Static} (F : Surface K S), K.BasicEnergy → F.Sound → F.DepthAdd → F.Pad

theorem SlotLaw.proj_deep {F : Surface K S} (h : F.SlotLaw)
    {L : Shape K} (p : Pixel L) {A} (x : p.pane → S.Flag A) (i : p.pane) :
    (p.proj F i).cut (F.deep p x) = F.layer (p.shape i) (x i) := by
  rw [deep, ← Beam.ge_flag, p.proj_add h, p.proj_paint h]
  have e : (p.proj F i).flag (F.age L (A:=A)) = F.age (p.shape i) :=
    h.res_age _
  rw [e]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
