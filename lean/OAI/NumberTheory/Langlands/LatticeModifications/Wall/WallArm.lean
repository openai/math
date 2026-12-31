module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker
public import OAI.NumberTheory.Langlands.WallPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.High
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Show

/-!
# Ordnance capability interface

This is for positive widths without horizontal changes of chamber
and without charges. One also gets compatibility across screens.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Filter
variable {R : Roster} {S : Shape R}

namespace Ordnance

/-- The trivial model over a screen. -/
abbrev trivial (A : Ordnance S) (O : Layer S) : Model O A.T :=
  Stage.trivial (O.reframe A.T)

structure Armed (A : Ordnance S) : Prop where
  high : 1 ≤ A.floor
  policy : A.bunker.Policy
  width (X : A.Rig) {w} : S.ValidWidth w →
    X.farm.hrz w ∈ X.farm.special.gd.weak
  access (X : A.Rig) : ∃ d, VDivR.Eff d ∧
    ∀ ⦃w⦄, S.ValidWidth w → ∃ ε : ℝ, 0 < ε ∧
      X.farm.hrz w - ε • X.farm.cl d ∈ X.farm.special.gd.positive
  root (O : Layer S) : O.Valid →
    (A.trivial O).Nice ∧ (A.trivial O).Loose A.N

end Ordnance

class ArmAPI (R : Roster) : Prop where
  armed (S : Shape R) : ∀ᶠ A in S.ordHigh, A.Armed


namespace Ordnance

variable {A : Ordnance S}

lemma Rig.screen_le {X Y : A.Rig} (h : X ≤ Y) : X.screen ≤ Y.screen :=
  let ⟨a⟩ := h
  ⟨⟨a.map.layer,a.unit,a.reads⟩⟩

namespace Armed

variable (h : A.Armed)
include h

def basic (U : Screen A.D S) (hu : U.Valid) (hl : A.floor ≤ U.level) : A.Rig where
  O := U.toLayer
  r := U.reading
  M := A.trivial U.toLayer
  nice := (h.root _ hu).1
  loose := (h.root _ hu).2
  high := hl

lemma positive (X : A.Rig) : (1 : ℕ∞) ≤ X.O.level := by
  exact_mod_cast h.high.trans X.high

lemma pull_hrz {X Y : A.Rig} (a : X.Arrow Y) (w) :
    EPicR.pull a.transplant.map (X.farm.hrz w) = Y.farm.hrz w :=
  a.special.pull_hrz (h.positive X) w

lemma upper (X Y : A.Rig) : ∃ Z, X ≤ Z ∧ Y ≤ Z := by
  obtain ⟨Z,hx,hy⟩ := h.policy.upper X Y
  exact ⟨Z,bunker_below.mp hx,bunker_below.mp hy⟩

lemma upper_many {ι : Type*} [Finite ι] (v : ι → A.Rig) :
    ∃ Z, ∀ i, v i ≤ Z := by
  obtain ⟨Z,hz⟩ := h.policy.upper_many v
  exact ⟨Z,fun _ => bunker_below.mp (hz _)⟩

variable [ScreenAPI R]


lemma above_screen {U : Screen A.D S} (hu : U.Valid) (l) :
    ∃ X : A.Rig, U ≤ X.screen ∧ l ≤ X.O.level := by
  obtain ⟨V,hv,huv,hl⟩ := ScreenAPI.raise hu
    (le_max_left _ (max l A.floor))
  have lv : A.floor ≤ V.level := by rw [hl]; omega
  have lv' : l ≤ V.level := by rw [hl]; omega
  exact ⟨h.basic V hv lv,huv,lv'⟩

/-- A window at one badge, after increasing level. -/
lemma window (b : Badge S R.home) {U : Set A.D.D} (hu : U ∈ A.D.plaques.large) :
    ∃ X : A.Rig, X.screen.Exhibits b U := by
  obtain ⟨V,hv,hvu⟩ := ScreenAPI.exhibit b hu
  obtain ⟨X,hx,-⟩ := h.above_screen hv 0
  exact ⟨X,hvu.mono hx⟩

end Armed
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
