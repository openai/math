module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Bridge.Frost
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox

/-!
# Assembly of peak reading laws
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} {e : Season f F} {X : D.PeakBody f}

open Deck Lake

lemma ready (C : Scene S F) : BoxReady C := fun _ => Tags.ofTag_boxOK ..


class Headwind (R : Roster) : Prop extends PlateauAPI R, LyricFlat R where
  chart : ChartedAPI R.k
  meadow (S : Shape R) : Charted (R.meadow S.Rung)
  vista (S : Shape R) : VistaAPI S
  rock (S : Shape R) : RockAPI S
  button : ButtonAPI

attribute [local instance] Headwind.vista Headwind.rock

def launch [Headwind R] (k : X.P.Shake D.N) : Bridge X :=
  letI := Headwind.chart (R:=R)
  bridge k (calm _ (Headwind.meadow S))

def launchPeak [Headwind R] (X : D.PeakBody f) : Bridge X :=
  launch (Classical.choice X.sound.shake)

open Duo
open scoped OnPeak

lemma via (h : e.Active D.T D.N) {x y} (p : e.Fits x y) :
    ∃ a : Cradle e, mate a.site false = x ∧ mate a.site true = y := by
  obtain ⟨a,eq⟩ := exists_cradle h (ready _) (b:=twice x y) p
  exact ⟨a,by rw [eq]; exact ⟨rfl,rfl⟩⟩

lemma ventLaw [∀ R, Headwind R] : VentLaw where
  survey hx _ h := by
    cases hx with | ofPeak X => exact (launchPeak X).stationary h (ready _)
  recedes hx _ h _ hb _ _ hu hn d := by
    cases hx with | ofPeak X => exact (launchPeak X).perch.radial d h (ready _) hb.le hu hn
  view {R} _ _ _ _ _ _ _ hx _ h x _ hs vg a j d := by
    cases hx with
    | ofPeak X =>
      exact booklet (Headwind.button R) h ((launchPeak X).readflat h a j d) x hs vg

  excellent X := OnPeak.Roof.ofPeak X
  touch X _ _ h d _ _ p := by
    obtain ⟨a,rfl,rfl⟩ := via h p
    exact (launchPeak X).perch.touch h d a
  read_arrow i _ _ h d _ _ p m := by
    obtain ⟨a,rfl,rfl⟩ := via h p
    exact (launchPeak _).perch.read_arrow h d (launchPeak _).perch i a m
  read_dock i _ _ h d _ _ p m := by
    obtain ⟨a,rfl,rfl⟩ := via h p
    exact (launchPeak _).perch.read_dock h d i a m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
