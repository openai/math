module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Music
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Headset

/-! # Headsets give tours -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {H : Heart} {Z : DGCat.{0}} {c : Organ Z d H}
variable {o : Permit (x.machine m)}
variable {L : house x U F m ⟶ Z}
variable {a : Pole x U F m d s H}

abbrev Organ.scope (c : Organ Z d H) := Scanner.scan _ c.j

abbrev Standby (c : Organ Z d H)
    (L : house x U F m ⟶ Z) (a : Pole x U F m d s H) :=
  Headset c.i c.scope.read a L.h

-- Tour and Headset use definitionally identical peers + frames + calibration.
private abbrev tour (p : Standby c L a)
    (hx : Powered x U F m) (l : a.Lit) (sy : Sunny s)
    (o : Permit (x.machine m)) : Cache.Tour c.band L (a.flute o) where
  scales := l
  good := l.good c.good
  draw := p.draw
  peer := p.peer
  live v := (hx.radiates a.dial sy (a.coin c.i) (l.good c.good)).pos.live (v,0)

private abbrev stand (hx : Powered x U F m) (A : Cache.Tour c.band L (a.flute o)) :
    Standby c L a where
  cast := hx.cast
  peer := A.peer
  draw := A.draw

def Fit (A : Tour c.band L (a.flute o)) (p : Standby c L a) : Prop :=
  ∀ v t h, A.calib (v := v) t h = (p.pinAt v).calibrate t h

private lemma fit_stand (hx : Powered x U F m) (A : Tour c.band L (a.flute o)) :
    Fit A (stand hx A) :=
  fun _ _ _ => rfl

private lemma fit_tour (hx : Powered x U F m) (l : a.Lit) (sy : Sunny s)
    (p : Standby c L a) : Fit (tour p hx l sy o) p :=
  fit_stand hx _

lemma perform (hx : Powered x U F m) (l : a.Lit) (sy : Sunny s)
    (p : Standby c L a) :
    ∃ A : Tour c.band L (a.flute o), Fit A p :=
  ⟨_,fit_tour hx l sy p⟩

lemma rehearsed (hx : Powered x U F m) (A : Tour c.band L (a.flute o)) :
    ∃ p, Fit A p :=
  ⟨_,fit_stand hx _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
