module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Gamma
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge

/-!
# Gauge form of the glance square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}]

local notation "B" => Theme.Show.bill (P.yr.stage U) F m
local notation "W" => Theme.Show.bill (P.wide.stage U) F m

variable {M N : Heart}
    (f : (Theme.Show.bill (P.yr.stage U) F m).studio.Gauge F.cone .direct M)
    (g : (Theme.Show.bill (P.wide.stage U) F m).studio.Gauge F.cone .direct N)
    (φ : f.Y.metal.C ⟶ g.Y.metal.C)

def EyeSquare (h : P.Regular U r s) : Prop :=
  ∀ (p) (_ : P.Sampled U F m p) ow ob
    (x : f.Ready) (y : g.Ready)
    (a : f.ink.up ⋙ φ.h ≅ h.incl.inRoll ⋙ g.ink.up),
    ∃ e : (P.widen U .direct F m).h ⋙ g.atEye ⟨p,ow⟩ ≅ f.atEye ⟨p,ob⟩ ⋙ φ.h, ∀ i live,
      (g.atEye ⟨p,ow⟩).map ((P.resize U F m .direct).app i) ≫
          e.hom.app ((P.yr.plate U .direct F m).gen.obj i) ≫
          (φ.h.mapIso (x.step i ⟨p,ob⟩ live) ≪≫ a.app _).hom =
        (y.step i ⟨p,ow⟩ live).hom ≫ g.ink.up.map (h.raw (m := m) ((W).plate i p))

lemma EyeSquare.iso {f g φ} {h : P.Regular U r s}
    (u : EyeSquare (M := M) (N := N) (F := F) (m := m) f g φ h)
    (p) (hp : P.Sampled U F m p) ow ob
    (x : f.Ready) (y : g.Ready)
    (a : Nonempty (f.ink.up ⋙ φ.h ≅ h.incl.inRoll ⋙ g.ink.up)) :
    Nonempty ((P.widen U .direct F m).h ⋙ g.atEye ⟨p,ow⟩ ≅ f.atEye ⟨p,ob⟩ ⋙ φ.h) :=
  (u p hp ow ob x y a.some).nonempty

-- Avoid expensive defeq comparison through gauge projections.
set_option backward.isDefEq.lazyProjDelta false in
lemma eye_square [GammaWidthLaw] (h : P.Regular U r s) (k : P.Both U bt n F m)
    (i : f.ink.Good 1) (j : g.ink.Good 1)
    (d : φ.Shows f.Y.metal.price g.Y.metal.price r) :
    EyeSquare f g φ h := by
  intro p hp ow ob x y
  exact GammaWidthLaw.gamma h k p hp ow ob g.ink f.ink j i y.chart x.chart φ d

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
