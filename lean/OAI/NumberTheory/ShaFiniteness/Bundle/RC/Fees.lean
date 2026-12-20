module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-! Pole and action transfer. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
variable {A B : W.Bundle}

namespace Link
variable [W.Sound] (l : P.Link a A) (m : P.Link b B)

theorem fee (f : X ⟶ₕ Y) {k : ℝ} (h : a.pole b f ≤ₐ[2] G.ofReal k) :
    A.Fee B (l.cold.map m.cold f) k :=
  without_expected_type m.matchCoat.inv.comp_fee <|
    (P.fee₀ l.toSeed m.toSeed f h).comp_integral l.matchCoat.integral

theorem integral (f : X ⟶ₕ Y) (h : a.pole b f ≤ₐ[2] (0 : G.R)) :
    A.Integral B (l.cold.map m.cold f) :=
  l.fee m f <| by simpa

theorem sync (v : FinPlace K) {f g} (h : a.Spec b (std v.1) f g) :
    A.Sync B (l.cold.map m.cold f) v ((l.hot v).map (m.hot v) g) :=
  without_expected_type (m.matchCoat.symm.sync v).comp <|
    (P.sync₀ l.toSeed m.toSeed v h).comp (l.matchCoat.sync v)

end OAI.NumberTheory.ShaFiniteness.RCPortal.Link
