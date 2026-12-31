module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Engine
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Sky.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Lanes
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Tills
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Plug

/-!
# Stands for universal powered screens
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Sky MeasureTheory
variable {o : Venue K} {f : Flight o} {A B : ℝ}

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V
local notation "P₁" => deck (P.outer I)
local notation "v₁" => high (v.outer V)

/-- Unpowered stand, including a choice of slit. -/
structure Stand (f : Flight o) (X : Estate C V P v K F) (B : ℝ) where
  hd : 0 < Fintype.card ι
  density : 0 < o.density X
  pos : 0 < B
  slit : e.zoom.Slit X.chart X.factor X.coeff o.z B f.y (f.b B)

variable {X Y Z : Estate C V P v K F}

namespace Stand

def ticket [TangentAPI.{u}] (f : Flight o) (hd : 0 < Fintype.card ι) (density : 0 < o.density X) (pos : 0 < B) :
    Stand f X B where
  hd := hd
  density := density
  pos := pos
  slit := ((TangentAPI.engine o.valid X.clear.toTidy X.clear.pays X.nonneg).slit X.clear
    (f.aim pos)).some

variable (x : Stand f X B)
include x

lemma price : 0 < X.coeff := (o.positive X).mp x.density

abbrev spectrum := x.slit.spec 0

lemma dome : Dome x.spectrum o B X.coeff where
  B_pos := x.pos
  pos := x.price
  μ := by simpa [spectrum, X.base] using x.slit.uniform 0


def print (_x : Stand f X B) (u : ι → ℝ) (p : ℝ) (i : T) : (P.outer I).Pic (v.outer V) (X.air.outer V) :=
  X.chart 0 (f.y i + e.η i • u) (f.b B i + e.η i * p)

lemma plane (u p) :
    x.spectrum.plane u p = Sky.rise P₀ v₀ (X.air.outer V) (x.print u p) :=
  (x.slit.test 0 u p).symm

lemma feasible (u) : ∀ᶠ i in W.f, f.y i + e.η i • u ∈ wing K :=
  ((f.wide x.pos).feasible u 0).mono fun _ h => o.valid.toWing h.1

end Stand

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]

abbrev Estate.Switch (X : Estate C V P v K F) := ((X.air.outer V).outer W).Watt

namespace Stand
variable (x : Stand f X B) (a : X.Switch)

abbrev lit := ((P₁).cord v₁ a).display x.spectrum

lemma shows : Dome (x.lit a) o B X.coeff where
  B_pos := x.pos
  pos := x.price
  μ := x.dome.μ

abbrev screen : Screen ι ((P₁).base v₁ a.target) := (x.shows a).screen

lemma mask (s) : (x.screen a).mask s = ((P₁).cord v₁ a).play (x.dome.screen.mask s) := rfl

lemma endpoints :
    Icc (x.screen a).lo (x.screen a).hi =
      Icc ((x.lit a).plane 0 0) ((x.lit a).plane 0 1) := by
  rw [← (x.shows a).lo, ← (x.shows a).hi]
  rfl

abbrev Cuts := Icc (x.screen a).lo (x.screen a).hi
end Stand

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

variable (a : X.Switch) (b : Y.Switch) (c : Z.Switch)
  (s : Aerial.Sends X.air Y.air Z.air)
  (j : a.gain.Feeds b.gain c.gain)

abbrev trio := (P₁).split v₁ (((s.outer V).outer W).watt a b c j)

variable {s} (hs : X.Couple Y Z s)
  (x : Stand f X A) (y : Stand f Y B) (z : Stand f Z (A+B))

include hs

lemma trio_beam (u p q) :
    (trio a b c s j).Test ((x.lit a).plane u p) ((y.lit b).plane u q)
      ((z.lit c).plane u (p+q)) := by
  apply depot_power P₁ v₁ ((s.outer V).outer W) a b c j
    (x := x.spectrum.plane u p) (y := y.spectrum.plane u q)
    (z := z.spectrum.plane u (p+q))
  rw [x.plane, y.plane, z.plane]
  apply rise_test
  filter_upwards [x.feasible u] with i hi
  simp only [Stand.print, f.b_add, Pi.add_apply, mul_add]
  rw [add_add_add_comm (f.b A i) (f.b B i)]
  exact hs.sees hi _ _

lemma trio_splits :
    Screen.Splits (x.screen a) (y.screen b) (z.screen c) (trio a b c s j).ram :=
  Lanes.splits (trio a b c s j).ram (trio_beam a b c j hs x y z)
    (fun _ _ _ h => Sound.test_closed _ _ _ _ h) (x.shows a) (y.shows b) (z.shows c)


end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
