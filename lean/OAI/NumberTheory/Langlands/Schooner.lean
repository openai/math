module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ship
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Cabin
import OAI.NumberTheory.Langlands.Reservoir.Turn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.CabinFit
import OAI.NumberTheory.Langlands.Reservoir.LaunchCutter
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays.Shanty
import OAI.NumberTheory.Langlands.GimbalCue

/-! Vertical years supply JP cabins, given cost control and compatibility with the charge. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac Real
open LatticeModifications PIT DG Filter Topology
variable {I D : Type} [AddCommGroup D] (A : Cloud) [QLinear A.C]
  {b : (A.river I).Boat} {H : Hedge b.M} {eff : D → Prop} {v : Skiff I D}
variable {E : DGCat.{0}} [Stable E] [Serre.Available.{0}] [Brew] [Db.Law]
  {y : (H.grove.seeds eff).Rep E.Obj}
  {w : Width} {Q : Price E.triCat} {K : ℝ}

private lemma board (x : v.Trim H) (k : H.Oar) (s : Sails w y)
    (r : Rivet y) (d : Breakwater (C := E.triCat) y w)
    (i : Island y Q (x.base eff))
    (tiny : Q.Icc (-1/8) (1/8) (y.obj (x.base eff)))
    (hc : turnRe 0 (Q.Z (y.obj (x.base eff))) ≤ Real.cos (π * (1/8)) * K) :
    Nonempty (Cutter (C := E.triCat) A x k y w Q K) := by
  have h : ∀ᶠ t in 𝓝 (-1/2 : ℝ), Q.Ioc t (t+1) (y.obj (x.base eff)) := by
    filter_upwards [Ioo_mem_nhds
      (show (-3/4:ℝ) < -1/2 by norm_num)
      (show (-1/2:ℝ) < -1/8 by norm_num)] with t ht
    exact ⟨tiny.1 ht.2, Q.low_mono tiny.2 (by linarith [ht.1])⟩
  let f := s.flood r k _ d i _ h
  have j (X) : Q.Icc (-1/8) (1/8) (y.obj (Hedge.loaded (x.base eff) X)) :=
    ⟨fun t ht => i.high X (tiny.1 ht), i.low X tiny.2⟩
  exact ⟨cutter (C := E.triCat) A x k y (astern x r k s f j hc)⟩


end OAI.NumberTheory.Langlands.Reservoir

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears

section
open scoped Water
open Years Supply PIT Reservoir DG _root_.CategoryTheory
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
  [∀ i, QLinear (A i).C]
variable {x : CloudYears K S A} {U : UFrame I} {F : Face} {m : S.Records}
namespace Ship
open Widen River
variable (h : x.Ship U F m) (w : Width)
local notation "D" => x.dock U F m
include h

lemma gimbal {v : Skiff I Idle} (u : v.Trim (x.shore U F m))
    (k : (x.shore U F m).Oar) :
    Nonempty (u.Gimbal k.clear (D w).gen (fun a => ((h.actor w).actor a).h)) := by
  obtain ⟨_, p, j⟩ := ((h.sweet w).lights .direct).plays
  obtain ⟨_, v⟩ := (h.sweet w).production
  exact ⟨(p.waltz v.valid.tail).gimbal j (h.flotilla w).rivet u⟩

end Ship
end

namespace Ship
open scoped Water Real
open Years Supply PIT Reservoir DG ArithmeticShtukas.Double

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  (A : Cloud) [QLinear A.C] {x : CloudYears K S (fun _ => A)}
  {U : UFrame I} {F : Face} {m : S.Records}
  (h : x.Ship U F m) (w : Width)
  {v : Skiff I Idle} (u : v.Trim (x.shore U F m))
  (k : (x.shore U F m).Oar) {z} (hz : z ∈ F.cone.tube)

include h hz

local notation "D" => x.dock U F m w
set_option quotPrecheck false in
local notation "Q" => (x.port U F m w).P.price z
local notation "B" => u.base (fun _ => True)

lemma cabin {c : ℝ} {p}
    (tiny : (Q).Icc (-1/8) (1/8) ((D).gen.obj B))
    (hc : turnRe 0 ((Q).Z ((D).gen.obj B)) ≤ Real.cos (π * (1/8)) * c)
    (jp : ∀ X : A.N, (Q).JPActs p ((h.actor w).actor (A.moored U X)).h (A.W.rank X)) :
    ∃ d : Cabin A u k (D).gen w, d.toFrame.Sound Q p c := by
  have f := h.flotilla w
  obtain ⟨d⟩ := board A u k f.sails f.rivet f.breakwater
    (f.deck.some.island (f.bay.sea hz).factor _) tiny hc
  obtain ⟨g⟩ := h.gimbal w u k
  exact cabin_exists d g jp

end Ship
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
