module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Road
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Tucked

/-!
# Unary territory

A province fixes the fee geometry for unary words. It covers some
quakes (`inside`) and provides **addresses** for their pairs in
a fixed orchard. On this geometry we can talk about widths,
horizontal increments and vertical fees independently of clocks,
layers, epochs, etc.

This file gives low-level definitions and compatibility with climates.
It contains no fiscal or physical hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Pillar Filter Supply
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

structure Province (l : S.Scope p) where
  O : Orchard S.clock.Pigment
  inside : l.Quake → Prop
  site (q : l.Quake) : q.Pair → O.S
  anchor : O.S

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y} {f : Face}

namespace Province

variable (P : Province l)

structure Honest : Prop where
  sound : P.O.Sound
  tucked : P.O.Tucked
  free : P.O.Free
  no_credit : ¬P.O.credit
  mix : P.O.native.Mixable
  dim : P.O.dim = S.clock.totalDim
  gross x : P.O.gross x = S.clock.lenRR 0 (S.clock.bleed x)
  wide {q} {x} : P.inside q → S.clock.Bold p q.shape.order x → P.O.wide x

def loc (j : ℕ) {v : Venue l y} {Z} (x : v.Pose Z) : P.O.S :=
  if h : j ∈ Z then P.site (v.quake j) (x.pair ⟨j,h⟩) else P.anchor

lemma loc_mem {j} {v : Venue l y} {Z} (x : v.Pose Z) (h : j ∈ Z) :
    P.loc j x = P.site (v.quake j) (x.pair ⟨j,h⟩) :=
  dite_eq_left h

def InZone (U : UFrame I) (j : ℕ) (T : I → Terrain l y) : Prop :=
  ∀ᶠ i in U.f, P.inside ((T i).venue.quake j)

namespace Honest

variable {P} (h : P.Honest) {j : ℕ}
include h

lemma harvest (t : Terrain l y) {A : Badges} (ha : A.slots = {j}) :
    P.O.gross (t.sched.pigment A) = t.sched.harvest A := by
  rw [h.gross, Schedule.harvest_eq ha, Schedule.yield_pigment]
  rfl

lemma nominal (t : Terrain l y) (f : Face) (x : f → ℝ) :
    P.O.gross (t.sched.paint f x) = S.clock.nominal 0 (fun i : f => t.colors i) x := by
  rw [h.gross, Schedule.paint, ClockData.bleed_tint]
  rfl

lemma pigment (m : Terrain.Legal f t) (d : P.InZone U j T)
    {A : Badges} (ha : A.face ⊆ f) (hs : A.slots = {j}) :
    P.O.wide (t.sched.pigment A) := by
  have strict : t.sched.Strict p (fun i => (y i).order) A :=
    fun _ hb => m.chamber _ (ha (Finset.mem_image_of_mem _ hb))
  obtain ⟨i, hi⟩ := d.exists
  exact h.wide hi (strict.bold hs)

lemma paint (m : Terrain.Legal f t) (d : P.InZone U j T)
    {x : f → ℝ} (hx : 0 < x) (hs : ∀ i, 0 < x i → i.val.1 = j) :
    P.O.wide (t.sched.paint f x) := by
  obtain ⟨k, hk⟩ := d.exists
  apply h.wide hk
  show S.clock.Bold p (y j).order _
  apply ClockData.bold_tint _ _ _ _ hx
  intro i hi
  rw [← hs i hi]
  exact m.chamber i i.property

end Honest
end Province

lemma Terrain.Climate.paint (m : Terrain.Climate U f T t) {x : f → ℝ} {z : I → f → ℝ}
    (hz : Tendsto z U.f (𝓝 x)) :
    Tendsto (fun i => (T i).sched.paint f (z i)) U.f (𝓝 (t.sched.paint f x)) := by
  simp only [Schedule.paint, ClockData.tint_apply]
  refine tendsto_finsetSum _ fun c _ => (tendsto_pi_nhds.mp hz c).smul ?_
  refine (((S.clock.continuous_ink (t.side c)).tendsto _).comp (m.colors c c.property)).congr' ?_
  filter_upwards [m.side c c.property] with i hi
  simp only [hi, Function.comp_apply]

lemma Terrain.Climate.pigment (m : Terrain.Climate U f T t)
    {A : Badges} (ha : A.face ⊆ f) :
    Tendsto (fun i => (T i).sched.pigment A) U.f (𝓝 (t.sched.pigment A)) := by
  simp only [← Schedule.paint_width _ ha]
  exact m.paint tendsto_const_nhds

end OAI.NumberTheory.Langlands.LatticeModifications
