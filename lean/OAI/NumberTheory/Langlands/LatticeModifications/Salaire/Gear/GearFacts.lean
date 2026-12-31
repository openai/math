module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Gear
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeMeal
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Drain
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
Gear geometry and freight.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

open Cache.Freight

namespace Gear
variable (k : Gear x U m Y) (g : Payee x U m Y) (a : g.Seed)

omit [Serre.Available] in
lemma staffed (s : Staffed x U m Y) : Staffed x U m k.face := by
  cases k with
  | unary => exact s
  | pair e => exact e.total

lemma width_load (q : g.Packet) : g.width (k.load g a) q = g.width a q := by cases k <;> rfl
lemma fee_load (q : g.Packet) : g.fee (k.load g a) q = g.fee a q := by cases k <;> rfl

lemma live_load {a : g.Seed} {q} (p : g.live a q) : g.live (k.load g a) q := by
  simpa only [Payee.live, width_load, fee_load] using p

omit [Serre.Available] in
lemma pair_width {X Z} (e : Estate x U m X Y Z) (d) {P w i l} (p : Wave x U m X P w i l) (v) :
    (pair e d p).watch.width v = w + v := by
  cases d
  · rfl
  · exact add_comm _ _

theorem wave (s : Staffed x U m Y) {q} (h : Y.White (g.width a q)) :
    ∃ i, Wave x U m k.face (k.joint g a q) (k.width g a q) i (k.mass g a q) := by
  have p := g.wave s h
  cases k with
  | unary => exact ⟨_, p⟩
  | pair e d t =>
    unfold width
    rw [pair_width]
    exact ⟨_, e.merge d t p⟩

theorem route_iso (s : Staffed x U m Y) {q} (h : Y.White (g.width a q)) :
    (k.route g a q).IsIso := by
  cases k with
  | unary => exact .aid _
  | pair e d t =>
    exact cube_iso d g.p e.solo e.graft.slots t.stays (Wave.stays (g.wave s h))

theorem route_tape (s : Staffed x U m Y) {q q'} (h : Y.White (g.width a q)) (h' : Y.White (g.width a q')) (f : q ⟶ q') :
    k.route g a q ≫ₐ mealMap U g.p (k.tape g a f) =
      mealMap U g.p (g.testTape (k.load g a) f) ≫ₐ k.route g a q' := by
  obtain ⟨_, j⟩ := k.wave g a s h
  have jp := (k.staffed s).fits j
  have cp := s.fits (g.wave s (a := k.load g a) (q := q') (by rwa [width_load]))
  cases k with
  | unary =>
    change aid _ ≫ₐ _ = _ ≫ₐ aid _
    erw [Mor.aid_seq, Mor.seq_aid]
    rfl
  | @pair X Z e d P w i l t =>
    unfold route
    erw [meal_seq jp, meal_seq cp]
    exact congrArg _ (cube_x d ((g.E.program.rep f).tape g.v.mask) P g.t.batch (g.grain a))

variable {g} {vol rate} (c : g.Canopy vol rate)
include c
theorem link_mono {q} (h : g.live a q) : (k.link g a q).Monic :=
  (c.mono (k.live_load g h)).seq (k.route_iso g a c.year (c.head.bright h).1).monic

theorem link_tape {q q'} (h : g.live a q) (h' : g.live a q') (f : q ⟶ q') :
    k.link g a q ≫ₐ mealMap U g.p (k.tape g a f) =
      g.roll.map (k.load g a) f ≫ₐ k.link g a q' := by
  unfold link
  erw [Mor.seq_assoc, k.route_tape g a c.year (c.head.bright h).1 (c.head.bright h').1, ← Mor.seq_assoc]
  erw [← c.test (k.live_load g h) (k.live_load g h') f, Mor.seq_assoc]

end Gear
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
