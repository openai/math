module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
A watch with layout/staff assumptions. Carries recipes at the
single stack or joint stack (with optional static slot) into the Y payee scene.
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

inductive Gear (x : Years K S) (U : UFrame I) (m : S.Records) (Y : Face)
    | unary
    | pair {X Z} (estate : Estate x U m X Y Z) (d : Bool) {P w i l} (fixed : Wave x U m X P w i l)

namespace Gear
def watch : Gear x U m Y → Watch (x.machine m)
    | .unary => .full
    | .pair (P := P) (w := w) _ d _ => .pair d w P

def face : Gear x U m Y → Face
    | .unary => Y
    | .pair (Z := Z) _ _ _ => Z

def factor : Gear x U m Y → ℝ → ℝ
    | .unary => id
    | .pair (l := l) _ _ _ => (l * ·)

variable (k : Gear x U m Y) (g : Payee x U m Y) (a : g.Seed)

omit [Serre.Available] in
lemma grown {X Z} (e : Estate x U m X Y Z) {P w i l}
    (p : Wave x U m X P w i l) {v} (h : (yard x U m Y).Grown v) :
    (yard x U m Y).Grown (Cache.Freight.load P v) :=
  e.loaded p h

def load : g.Seed :=
  match k with
  | .unary => a
  | .pair e _ p => (⟨_, grown e p a.1.property⟩, a.2)

abbrev joint (q : g.Packet) := k.watch.box (g.plate a q).box
abbrev width (q : g.Packet) := k.watch.width (g.width a q)
abbrev mass (q : g.Packet) := k.factor (g.mass a q)
abbrev meal (q : g.Packet) := Cuisine.meal U g.p (k.joint g a q)
abbrev tape {q q' : g.Packet} (f : q ⟶ q') := k.watch.tape (g.testTape a f)

def route (q : g.Packet) : Mor (Cuisine.meal U g.p (g.plate (k.load g a) q).box) (k.meal g a q) :=
  match k with
  | .unary => aid _
  | .pair (P := P) _ d _ => mealMap U g.p (cube d P g.t.batch (g.grain a) q.val.box)

def link (q : g.Packet) : Mor (g.roll.obj (k.load g a) q) (k.meal g a q) :=
  g.seat _ q ≫ₐ k.route g a q

end Gear
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
