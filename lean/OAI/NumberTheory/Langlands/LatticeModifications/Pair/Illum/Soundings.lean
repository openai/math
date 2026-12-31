module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pot
import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BarePlan.BareUse

/-!
# Royalties at the static camera
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {F G H : Face}
  {O : Objective (f.years I) U F m} {P : Objective (f.years I) U G m}
  {g : Focus O} {h : Focus P} {a : O.Scope} {b : P.Scope}
  {x : Cashier g} {y : Cashier h}
  {wide : Qty → Prop} {l : Bay F} {r : Bay G}

variable (av : Avenue H wide l r) (lx : x.Ready) (ry : y.Ready)

section
include av lx ry

lemma qualifies (u : a.Open)
    (ok : ∀ (i : a.Eye) (j : b.Eye), wide (i.w+j.w))
    (j : b.Eye) : r.Wide j.w := by
  obtain ⟨i⟩ := lx.movie.toPerspective.eye u
  simpa only [add_comm i.w, av.symm.sum_proj (ry.eye j).supports (lx.eye i).supports]
    using av.symm.project (ok i j)

lemma aims (v : b.Open) {fee : a.Eye → ℚ} {k}
    (ok : ∀ (i : a.Eye) (j : b.Eye), Aim wide l k (i.w+j.w) (fee i))
    (i : a.Eye) : Aim l.Wide l k i.w (fee i) := by
  obtain ⟨j⟩ := ry.movie.toPerspective.eye v
  simpa only [av.sum_proj (lx.eye i).supports (ry.eye j).supports]
    using (ok i j).project av

end

variable {p : (f.years I).Buttons} {s} (re : Primed U p s F m)
  (pr : Primed U p s G m) (gr : F.Graft G H)
  {Z : Type} [GeneralizedBooleanAlgebra Z] {k : Recipe U (f.lamp m) Z}

include re pr gr

include av ry in
lemma investigate {sw} (plan : BarePlan.Side m H wide k F r sw)
    (last : BarePlan.Lasts m H wide k F) (dir)
    (j : b.Eye) (ok : r.Wide j.w) :
    BarePlan.Reads m wide k F (.pair dir j.w (h.rootSlate j).box)
      ((f.years I).scenery.stamp m F) :=
  plan.reads (last.bounty re av.subset) re.staff.canon.normal ok
    (h.wave pr.staff j (ry.eye j)) (gr.sync m U) dir

variable {τ : XP.Narrow (f.years I)} {d : ℚ} {fee}
  (plan : PaidPlan.Plan m H wide l r τ d k)
  (earn : PaidPlan.Earned m H wide l τ d k G fee)
include plan earn

include ry in
lemma examine (dir) (j : b.Eye) (ok : r.Wide j.w) :
    (PaidPlan.wage m wide l τ d k).Honest ((f.years I).viewer m)
      (.pair dir j.w (h.rootSlate j).box) id
      (τ.decree U F d m) ((f.years I).scenery.stamp m F) :=
  plan.wet_read earn.first re.staff.canon.normal ok
    (h.wave pr.staff j (ry.eye j)) (gr.sync m U) dir

include lx in
lemma interview (dir) (i : a.Eye) {cost} (ok : Aim l.Wide l d i.w cost) :
    (PaidPlan.wage m wide l τ d k).Honest ((f.years I).viewer m)
      (.pair dir i.w (g.rootSlate i).box) (fun _ => cost)
      ((f.years I).edict m U G) ((f.years I).scenery.stamp m G) :=
  plan.dry_read earn.second pr.staff.canon.normal ok
    (g.wave re.staff i (lx.eye i)) (gr.symm.sync m U) dir

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
