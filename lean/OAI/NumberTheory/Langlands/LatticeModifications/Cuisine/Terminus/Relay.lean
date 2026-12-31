module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Axis

import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Lift
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Peel comparison across a bridge

`Relay` says every unary swarm in the old station can be reached
by one forward neutral tape from one that lifts by a *spot*.
`Monochrome` says two unary axes agree at spots.

Joint comparison result: under these assumptions the peeled credits
agree even through arbitrary *links* on joint tandems. The links are
used for lifting tapes/fractions; we only need unary comparisons at
spots.

Proof. Reach an old joint tandem from its blur (unary swarm), hence
from a unary swarm that lifts by spot. Fraction lifting through bridge
and tape iso invariance do the rest.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


def Relay (B : Bight x y) (S : Finset ℕ) :=
  ∀ q m, Solo x S q m →
    ∃ a b i, Solo x S q a ∧ B.spots a b i ∧
      ∃ f : Tape x.M a m, (mealMap x.U x.v.lamp f).IsIso

def Monochrome (B : Bight x y) (S : Finset ℕ) (pose : Qty → ℚ → Prop)
    (a : Axis x) (d : Axis y) :=
  ∀ {q b}, pose q b → ∀ {m n i}, Solo x S (q.onSlots S) m → Solo y S (q.onSlots S) n →
    B.spots m n i →
    Paints B.L B.R i (a.pay b (q.onSlots S) m) (d.pay b (q.onSlots S) n)

variable {B : Bight x y} (G : Bridge B)
variable {S T : Finset ℕ} (sx : Split x S T) (sy : Split y S T)


def edgeLot (x : Lot K I) (S : Finset ℕ) : Lot K I :=
  {x with hedge := {x.hedge with st := edge x S}}

variable {m : Batch x.M.N} {n : Batch y.M.N} {q : Qty}

omit [Serre.Available] in
theorem Duo.sound (hm : Duo x S T q m) : Sound x m :=
  Geo.sound_shoal hm.toShoal hm.holds

include sx in
omit [Serre.Available] in
theorem Solo.sound (hm : Solo x S q m) : Sound x m := by
  obtain ⟨_,cal⟩ := sx.cal
  exact Geo.sound_shoal (x := edgeLot x S) hm.toShoal (cal.hasRoom hm)

theorem Duo.link {i} (hm : Duo x S T q m) (l : G.link m n i) : Duo y S T q n := by
  obtain ⟨room,g⟩ := G.over hm.sound l
  exact G.follow.tandem g hm room

include sx sy in
theorem Solo.link {i} (hm : Solo x S q m) (l : G.link m n i) : Solo y S q n := by
  obtain ⟨_,cal⟩ := sy.cal
  obtain ⟨room,g⟩ := G.over (hm.sound sx) l
  exact (G.follow.onSlots S).swarm g cal hm room

include sx in
theorem Relay.duo (h : Relay B S) (hm : Duo x S T q m) :
    ∃ a b i, Solo x S (q.onSlots S) a ∧ B.spots a b i ∧
      ∃ f : Tape x.M a m, (mealMap x.U x.v.lamp f).IsIso := by
  have sw : Solo x S _ _ := sx.swarm hm
  obtain ⟨_,_,_,s,p,f,iso⟩ := h _ _ sw
  refine ⟨_,_,_,s,p,f.seq (x.M.unblur S m),?_⟩
  rw [mealMap_seq _ _ (sw.sound sx).1]
  exact iso.seq (sx.mealIso hm)


include G in
private theorem fraction_iso {a m : Batch x.M.N} {c n : Batch y.M.N}
    {i : B.Spot a c} {j : B.Spot m n} {f : Tape x.M a m} {v : Tape y.M c n}
    {e : IsoA (meal y.U y.v.lamp c) (meal y.U y.v.lamp c)}
    (hf : (mealMap x.U x.v.lamp f).IsIso)
    (sq : Clinks B.L B.R i j (mealMap x.U x.v.lamp f) (e.inv ≫ₐ mealMap y.U y.v.lamp v)) :
    (mealMap y.U y.v.lamp v).IsIso := by
  have t := (B.L.map_isIso hf).seq j.hom_isIso
  rw [sq] at t
  have t' := G.right.faithful_one.of_map_isIso (t.of_seq_right i.hom_isIso)
  exact t'.of_seq_right e.inv_isIso

variable {a : Axis x} {d : Axis y} {pose : Qty → ℚ → Prop}
variable (hx : a.Eligible S pose) (hy : d.Eligible S pose)
variable (reach : Relay B S)
include sx sy hx hy reach

theorem Monochrome.link (mono : Monochrome B S pose a d) {b} (p : pose q b)
    (hm : Duo x S T q m) {i} (l : G.link m n i) :
    Paints B.L B.R i (a.credit S q b m) (d.credit S q b n) := by
  have hn := hm.link G l
  obtain ⟨_,hx⟩ := hx.flavor p
  obtain ⟨_,hy⟩ := hy.flavor p
  obtain ⟨c,c',j,hc,spot,f,hf⟩ := reach.duo sx hm
  have spot' := G.has (hc.sound sx) spot
  have hc' := hc.link G sx sy spot'
  obtain ⟨u,v,e,eu,sq⟩ := G.lift (hc.sound sx) hm.sound spot' l f
  have push := (mono p hc hc' spot).push G.left.exact G.right.exact sq
  have mx := sx.peel_via hx hc hm f hf
  have ny := sy.peel_via hy hc' hn v (fraction_iso G hf sq)
  have ub : e.inv.push (d.pay b (q.onSlots S) c') = d.pay b (q.onSlots S) c' := by
    have z : e.hom.push (d.pay b (q.onSlots S) c') = d.pay b (q.onSlots S) c' := by
      have hu : (mealMap y.U y.v.lamp u).IsIso := by rw [eu]; exact e.hom_isIso
      rw [← eu]
      exact hy.iso hc' hc' u hu
    exact (congrArg e.inv.push z.symm).trans (by rw [← Mor.seq_push, e.hom_inv, Mor.aid_push])
  rw [mx, Mor.seq_push, ub, ny] at push
  exact push


include G

theorem Monochrome.compares (mono : Monochrome B S pose a d) (X : Geo x) {b} (p : pose q b) :
    Compares B q (a.credit S q b) (d.credit S q b) :=
  fun v spot => mono.link G sx sy hx hy reach p (X.tandem v S T) (G.has (X.sound v) spot)

theorem Monochrome.tied (mono : Monochrome B S pose a d) (X : Geo x)
    (r : Recipe x.U x.v.lamp Z) (r' : Recipe y.U y.v.lamp Z) :
    Tied B (a.wage S pose r) (d.wage S pose r') :=
  ⟨fun _ _ => .rfl, fun p => mono.compares G sx sy hx hy reach X p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

open Projector Filter

variable {S T : Finset ℕ}

theorem relay_lens {b : x.U.Branch y.U} {P : Projector x y b}
    (sx : Split x S T) (sp : Spans x) (h : P.Plugged) :
    Relay (Bight.lens h) S := by
  intro q m hm
  let u : P.Band := ⟨_,fun _ => id,h.whole⟩
  obtain ⟨n,⟨s⟩⟩ := exists_shadow u sp m
  have room := (hm.sound sx).1
  have room' := s.core_holds room
  have r : Reprint x.U id m s.core := s.ev.mono fun _ e => e.subset
  have f : Follow (edge x S) (edge x S) id :=
    ⟨tendsto_id,.of_forall fun _ => le_rfl,le_rfl,rfl,le_rfl,rfl⟩
  obtain ⟨_,cal⟩ := sx.cal
  exact ⟨s.core, n, _, f.swarm r cal hm room',
    ⟨u,s.strip,room',rfl⟩, s.back.tape x.v.mask, (s.iso room).inv_isIso⟩

variable {θ : Theme I} {z : Years K θ} {U : UFrame I}
variable {F H : Face} {r t : θ.Records}

/-- The second argument is provided by `Collars.climbs`. -/
theorem relay_rise (sx : Split (z.harbor U F r) S T)
    (e : ∀ {m : Batch (z.machine r).N}, (∀ᶠ i in U.f, (m i).Housed (r.kit i).tokens) →
      climbs z r t U m) :
    Relay (Bight.rise z U F r H t) S := by
  intro q m hm
  refine ⟨m,m,_,hm,Bight.HighStep.climb (e (hm.sound sx).2),.id _ _,?_⟩
  rw [mealMap_id]
  exact .aid _

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
