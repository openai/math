module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Collect
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Finish
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Stand.Projection
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cut
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Activation from a priced salary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Stereo

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {p : (f.years I).Buttons} {s} {t : Twin}
  {O : Objective (f.years I) U t.fx m} {P : Objective (f.years I) U t.fy m}
  {g : Focus O} {h : Focus P} {a : O.Scope} {b : P.Scope}
  {x : Cashier g} {y : Cashier h}
  {e : Spool f U} {Z : Type} [GeneralizedBooleanAlgebra Z]

theorem activate [CanvasLaw] [Coast] [Salaire.Law] (re : Ready U p s t m)
    (hi : f.W.Inert)
    {w : Wage U (f.lamp m) Z}
    {low high} {fee} (good : w.recipe.Good (m.station U t.face) low fee)
    (sw : Switching (m.station U t.face) t w.recipe low)
    (badge : Punch t U m w.recipe high)
    (lx : x.Ready) (ry : y.Ready)
    {l : Lens g} {n : Lens h}
    {r} (pay : w.Pays (m.station U t.face) r) (el : Elastic w.pose r)
    {cost} (cap : Captures t l n w cost)
    (ok : ∀ (i : a.Eye) (j : b.Eye),
      low (i.w+j.w) ∧ high (i.w+j.w) ∧ w.pose (i.w+j.w) (cost i.fee j.fee))
    (left : ∀ j : b.Eye, w.Honest x.actor.v (.pair true j.w (h.rootSlate j).box)
      (cost · j.fee) x.actor.E x.actor.t)
    (right : ∀ i : a.Eye, w.Honest y.actor.v (.pair false i.w (g.rootSlate i).box)
      (cost i.fee) y.actor.E y.actor.t)
    (X : Mount e g) (Y : Mount e h) (u : a.Open) (v : b.Open) :
    (auction w.recipe (fun q d d' => r.earn q (cost d d')) X l u Y n v).Plays (stepBank U _) := by
  let d := auction w.recipe (fun q d d' => r.earn q (cost d d')) X l u Y n v
  have : U.CI := ⟨_, re.age.choose_spec.1.decks.growing⟩
  have wet (i : a.Eye) (j : b.Eye) := Soak.auction re (soaks e.toEcho hi good)
    l n i j (lx.eye i) (ry.eye j) (ok i j).1
  have split {p q} (hp : O.Prints p) (hq : P.Prints q) :=
    snap_split re l n hp hq (lx.head.bright hp).1 (ry.head.bright hq).1
  refine finishAuction re hi good sw badge lx.movie ry.movie
    (fun i j => ⟨lx.eye i, ry.eye j, (ok i j).1,(ok i j).2.1⟩)
    (x := l) (y := n) ?_ ?_
  · intro j Ω
    let b : Stand t.fy t.fx t.face (n.shot j) :=
      ⟨⟨re.estate.right, re.estate.left, re.estate.total, re.estate.graft.symm, re.estate.solo⟩,
        _, h.wave re.estate.right j (ry.eye j)⟩
    refine (b.offers true X.toCamera l (fun i => d.ker i j) (fun i => d.mass i j)
      _ Ω lx u pay el (left j) (fun i => (ok i j).2.2) ?_ ?_
      (fun i => ⟨_, g.mul_wave h re.estate i j (lx.eye i) (ry.eye j)⟩) (fun _ => rfl)).elim
      (fun T h => h.elim fun c a => ⟨⟨T,c⟩, fun i => (a i).1, fun i => (a i).2⟩)
    · intro p hp
      have sp := split hp j.ok.live
      rw [b.north _ _ _ _ _ sp.poses]
      exact ⟨Photo.twice_monic _ _ sp, cap hp j.ok.live⟩
    · intro i z
      rw [b.north _ _ _ _ _ (split i.ok.live j.ok.live).poses]
      exact wet i j z
  · intro i Ω
    let b : Stand t.fx t.fy t.face (l.shot i) :=
      ⟨re.estate, _, g.wave re.estate.left i (lx.eye i)⟩
    refine (b.offers false Y.toCamera n (fun j => d.swap.ker j i) (d.mass i)
      _ Ω ry v pay el (right i) (fun j => (ok i j).2.2) ?_ ?_
      (fun j => ⟨_, g.mul_wave h re.estate i j (lx.eye i) (ry.eye j)⟩) (fun _ => rfl)).elim
      (fun T h => h.elim fun c a => ⟨⟨T,c⟩, fun j => (a j).1, fun j => (a j).2⟩)
    · intro p hp
      have sp := split i.ok.live hp
      rw [b.south _ _ _ _ _ sp.poses]
      let k := (f.see U).iso (tBraid (n.snap hp).wire (l.shot i).wire)
      exact ⟨k.hom_monic.seq (Photo.twice_monic _ _ sp),
        (k.hom_epic.range_seq _).trans (cap i.ok.live hp)⟩
    · intro j z
      rw [b.south _ _ _ _ _ (split i.ok.live j.ok.live).poses]
      erw [Mor.seq_pull]
      change (f.see U).sub ((tBraid _ _).hom.pull ((l.shot i).kernel (n.shot j) w.recipe z)) = _
      rw [(f.scales_see U).exact.sub_pull, wet i j]
      rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
