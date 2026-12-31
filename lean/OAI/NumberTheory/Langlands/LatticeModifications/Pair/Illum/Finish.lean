module

import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rally
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Buoyant
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankOps

/-!
# Finishing the auction, given offers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Tide Stereo

variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I} {m : f.records I}
variable {p : (f.years I).Buttons} {s : ℕ → ℕ} {t : Twin}
  {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z}
  {low high : Qty → Prop} {fee : Qty → Z → ℝ}

theorem Punch.awards [Coast] (re : Ready U p s t m)
    (e : Echo U f.W) (hi : f.W.Inert)
    (good : r.Good (m.station U t.face) low fee)
    (sw : Switching (m.station U t.face) t r low)
    (h : Punch t U m r high) : Badge t r (fun q => low q ∧ high q) := by
  refine Punch.badge re e hi (fee := fee) ?_ ?_ (h.thin fun _ => And.right)
  · exact ⟨fun w => good.earns w.1, fun w a w' => good.sends w.1 a w'.1⟩
  · exact fun w => sw w.1

theorem moneySafe : Bank.Closed (stepBank U (fun _ => f.H)) where
  top _ _ := stepBank.top
  inf := stepBank.inf_zero
  pull f g h := h.pull f g
  swap := stepBank.swap_pull

variable [Db.Law] {e : Spool f U}
  {O : Objective (f.years I) U t.fx m} {P : Objective (f.years I) U t.fy m}
  {g : Focus O} {h : Focus P} {a : O.Scope} {b : P.Scope}

variable (re : Ready U p s t m) (hi : f.W.Inert)
    (good : r.Good (m.station U t.face) low fee)
    (x : Lens g) (y : Lens h)
include re good

lemma kernel_resolves (so : Soak t.face r low)
    (i : a.Eye) (j : b.Eye)
    (wi : t.fx.White i.w) (wj : t.fy.White j.w) (q : low (i.w+j.w)) :
    Resolves ((x.shot i).kernel (y.shot j) r) := by
  have wav := g.mul_wave h re.estate i j wi wj
  have bd := good.earns q wav
  have see := so.auction re x y i j wi wj q
  have sc := f.scales_see U
  constructor
  · apply sc.faithful_one.sub_injective
    rw [see, bd.bot, Mor.pull_top, AF.sub_top]
  · intro u v
    apply sc.faithful_one.sub_injective
    rw [see, bd.sup, sc.exact.sub_inf, see, see, Mor.pull_inf]

variable {x y}
include hi

lemma finishAuction [Coast]
    (sw : Switching (m.station U t.face) t r low)
    (bh : Punch t U m r high)
    (movie : Cinematic g) (play : Cinematic h)
    (ok : ∀ (i : a.Eye) (j : b.Eye),
      t.fx.White i.w ∧ t.fy.White j.w ∧ low (i.w+j.w) ∧ high (i.w+j.w))
    {X : Mount e g} {Y : Mount e h} {v : a.Open} {w : b.Open} {rate} :
    let d := auction r rate X x v Y y w
    d.Lifts → d.swap.Lifts → d.Plays (stepBank U _) := by
  intro d L R
  have p (i j) : Resolves (d.ker i j) := by
    obtain ⟨wi,wj,q,_⟩ := ok i j
    exact kernel_resolves re good x y (soaks e.toEcho hi good) i j wi wj q
  refine ⟨movie.plays X v x, play.plays Y w y, moneySafe, ⟨⟨fun i j => (p i j).bot, fun i j => (p i j).sup⟩, L, R, ?_⟩⟩
  intro i j z
  obtain ⟨wi,wj,q⟩ := ok i j
  exact Badge.auction (wide := fun q => low q ∧ high q)
    re (bh.awards re e.toEcho hi good sw) x y i j wi wj q z

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
