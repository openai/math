module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rally
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf

/-!
# Beats at Gallery photo pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Tide Stereo

variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I} {m : f.records I}

omit [Serre.Available] in
lemma move_wave {F G : Face} {S : Finset ℕ} (e : G.onSlots S = F)
    {x a y n c} : Swell (f.press m) (m.station U F) x a y n c →
    Swell (f.press m) ((m.station U G).onSlots S) x a y n c := by
  subst F
  rintro ⟨⟨⟨A,B,C⟩,⟨D,E⟩,F',G'⟩,H,J⟩
  exact ⟨⟨⟨A,B,C⟩,⟨D,E⟩,F',G'⟩,H,J⟩

lemma Focus.beat [Db.Law] {p : (f.years I).Buttons} {s} {t : Twin}
    (re : Ready U p s t m)
    {O : Objective (f.years I) U t.fx m} {P : Objective (f.years I) U t.fy m}
    (g : Focus O) (h : Focus P)
    {a : O.Scope} {b : P.Scope}
    (i : a.Eye) (j : b.Eye) (wi : t.fx.White i.w) (wj : t.fy.White j.w) :
    Sponge.Beat (f.press m) (m.station U t.face) {t.x} {t.y} i.w j.w 1 1
      (g.rootSlate i).box (h.rootSlate j).box where
  left := ⟨_,_,move_wave re.good.fx (g.wave re.l.staff i wi)⟩
  right := ⟨_,_,move_wave re.good.fy (h.wave re.r.staff j wj)⟩
  both := ⟨_,_,_,g.mul_wave h re.estate i j wi wj⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
