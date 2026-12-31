module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Eyepiece
public import OAI.NumberTheory.Langlands.LatticeModifications.SlideView
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve
public import OAI.NumberTheory.Langlands.LatticeModifications.Feeds

/-! # A sliding eyepiece -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

variable {n : T.Records} {G : Face}
    {e : (x.scene U F m).seed.Map (x.scene U G n).seed}
    {t : Narrow x} {a : ℚ}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}


variable (t a e)

/-- A full wheel and paired eyepiece slid across the augmentation. -/
structure Skate (d : σ → ℕ) where
  st : Stencil σ F
  enters : st.route.Enters (orthant σ) F.cone
  covers : st.Covers F.cone
  high : Tendsto st.label atTop atTop
  ruler : Ruler (x.machine m) Idle (Line ℚ d)
  cal : ruler.Calibrated (bare x U F m).edict st
  ep : Eyepiece e t a d
  route u : ep.s.route u = F.route G (st.route u)
  soft : ∃ u, ep.s.Soft G.cone u
  slide : Slider (M := x.machine m) (R := (x.machine n).R)
    (bare x U F m) (bare x U G n) (.id _) e
    (Abacus.mk (bare x U F m).stamp ruler) ep.ab
  place : ∃ r,
    (Abacus.mk (bare x U F m).stamp ruler).Placed (bare x U F m) r (.id _)
  persists : ∀ z, F.White z → G.White z

namespace Skate

variable {t a e} (k : Skate e t a d)

abbrev ab : Abacus (x.machine m) Idle (Line ℚ d) :=
  ⟨(bare x U F m).stamp,k.ruler⟩

abbrev prj (w : (x.scene U F m).seed.Obj) i := k.ab.plate (bare x U F m) w i

lemma prj_width (w : (x.scene U F m).seed.Obj) i :
    (k.prj w i).tag.width =
    (k.ep.ab.plate (bare x U G n) (e.obj w) i).tag.width :=
  congrArg (fun p => p.tag.width) (k.slide.plate w i)

variable {j : ℕ} (pr : (bare x U F m).Production F.cone j)

include pr

lemma loaded : k.ab.Loaded (bare x U F m) (.id _) :=
  ⟨pr.toSetup,k.cal.toRuns,k.place⟩

lemma ae (w : (x.scene U F m).seed.Obj) i :
    ∀ᶠ j in U.f,
      (x.viewer n).obj (k.ep.ab.plate (bare x U G n) (e.obj w) i).box j =
        (x.viewer m).obj (k.prj w i).box j :=
  k.slide.view_ae (k.loaded pr) (x.viewer m) w i

abbrev rewind :
    k.ep.bareRoll.Match (k.ab.roll (bare x U F m)) :=
  k.slide.view (k.loaded pr) (x.viewer m) (fun z _ => k.persists z)

end Skate
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
