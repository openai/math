module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotBasic
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Dense

/-!
# Hot portal API

See also `Bundle.RC`.

For `l : (P.hot v).Link X x`:

* `l.map m f`, add, comp etc. `l.lat U`, `l.base`.
* `l.lat_le`, `lat_inf`, `lat_sup`, `lat_st` for gap HX leak (Venue).
* `lat_down` for exact real nonnegative depth; `base_down`. `lat_roll`,
  `lat_rollIm` when HasSt.
* `mem_preimage` lat of preimage; `lat_image` lat of (image ⊔ V).
  `onto` if image brief; `onto_base` if range brief, implies onto full
  tower, iso if equal ranks (see `Bundle.Tower.Dense`).
* `P.panel v l` venue projection maps to identity.

For `l : P.Link a A`: `l.spec`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}

namespace Heat
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M}
  {X Y Z : H.Obj} {x y z : Tower M}

namespace Link
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    {U V : X.Sub}


theorem onto (f : X ⟶ₕ Y) {U} (h : Brief U) (k : Brief (f.image U)) :
    (l.map m f).Onto (l.lat U) (m.lat (f.image U)) := by
  refine (l.sends_lat m f h k le_rfl).onto ?_
  let V := (f.image U).roll (G.ofReal 1)
  have t := l.lat_image m f h (show Brief V from k.roll (HasSt.ofReal G 1).bdd)
  rw [sup_eq_left.mpr ((f.image U).roll_le_self _), m.lat_down k zero_le_one] at t

  intro y hy
  rw [← Tower.Lat.mem_sg,t] at hy
  obtain ⟨_,⟨x,hx,rfl⟩,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hy
  refine ⟨x,hx,?_⟩
  change (l.map m f x + z - l.map m f x) ∈ _
  rwa [add_sub_cancel_left]

theorem onto_base (f : X ⟶ₕ Y) (k : Brief f.range) :
    (l.map m f).Onto l.base (m.lat f.range) := by
  simpa using l.onto m f brief_top (by simpa)

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link

namespace OAI.NumberTheory.ShaFiniteness

open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC


variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
variable {A B : W.Bundle}


namespace Link

variable [W.Sound] (l : P.Link a A) (m : P.Link b B)

theorem spec (v : FinPlace K) {f g} (h : a.Spec b (std v.1) f g) :
    A.Spec B (l.cold.map m.cold f) v ((l.hot v).map (m.hot v) g) where
  sync := l.sync m v h
  sends := by
    rw [← l.base v, ← m.base v]
    exact (l.hot v).sends (m.hot v) g

end OAI.NumberTheory.ShaFiniteness.RCPortal.Link
