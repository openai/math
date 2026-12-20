/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Token

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

/-- Token for the rank-one motion (with a dummy direction). -/
inductive Baton
  | zero
  | tap (x : ℝˢ) (l : x ≼ 1) (y : ℝ)

def Baton.dir : Baton → Phase
  | .zero => 0
  | .tap x _ y => (sts x,y)

def angle (a : Slot) (ε x : ℝˢ) := x * (ε * hsqrt a.a)

namespace Span
variable (s : Span F ξ ε) {a b : Slot}

def desk : Board z.main.G where
  g := gS
  gap := by trop
  m := z.main.G.res (ε*ξ)
  size := by rtrop [s.e,s.xi]
  K := Baton
  dir := Baton.dir
  onto := by
    rintro ⟨x,y⟩
    exact ⟨.tap (std x) (by trop) y, Prod.ext ((has_sts (by trop)).unique (by trop)) rfl⟩
  o := .zero
  dir_o := rfl

def wave (a : Slot) (x : ℝˢ) := F.glide a (angle a ε x) • s.cold a

lemma wave_eq (a x) :
    s.wave a x = (F.move a (angle a ε x) y₀).scale ε⁻¹ s.mod :=
  Iso.move_scale ..

def run (a : Slot) : Baton → (z.main.X a).Flag
  | .zero => s.cold a
  | .tap x _ _ => s.wave a x


include s

lemma coldLive (ha : Sector ξ ε a) : z.main.Live a := ha.live s.e.2.1 z.main

lemma wave_zero (ha : Sector ξ ε a) : s.wave a 0 = s.cold a := by
  rw [wave,angle,zero_mul,F.glide_zero (s.coldLive ha),one_smul]

def choir (ha : Sector ξ ε a) : Body s.desk (z.main.X a) where
  size := by
    rw [Board.Sized,z.main.dim_X (s.coldLive ha)]
    dsimp only [desk]
    rtrop [s.e,s.xi]
  run := s.run a
  fit
    | .zero => s.cold_fits a
    | .tap .. => push_fits (Iso.surjective _) (s.cold_fits a)
  length
    | .zero, _ => rfl
    | .tap .., _ => Iso.dim_image _ _

lemma cold_res (ha : Sector ξ ε a) (hb : Sector ξ ε b) (i : b.I = a.I) (l : b ≤ a) :
    Bridge (s.choir ha) (s.choir hb) (z.main.res a b) := by
  have e (t) : (z.main.res a b).image ((s.cold a).cut t) = (s.cold b).cut t := by
    rw [s.cut_cold,s.cut_cold]
    exact s.dawn.res (by trop [s.slot ha]) (by trop [s.slot hb]) l _
  refine ⟨z.main.res_surj (s.coldLive ha) l, fun k t => ?_⟩
  apply (show ∀ {U V : (z.main.X b).Sub}, U = V → U ≡ₐ[gS] V by rintro _ _ rfl; exact .refl _)
  match k with
  | Baton.zero => exact e t
  | Baton.tap x _ _ =>
    change (z.main.res a b).image ((s.wave a x).cut t) = (s.wave b x).cut t


    have p : Across (z.main.res a b) (F.glide a (angle a ε x)) (F.glide b (angle b ε x)) := by
      rw [show angle b ε x = angle a ε x by unfold angle Slot.a; rw [i]]
      exact (Pas.link_res z (s.coldLive ha) l).swing ..
    change (z.main.res a b).image ((F.glide a (angle a ε x)).image ((s.cold a).cut t)) = _
    rw [← Hom.image_comp,p.eq,Hom.image_comp,e]
    rfl
