module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Wall
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Drum
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.Verified
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Calibrating the primary gauge on the local disc
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc

open Tube Index

open Spindle

variable (p : ℕ) [Fact p.Prime] [Theory]

variable [WittData] (a : ℕ)

instance : Algebra (AinfC p) (Pad p a) :=
  ((arrive p a).toRingHom.comp (B.ofWitt ..)).toAlgebra

lemma post (x : AinfC p) :
    algebraMap _ (Pad p a) x = arrive p a (B.ofWitt _ _ _ x) := rfl

instance : Potable p (Pad p a) where
  add := IsUltrametricDist.norm_add_le_max
  clean x := (arrive_norm ..).trans (B.norm_ofWitt_le x)

def reader {d : Deck} (h : (1:ℝ) ∈ d) : Bath p d →ₐ[AinfC p] Pad p a where
  __ := (lens p a h).toRingHom
  commutes' x := congrArg (arrive p a) (B.res_ofWitt x)

variable [Theta] [Divisors]

lemma ev_teich (x : unitBall (Fiber p)) :
    ev p a (algebraMap (AinfC p) (Pad p a) (WittVector.teichmuller p x)) =
      (x.val).sharp := by
  rw [post, ev_arrive, B.ofWitt_teichmuller, theta_teich]

lemma ev_reach {y : Cp p} (h : ‖y‖ ≤ 1) :
    ∃ x, ev p a (algebraMap (AinfC p) (Pad p a) x) = y := by
  obtain ⟨z, rfl⟩ := Tilt.surjective_sharp (p:=p) y
  rw [Tilt.norm_sharp] at h
  exact ⟨_, ev_teich p a ⟨z, h⟩⟩

lemma pin_mem (t) (z) : z ∈ filt p (pin p a) t ↔ ‖ev p a z‖ ≤ pRad p t := by
  constructor
  · intro h
    rcases Submodule.mem_sup.mp h with ⟨x, hx, y, hy, rfl⟩
    rw [mem_core, pin_dvd] at hy
    rw [map_add, hy, add_zero]
    exact (eval_norm ..).trans hx
  · intro h
    obtain ⟨x, e, g⟩ := ev_lift p a (ev p a z)
    refine Submodule.mem_sup.mpr ⟨x, g.trans h, z - x, ?_, add_sub_cancel ..⟩
    rw [mem_core, pin_dvd, map_sub, e, sub_self]

lemma segment [Laws] (r : ℚ) (t : ℝ) (h : r ≤ t) (g : t ≤ r + 1) :
    gap (filt p (pin p a) r) (filt p (pin p a) t) = ENNReal.ofReal (t - r) := by
  obtain ⟨z, e, _⟩ := ev_lift p a (Tilt.scale p r).sharp
  have n : ‖ev p a z‖ = pRad p r := by rw [e, Tilt.norm_sharp, Tilt.norm_scale]

  have nz := n.symm ▸ pRad_pos p r
  let f := LinearMap.toSpanSingleton (AinfC p) (Pad p a) z
  have ef x : ev p a (f x) = ev p a (algebraMap _ _ x) * ev p a z := by
    rw [←map_mul, ←Algebra.smul_def]; rfl
  have top : (filt p (pin p a) r).comap f = ⊤ := by
    have hz := (pin_mem ..).mpr n.le
    exact top_unique fun x _ => Submodule.smul_mem _ x hz
  have sur : filt p (pin p a) r ≤ f.range ⊔ filt p (pin p a) t := by
    intro y hy
    rw [pin_mem] at hy
    obtain ⟨x, hx⟩ := ev_reach p a (y:= ev p a y / ev p a z)
      (by rw [norm_div, div_le_one nz, n]; exact hy)
    refine Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, y - f x, ?_, add_sub_cancel ..⟩
    rw [pin_mem, map_sub, ef, hx, div_mul_cancel₀ _ (norm_pos_iff.mp nz),
      sub_self, norm_zero]
    exact pRad_nonneg ..
  rw [←gap.preimage sur (filt_less h), top]
  apply cut _ _ (sub_nonneg.mpr h)
  · intro q qn
    rw [Submodule.mem_comap, pin_mem, ef, boxBracket_eq, ev_teich, boxTilt_val p qn,
      norm_mul, n, Tilt.norm_sharp, Tilt.norm_scale, ←pRad_add, pRad_le_pRad, sub_le_iff_le_add]
  · rw [Submodule.mem_comap, pin_mem, ef, map_natCast, map_natCast, norm_mul, n]

    have np : ‖(p:Cp p)‖ = pRad p 1 := by
      rw [←map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap, Padic.norm_p]
      simp [pRad, Real.rpow_neg (Nat.cast_nonneg p)]
    rwa [np, ←pRad_add, pRad_le_pRad, add_comm]

lemma pin_gauge [Laws] : Gauge p (pin p a) := by
  have k x y (h : x ≤ y) (f : y < x + 1) :
      gap (filt p (pin p a) x) (filt p (pin p a) y) = ENNReal.ofReal (y - x) := by
    obtain ⟨r, ry, rx⟩ := exists_rat_btwn (show y - 1 < x by linarith)
    have l := segment p a r x rx.le (by linarith)
    have e := segment p a r y (rx.le.trans h) (by linarith)
    rw [Laws.trans (filt_less h) (filt_less rx.le), l] at e
    refine ENNReal.add_right_inj ENNReal.ofReal_ne_top |>.mp (e.trans ?_)
    rw [←ENNReal.ofReal_add (sub_nonneg.mpr rx.le) (sub_nonneg.mpr h)]
    congr 1; ring
  refine short (pin_mul p a) fun x y h g => ?_
  have l : x ≤ (x + y) / 2 := by linarith
  have r : (x + y) / 2 ≤ y := by linarith
  rw [Laws.trans (filt_less r) (filt_less l), k _ _ l (by linarith),
    k _ _ r (by linarith), ←ENNReal.ofReal_add (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
  congr 1; ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc
