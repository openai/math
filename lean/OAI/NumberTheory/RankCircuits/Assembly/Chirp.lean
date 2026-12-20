/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Dart

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param ScaleSeq

@[internal] def bell (v u : ℝˢ) := ★(Normal.tail v u)

section
omit [PlaceAPI]

lemma bell_scale (v u : ℝˢ) {t} (ht : 0 ≤ t) :
    bell (t*v) (t*u) = t * bell v u := by
  standardize with ht; exact Normal.tail_scale _ _ ht

lemma bell_st {v u : ℝˢ} {v' u' : ℝ} (h : HasSt v v') (k : HasSt u u') :
    HasSt (bell v u) (Normal.tail v' u') := by
  have g : |bell v u - std (Normal.tail v' u')| ≤ |v-std v'| + |u-std u'| := by
    standardize
    exact Normal.tail_lip ..
  trop

lemma tail_self_prob {G : Scale} {A : Arena G} {V : A.Obj} (m : V.mass = 1)
    (X : V.Pt) (a : G.R) : X.tail X a = max a 0 := by
  suffices X.tail X a ^ 2 = max a 0 ^ 2 * V.mass by cash
  flat X; cash


lemma tail_lip_prob {G : Scale} {A : Arena G} {V : A.Obj} (m : V.mass = 1)
    (X Y : V.Pt) (a b : G.R) : |X.tail Y a - X.tail Y b| ≤ |a-b| := by
  have h := X.tail_triangle X Y (a-b) b
  have k := X.tail_triangle X Y (b-a) a
  rw [sub_add_cancel,tail_self_prob m] at h k
  cash

end

namespace Cab
variable {F : Cab z} {s : Slot}

omit [PlaceAPI] in
lemma sky_mass (h : s.Good gS) :
    (z.main.X s).unitView.mass = 1 :=
  HX.Obj.mass_volView _ _ (z.main.volumeUnit_X_eq_dim (by trop))

lemma anti (F : Cab z) (h : s.Good gS) (a : ℝ) :
    HasSt ((F.sky s (y 0)).tail (F.sky s diagTest) (Camp.main.G.ofReal a))
      (Normal.tail (Real.sqrt 2) a) := by
  have live : z.main.Live s := by trop
  simp only [sky]
  rw [F.orbit_zero live (by standardize; rfl),
    F.orbit_zero live (by standardize; rfl)]
  unfold lamp ret
  rw [dome_y₀, show HParam.dome z.E (std diagTest) = std antiTest by
    standardize; exact congrArg (Panel.mk (-1) 1) SPD.diagE_zero]
  exact (F.beacon h).anti a


theorem PAS.sky_chirp (r : F.PAS) (h : s.Good gS) (sh : Sheet z.rankR (F.sky s))
    (p : Param) (k a : ℝ) :
    HasSt ((F.sky s p).tail (F.sky s (p.shear k)) (Camp.main.G.ofReal a))
      (Normal.tail (ρ z.rankR p (p.shear k)) a) := by
  have m := sky_mass (z:=z) h
  by_cases hk : k = 0
  · subst k
    rw [p.shear_zero,ρ_self,Normal.tail_zero,tail_self_prob m]
    exact (HasSt.ofReal _ _).max .zero
  obtain ⟨w,hw,e,t⟩ := sh.shear_law (r.slides h) (by rw [m]; trop) hk p
  have l : ρ z.rankR p (p.shear k) = w * Real.sqrt 2 := by
    rw [ρ,e,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq hw.le,mul_comm]
  rw [l, ← mul_div_cancel₀ a hw.ne', Normal.tail_scale _ _ hw.le]
  exact (t (a/w)).trans ((HasSt.ofReal _ _).mul (F.anti h (a/w)))

theorem PAS.dart_chirp (r : F.PAS) (h : LeanBand s) (sh : Sheet z.rankR (F.sky s))
    {x y u : ℝˢ} (hx : x ≼ 1) (hy : y ≼ 1) (hu : u ≼ 1) :
    ((F.dart s x).ntail (F.dart s y) (Camp.main.G.res u)).val =ₐ[2]
      bell (hsqrt (turnD (std z.rankR) x y)) u := by
  let p := (Param.y 0).shear (sts x)
  let q := (Param.y 0).shear (sts y)

  have hp : Near (turnY x) p := near_turn (has_sts hx)
  have hq : Near (turnY y) q := near_turn (has_sts hy)
  have a := r.sky_chirp h.1 sh p (sts y-sts x) (sts u)
  rw [show p.shear (sts y-sts x) = q by simp [p,q,shear,add_assoc]] at a
  have b := bell_st (HParam.ρ_near (.of_std z.rankR) hp hq) (has_sts hu)
  apply AlmostEq.trans _ (AlmostEq.symm b)
  rw [dart_orbit,dart_orbit]
  apply HasSt.val.mpr
  apply AlmostEq.trans _ a
  have u' : HasSt (Camp.main.G.res u) (sts u) := by rtrop only [hu,has_sts hu]
  apply AlmostEq.trans (y := (F.sky s p).tail (F.sky s q) (Camp.main.G.res u))
  · trop only [r.near_sky h hp,r.near_sky h hq,
      (F.orbit s (turnY x)).unitPt.abs_tail_sub (F.orbit s (turnY y)).unitPt
        (F.sky s p) (F.sky s q) (Camp.main.G.res u)]
  · trop only [u',tail_lip_prob (sky_mass h.1) (F.sky s p) (F.sky s q)
      (Camp.main.G.res u) (Camp.main.G.ofReal (sts u))]
