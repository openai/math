/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Zeal

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param ScaleSeq

/-- Vertical row sheared from the origin. -/
@[internal] def turnY (x : ℝˢ) := y₀.shear x

/-- Squared shear displacement. -/
@[internal] def turnD (r x y : ℝˢ) := (turnY x).dsq r (turnY y)

section
omit [PlaceAPI]

theorem near_turn {x : ℝˢ} {a : ℝ} (hx : HasSt x a) :
    Near (turnY x) ((y 0).shear a) :=
  HParam.shear_near (near_std _) hx

theorem ns_turn {x : ℝˢ} (hx : x ≼ 1) : NS (turnY x) :=
  ⟨_,near_turn (has_sts hx)⟩

theorem turnD_bounds (r x y) :
    2*(x-y)^2 - 4*|x-y|^3 ≤ turnD r x y ∧ turnD r x y ≤ 2*(x-y)^2 := by
  standardize
  rw [dsq_comm, ← dsq_shear _ _ _ (-y)]
  simpa [shear, sub_eq_add_neg, add_assoc] using (show _ ∧ _ from shear_origin r (x-y))

end

namespace Cab
variable (F : Cab z)

def dart (s) (x : ℝˢ) := F.move s (x * hsqrt s.a) y₀

@[legal] theorem legal_dart : Legal F.dart := by unfold dart; legal


theorem dart_zero {s} (h : z.main.Live s) : F.dart s 0 = F.lamp s y₀ := by
  rw [dart,zero_mul,F.move_zero h]

theorem dart_orbit (s x) : F.dart s x = F.orbit s (turnY x) := by
  rw [turnY,orbit_shear,show y₀.θ = 0 by standardize; rfl,zero_mul,add_zero]
  rfl

theorem dart_window (s t x) :
    F.move t (x * hsqrt s.a) y₀ = F.dart t (x * aperture s t) := by
  rw [dart,mul_assoc,aperture,div_mul_cancel₀ _ (by trop)]

theorem dart_avg {s} {n : ℕˢ} [Nonempty (HFin n)] (hs : s.Good gS) (hn : gS.Mod n) (x y) :
    (F.dart s x).nd (F.dart s y)^2 =ₐ[Camp.main.G.res gS.v]
      ravg (fun i : HFin n =>
        (F.dart (s.sector i) (x * aperture s (s.sector i))).nd
          (F.dart (s.sector i) (y * aperture s (s.sector i))) ^ 2) := by
  simp_rw [← dart_window]
  exact (F.project_move (ns_std _) _).squared (F.project_move (ns_std _) _) hs hn

variable {F} {s : Slot} {x y : ℝˢ}


private theorem PAS.speed_lean (r : F.PAS) (h : LeanBand s) (hx : x ≼ 1) (hy : y ≼ 1) :
    ((F.dart s x).nd (F.dart s y)^2).val ≤ₐ[2] 2*(x-y)^2 := by
  have e := r.upper h.1 h.2 (ns_turn hx) (ns_turn hy)
  rw [← dart_orbit,← dart_orbit] at e
  change _ ≤ₐ[2] z.main.G.res (hsqrt (turnD (std z.rankR) x y)) at e
  rw [Scale.R.val_pow]
  let d := ((F.dart s x).nd (F.dart s y)).val
  let b := hsqrt (turnD (std z.rankR) x y)
  have d₀ : 0 ≤ d := (F.dart s x).unitPt.d_nonneg _
  have k := turnD_bounds (std z.rankR) x y
  have b₀ : 0 ≤ b := by unfold b; trop
  have b₁ : b^2 ≤ 2*(x-y)^2 := by unfold b; trop
  have e' : d ≤ₐ[2] b := by
    have : b ≼ 1 := by trop
    change _ ≤ₐ[2] z.main.G.res b at e
    unfold d
    rtrop only [e,this]
  apply AlmostLE.trans _ (.of_le b₁)
  rw [sq,sq]
  apply (e'.mul_right_nonneg d₀ (by trop)).trans
  rw [mul_comm]
  exact e'.mul_right_nonneg b₀ (by trop)

theorem PAS.speed (r : F.PAS) (hs : s.Good gS) (hx : x ≼ 1) (hy : y ≼ 1) :
    ((F.dart s x).nd (F.dart s y)^2).val ≤ₐ[2] 2*(x-y)^2 := by
  have ne : Nonempty (HFin (QN 100)) := by
    have g := QN_pos 100
    standardize with g
    exact ⟨⟨0,g⟩⟩
  have m : gS.Mod (QN 100) := by trop
  let f (i : HFin (QN 100)) :=
    (F.dart (s.sector i) (x * aperture s (s.sector i))).nd
      (F.dart (s.sector i) (y * aperture s (s.sector i))) ^ 2
  have : Testable (HFin (QN 100)) := by rw [testable_iff_card,hcard_hFin]; trop
  obtain ⟨i,w⟩ := exists_high (p:=f) (by unfold f; legal)
  have k : (F.dart s x).nd (F.dart s y)^2 ≤ₐ[2] f i :=
    (weak (F.dart_avg hs m x y)).le.trans (.of_le w)

  apply AlmostLE.trans (y := (f i).val) (by rtrop only [k])
  have a := aperture_bounds (s.sector_le i)
  refine (r.speed_lean
    ⟨s.sector_good hs m i,by rw [s.sector_ell]; trop⟩ (by trop) (by trop)).trans ?_
  rw [← sub_mul,mul_pow]
  exact .of_le (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ a.1 a.2.1)) (by norm_num))
