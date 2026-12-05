module

public import OAI.Yamabe.Surgery.ToricCorner.Labels
import Mathlib.Data.Int.Interval

namespace OAI

/-! Basic identities for sector labels. -/

public section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

instance : Finite PitchClass := by
  refine Finite.of_surjective ![PitchClass.deep, .ordinary, .special] ?_
  intro x
  cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

instance : Finite Bend := by
  refine Finite.of_surjective ![Bend.neg, .zero, .pos] ?_
  intro x
  cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

instance : Finite Seam :=
  Finite.of_surjective (Function.uncurry Seam.mk) (fun s => ⟨(s.bend,s.source), rfl⟩)

instance : Finite Ray :=
  Finite.of_surjective (Function.uncurry Ray.mk) (fun s => ⟨(s.seam,s.pace), rfl⟩)

@[ext] lemma Sector.ext {s t : Sector} (x : s.x = t.x) (y : s.y = t.y)
    (frame : s.frame = t.frame) (exc : s.exceptional = t.exceptional) : s = t := by
  cases s; cases t
  congr

instance : Finite {s : Sector // s.Valid} := by
  let code : {s : Sector // s.Valid} →
      Ray × Ray × (Fin 2 → Fin 2 → Set.Icc (-3 : ℤ) 3) × Bool :=
    fun s => (s.1.x, s.1.y, fun i j => ⟨s.1.frame i j, abs_le.mp (s.2.small i j)⟩, s.1.exceptional)
  refine Finite.of_injective code ?_
  rintro s t h
  simp only [code, Prod.mk.injEq] at h
  apply Subtype.ext
  refine Sector.ext h.1 h.2.1 ?_ h.2.2.2
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun h.2.2.1 i) j)

namespace Bend

lemma cast_int (b : Bend) : (b.int : ℝ) = b.d := by cases b <;> norm_num [int,d]

lemma abs_d_le (b : Bend) : |b.d| ≤ 1 := by cases b <;> norm_num [d]

lemma scale_bounds (b : Bend) : 1/2 ≤ b.scale ∧ b.scale ≤ 2 := by
  cases b <;> norm_num [scale,d]

lemma scale_pos (b : Bend) : 0 < b.scale := lt_of_lt_of_le (by norm_num) b.scale_bounds.1

@[simp] lemma crossZ_mul_crossZ (b : Bend) : b.crossZ * b.crossZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossZ, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma cross_mul_cross (b : Bend) : b.cross * b.cross = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cross, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma det_cross (b : Bend) : b.cross.det = -1 := by
  simp [cross, Matrix.det_fin_two]

@[simp] lemma cross_mulVec_zero (b : Bend) (p : Fin 2 → ℝ) :
    (b.cross *ᵥ p) 0 = -p 0 := by
  simp [Matrix.mulVec, dotProduct, cross, Fin.sum_univ_two]

@[simp] lemma cross_mulVec_one (b : Bend) (p : Fin 2 → ℝ) :
    (b.cross *ᵥ p) 1 = p 1 + b.d * p 0 := by
  simp [Matrix.mulVec, dotProduct, cross, Fin.sum_univ_two, add_comm]

lemma cross_mulVec_fixed (b : Bend) {p : Fin 2 → ℝ} (h : p 0 = 0) :
    b.cross *ᵥ p = p := by
  ext i
  fin_cases i <;> simp [h]

end Bend

namespace Seam

@[simp] lemma rev_bend (s : Seam) : s.rev.bend = s.bend := rfl

@[simp] lemma rev_source (s : Seam) : s.rev.source = !s.source := rfl

@[simp] lemma rev_rev (s : Seam) : s.rev.rev = s := by simp [rev]

lemma abs_amt_le (s : Seam) : |s.amt| ≤ 1 := by
  unfold amt
  split
  · exact s.bend.abs_d_le
  · norm_num

lemma amt_eq_zero {s : Seam} (h : s.bend = .zero) : s.amt = 0 := by simp [amt,h,Bend.d]

lemma amt_add_rev (s : Seam) : s.amt + s.rev.amt = s.bend.d := by
  cases h : s.source <;> simp [amt,h]

end Seam

@[simp] lemma Ray.rev_seam (r : Ray) : r.rev.seam = r.seam.rev := rfl

@[simp] lemma Ray.rev_pace (r : Ray) : r.rev.pace = r.pace := rfl

@[simp] lemma Ray.rev_rev (r : Ray) : r.rev.rev = r := by simp [Ray.rev]

lemma Ray.Valid.rev {r : Ray} (h : r.Valid) : r.rev.Valid := h

@[simp] lemma switchZ_mul_switchZ : switchZ * switchZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [switchZ, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma det_switchZ : switchZ.det = -1 := by simp [switchZ, Matrix.det_fin_two]

@[simp] lemma switch_mul_switch : switch * switch = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [switch, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma det_switch : switch.det = -1 := by simp [switch, Matrix.det_fin_two]

@[simp] lemma switch_mulVec_zero (p : Fin 2 → ℝ) : (switch *ᵥ p) 0 = p 1 := by
  simp [switch, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] lemma switch_mulVec_one (p : Fin 2 → ℝ) : (switch *ᵥ p) 1 = p 0 := by
  simp [switch, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

namespace Sector

@[simp] lemma swap_x (s : Sector) : s.swap.x = s.y := rfl

@[simp] lemma swap_y (s : Sector) : s.swap.y = s.x := rfl

@[simp] lemma swap_frame (s : Sector) : s.swap.frame = s.frame * switchZ := rfl

@[simp] lemma swap_exceptional (s : Sector) : s.swap.exceptional = s.exceptional := rfl

@[simp] lemma swap_swap (s : Sector) : s.swap.swap = s := by simp [swap, mul_assoc]

lemma swap_basis (s : Sector) : s.swap.basis = s.basis * switch := by
  ext i j
  fin_cases j <;> simp [basis, switchZ, switch, Matrix.mul_apply, Fin.sum_univ_two]

lemma Valid.det_frame {s : Sector} (h : s.Valid) : |s.frame.det| = 1 := by
  rw [Matrix.det_fin_two, h.det]

lemma Valid.det_basis {s : Sector} (h : s.Valid) : |s.basis.det| = 1 := by
  simp only [Matrix.det_fin_two, basis, Matrix.of_apply]
  exact_mod_cast h.det

lemma Valid.swap {s : Sector} (h : s.Valid) : s.swap.Valid := by
  refine ⟨h.y, h.x, h.deep_y_of_special_x, h.deep_x_of_special_y, h.exceptionalY, h.exceptionalX, ?_, ?_⟩
  · intro i j
    fin_cases j <;> simp [switchZ, Matrix.mul_apply, Fin.sum_univ_two] <;> exact h.small _ _
  · rw [← Matrix.det_fin_two, swap_frame, Matrix.det_mul, abs_mul, h.det_frame]
    simp

lemma Match.basis {s t : Sector} (h : s.Match t) :
    t.basis * s.x.seam.bend.cross = s.basis := by
  unfold Sector.basis
  rw [← h.frame]
  ext i j
  fin_cases j <;>
    simp [Bend.cross, Bend.crossZ, Matrix.mul_apply, Fin.sum_univ_two, Bend.cast_int]

lemma Match.symm {s t : Sector} (h : s.Match t) : t.Match s := by
  constructor
  · simp [h.ray]
  · rw [← h.frame, h.ray]; simp [mul_assoc]

lemma Fits.symm {s t : Sector} (h : s.Fits t) : t.Fits s := by
  refine ⟨by simp [h.ray], h.exceptional.symm, fun he => ?_⟩
  rw [← h.frame (h.exceptional.symm.trans he), h.ray]
  simp [mul_assoc]

lemma Fits.to_match {s t : Sector} (h : s.Fits t) (he : s.exceptional = false) :
    s.Match t := ⟨h.ray, h.frame he⟩

end Sector

end Yamabe.Surgery.ToricCorner

end

end OAI
