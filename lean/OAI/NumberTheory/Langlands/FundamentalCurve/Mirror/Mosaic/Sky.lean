module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Home
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Gram

/-! Canopy descent along a cover. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Mosaic

variable {L : Type} [AddCommGroup L] [Phases] {C : Ac.{0}} [Space C] [Abel C] {X : C}
variable [Division] [TorsionData] [UnaryLaws] [PhaseLaws]
variable (a : Mosaic L X)

lemma surface_fine (x) {D : Mat} (h : D.IsSymm) (u) : (a.surface x D u).Fine D u where
  obeys {f} hf z {l} hl := by
    have step (p z) {r} (hr : Period r) :
        f (z+r • vp p) = deck D u (r • vp p) z • f z := by
      simpa [← deck_along _ _ _ _ hr,along] using
        (a.law _).deck (a.line hf p z) 0 hr
    obtain ⟨b,c,rfl⟩ := hl.decompose
    have hb := (Periods.of_vp b).smul period_one
    have hc := (Periods.of_vp c).smul period_I
    rw [deck_add h u hb hc, add_comm ((1:P) • vp b), ← add_assoc,
      step _ _ period_one, step _ _ period_I, mul_smul]
  move hf t ht := by unfold bend; simpa using a.surface_phase (a.surface_shift hf t) ht.neg

lemma mem_rollback_line
    {n : ℤ} [NeZero n] {R : L → Ribbon X}
    (hr : ∀ w, (a.ribbon w).Rollback (R w) n)
    {x D u f} (hf : (fun z => f (n • z)) ∈ a.surface x (n^2 • D) (n • u))
    (he : obeys D u f) (p z) :
    (fun s => f (along p z s)) ∈ (R (run x p)).tape (deg D p) (twist D u p z) := by
  refine (hr _).mpr ⟨?_, fun s l hl => ?_⟩
  · obtain ⟨z,rfl⟩ := exists_zsmul n z
    have m := a.line hf p z
    have et : twist (n^2 • D) (n • u) p z = n * twist D u p (n • z) := by
      rw [twist,mp_smul,smul_mulVec,pow_two,mul_smul,← mulVec_smul,← smul_add,
        dotProduct_smul,twist,zsmul_eq_mul]
    have ed : deg (n^2 • D) p = n^2 * deg D p := by
      rw [deg,smul_mulVec,dotProduct_smul]; rfl
    rw [et,ed] at m
    convert m using 1
    · rfl
    funext s
    simp only [along,smul_add, ← zsmul_eq_mul]; rw [smul_assoc]
  · dsimp only
    rw [← deck_along _ _ _ _ hl]
    simpa [along,add_smul,add_assoc] using he (along p z s) ((Periods.of_vp p).smul hl)

namespace Isotope

variable {a} (iso : a.Isotope)
include iso

section
omit [Division] [TorsionData] [UnaryLaws] [PhaseLaws]

omit [Abel C] in
lemma gram (x i) : (a.badge i).gram x = 0 := by
  ext j k
  rw [Badge.gram_apply]
  have z y : (a.badge i).q y = 0 := iso i y
  have := (a.badge i).q_add (x j) (x k)
  simp [z] at this
  exact this

lemma total [Measured C] (x) : a.total x = 0 := by
  simp [Mosaic.total,show ∀ i, (a.tile i).q x = 0 from (iso · _)]

end

variable [Measured C]

lemma sky [SurfaceLaws] {n : ℤ} [NeZero n] {R : L → Ribbon X}
    (hr : ∀ w, (a.ribbon w).Rollback (R w) n)
    (x : Axes L) {D} (hd : Badge.Sunny D) (u) :
    ∃ T : Tape Plane X, D.det * len C X ≤ T.mass ∧
      ∀ f ∈ T, ∀ p z, (fun s => f (along p z s)) ∈
        (R (run x p)).tape (deg D p) (twist D u p z) := by
  have h := a.surface_fine x (hd.1.smul (n^2)) (n • u)
  obtain ⟨T,ht⟩ := h.descend hd.1
  refine ⟨T,?_, fun f hf => a.mem_rollback_line hr ((ht _).mp hf).1 ((ht _).mp hf).2⟩
  have onto : Function.Surjective (mp D).mulVec := by
    rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show (mp D).det = (D.det : P) by simp [det_fin_two]]
    exact_mod_cast hd.2.1.ne'
  have hn := sq_pos_of_ne_zero (NeZero.ne n)
  have gram (i) : (a.tile i).badge.gram x = 0 := iso.gram _ _
  have sunny (i) : Badge.Sunny (n^2 • D + (a.tile i).badge.gram x) := by
    rw [gram,add_zero]
    exact ⟨hd.1.smul _, by rw [det_smul]; exact mul_pos (pow_pos hn _) hd.2.1,
      mul_pos hn hd.2.2⟩
  have hm := h.mass hd.1 onto T (fun _ hf he => (ht _).mpr ⟨hf,he⟩)
  rw [a.surface_mass sunny] at hm
  simp_rw [gram,add_zero,det_smul,Int.cast_mul, Int.cast_pow] at hm
  rw [← Finset.mul_sum, ← a.len_sum,mul_assoc] at hm
  exact le_of_mul_le_mul_left hm (pow_pos (by exact_mod_cast hn) _)

end Isotope


end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
