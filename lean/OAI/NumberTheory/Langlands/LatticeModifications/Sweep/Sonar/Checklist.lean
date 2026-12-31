module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Balance
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Probe.Funding

/-!
# Finite assay checklist for uniform toll bounds
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe
namespace Sonar

variable [PricingAPI] [FundingAPI]

theorem toll (d : ℕ) (z : ℍ) (y : ℚ) :
    ∃ c : ℝ, ∀ {Y : Dial} {s : Sonar d Y}, s.TruePrice →
      (s.hear y).Toll (Y.price z) s.base.P c := by
  let b := gauge (one d)
  let t := here z
  let x := pt y
  let m := b.range t ‖real x‖
  let p := left (one d) t (real x)
  let q := right (one d) t (real x)
  let c := max (max p q) m
  have hz : t ∈ upper := fun _ => z.im_pos
  refine ⟨c,fun {Y s} h => ⟨⟨?_,?_⟩,?_⟩⟩
  · intro a v g
    have := (Probe.model _ ⟨s.base.P,s.base.full⟩).eval_ge hz x ((h z).ge_iff.mpr g)
    exact fun _ l => s.base.P.high_iso (this (l.trans_le
      (sub_le_sub_left ((le_max_right p q).trans (le_max_left _ m)) _)))
      ((s.hearTap y).app v)
  · intro a v g
    have := (Probe.model _ ⟨s.base.P,s.base.full⟩).eval_low hz x ((h z).low g)
    exact s.base.P.low_mono (s.base.P.low_iso this ((s.hearTap y).app v))
      (by gcongr; exact (le_max_left p q).trans (le_max_left _ m))

  · intro v
    rw [← s.base.P.mass_iso ((s.hearTap y).app v),← (h z).mass]
    have le : m ≤ c := le_max_right ..
    exact ((funded _ ⟨s.base.P,s.base.full⟩ hz).range hz
      (norm_le_pi_norm (real x)) _).trans (mul_le_mul_of_nonneg_right
        (by change m ≤ _; linarith [Real.add_one_le_exp c])
        ((s.base.sound d z).mass_nonneg _))


theorem checklist (d : ℕ) (z : ℍ) (lo : ℚ) :
    ∃ L : Finset ℚ, (∀ y ∈ L, lo < y) ∧
      ∀ c : ℝ, ∃ C : ℝ,
      ∀ {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
        {Y : Dial} {s : Sonar d Y} {f : D ⟶ Y.C},
        s.TruePrice → (∀ y ∈ L, (f ≫ s.hear y).Toll P s.base.P c) →
        f.Toll P (Y.price z) C := by
  classical
  let b := gauge (one d)
  let t := here z
  let x := pt (lo+1 : ℝ)
  let L := (b.tests t x 1 1).image (· ())
  refine ⟨L.filter (lo < ·), fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  intro c
  let p := left (one d) t x
  let q := right (one d) t x
  let m := b.recover t x 1 1
  let C := c + (|p|+|q|+|m|+2)
  have ca : c + p + 1 ≤ C := by
    unfold C
    linarith [le_abs_self p, abs_nonneg q, abs_nonneg m]
  have cb : c + q + 1 ≤ C := by
    unfold C
    linarith [le_abs_self q, abs_nonneg p, abs_nonneg m]
  refine ⟨C,?_⟩
  intro D st P Y s f h checks
  let test := tests ℚ (one d) s.C
  let V (v : D.Obj) := s.see.obj (f.obj v)
  have a := funded (one d) ⟨s.base.P,s.base.full⟩ (show t ∈ upper from fun _ => z.im_pos)

  have pay {u} (hu : u ∈ b.tests t x 1 1) := checks (u ()) (by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,hu,rfl⟩,?_⟩
    have := (abs_lt.mp (a.near x one_pos one_pos u hu ())).1
    change -1 < _ - (lo+1 : ℝ) at this
    exact_mod_cast (show (lo : ℝ) < u () by linarith))
  let i (v : D.Obj) (u) : (f ≫ s.hear (u ())).obj v ≅ (test u).obj (V v) :=
    f.objComp _ _ ≪≫ (s.hearTap (u ())).symm.app _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j v hv
    refine (h z).ge_iff.mp ?_
    intro k hk
    have := a.recover_lower x one_pos one_pos (V v) (k + (p+1)) le_rfl fun u hu =>
      (s.base.P.mass_of_isZero <| s.base.P.lower_zero
        (s.base.P.high_iso (((pay hu).sends.ge hv) (by linarith)) (i v u))).le
    change (s.base.sound d z).mass
      ((s.base.sound d z).lower (_ - (p+1)) (V v)) ≤ _ at this
    rw [add_sub_cancel_right,mul_zero] at this
    have cut := (s.base.sound d z).cut k (V v)
    exact cut.high_iff.mpr ((s.base.sound d z).mass_eq_zero_iff.mp
      (this.antisymm ((s.base.sound d z).mass_nonneg _)))

  · intro j v hv
    refine (h z).low_iff.mp ?_
    have := a.recover_upper x one_pos one_pos (V v) (j + c) le_rfl fun u hu =>
      (s.base.P.mass_of_isZero <| s.base.P.upper_zero
        (s.base.P.low_iso ((pay hu).sends.low hv) (i v u))).le
    rw [mul_zero] at this
    have cut := (s.base.sound d z).cut (j+c+(q+1)) (V v)
    exact (s.base.sound d z).low_mono
      (cut.low_iff.mpr ((s.base.sound d z).mass_eq_zero_iff.mp
        (this.antisymm ((s.base.sound d z).mass_nonneg _)))) (by linarith)
  · intro v
    rw [← (h z).mass]
    have nn := P.mass_nonneg v
    have := a.recover x one_pos one_pos (V v)
      (show 0 ≤ Real.exp c * P.mass v by positivity)
      fun u hu => (s.base.P.mass_iso (i v u)).symm.trans_le ((pay hu).mass v)
    refine this.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ nn
    unfold C
    rw [Real.exp_add, mul_comm _ (Real.exp c)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg c)
    change m ≤ _
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith [le_abs_self m, abs_nonneg p, abs_nonneg q]

end Sonar
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
