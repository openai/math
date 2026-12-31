module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar
public import OAI.NumberTheory.Langlands.Probe.VerticalAPI
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Probe.Tuned

/-!
# Motion on true-price sonars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable [PricingAPI] [Price.Brody] {d : ℕ} {Y : Dial} {s : Sonar d Y}

lemma Sonar.TruePrice.spins (h : s.TruePrice) : Y.Spins d := by
  intro z w
  refine Tuned.close (Q := s.base.sound d z) (Q' := s.base.sound d w) s.see.obj (Tuned.display (h z)) (Tuned.display (h w)) ?_
  have v := (Probe.model (one d) ⟨s.base.P,s.base.full⟩).toView
  exact (Price.Brody.bound _).halfPlane v.pt_poly z.im_pos w.im_pos

def mast (d : ℕ) (z : ℍ) (t : ℝ) : ℝ :=
  Real.exp (Price.brody d * (|t|+1+‖(z:ℂ)‖) / min z.im 1)

omit [PricingAPI] in
lemma mast_one_le (d : ℕ) (z : ℍ) (t : ℝ) : 1 ≤ mast d z t := by
  apply Real.one_le_exp
  have := z.im_pos
  have := (Price.Brody.bound d).one_le
  positivity


lemma Sonar.TruePrice.mast_bound [VerticalAPI] (h : s.TruePrice)
    {w : ℍ} (z : ℍ) {t : ℝ} (hw : w.im ≤ 1) (r : |w.re| ≤ t) (v) :
    (Y.price w).mass v ≤ mast d z t * (Y.price z).mass v := by
  let a : ℍ := ⟨⟨w.re,1⟩,one_pos⟩
  have rise : (Y.price w).mass v ≤ (Y.price a).mass v := by
    rw [← (h w).mass, ← (h a).mass]
    exact ((vertical d ⟨s.base.P,s.base.full⟩).rise w.re).mono w.im_pos hw _
  refine (rise.trans ((h.spins z a).mass v)).trans
    (mul_le_mul_of_nonneg_right ?_ ((Y.price z).mass_nonneg _))
  have := z.im_pos
  have := (Price.Brody.bound d).one_le
  unfold orbit mast
  rw [show a.im = 1 from rfl]
  gcongr
  refine (norm_sub_le ..).trans ?_
  gcongr
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    change |w.re| + |(1:ℝ)| ≤ _
    rw [abs_one]
    linarith [le_abs_self t])

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
