module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Engine

/-!
# Infinitesimal rotations: lenses for wide radial representations

U12.1 equations 25 and 26.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}

open scoped Analysis.Langlands.Frobenius
variable {Q : D →ₜ* G} {d : UDual G → ℝ} {p q t : ℝ}

variable {r : ℝ} {f : D → ℝ}

/-- Radial decay in either direction, provided both tests are right. -/
lemma Radial.both (H : K.Radial d) (X : UDual G)
    (h : Right p q f) (hr : Right p r f) :
    q ^ d X • K.coeff X p q f = r ^ d X • K.coeff X p r f := by
  have step {a b} (ha : Right p a f) (le : a ≤ b) :
      b ^ d X • K.coeff X p b f = a ^ d X • K.coeff X p a f := by
    let u := Real.log b - Real.log a
    have hu : 0 ≤ u := sub_nonneg.mpr (Real.log_le_log ha.snd le)
    have eq : Real.exp u * a = b := by
      rw [Real.exp_sub, Real.exp_log (ha.snd.trans_le le), Real.exp_log ha.snd,
        div_mul_cancel₀ _ ha.snd.ne']
    have e := H.decay X ha hu
    rw [eq] at e
    rw [e, smul_smul, Real.rpow_def_of_pos (ha.snd.trans_le le), ← Real.exp_add,
      Real.rpow_def_of_pos ha.snd]
    rw [show Real.log b * d X + -d X * u = Real.log a * d X by unfold u; ring]
  exact (le_total q r).elim (fun le => (step h le).symm) (step hr)

lemma Radial.unit (H : K.Radial d) (Gd : K.Good E) (X : UDual G)
    (h : Right p q f) (h₀ : Right 1 1 f) :
    K.coeff X p q f = (p ^ (1+d X) * q ^ (-d X)) • K.coeff X 1 1 f := by
  have hs := h₀.scale_both h.fst
  have e := Gd.scale_coeff X h₀.fst h₀.snd h₀.test h.fst
  rw [mul_one] at hs e
  calc
    _ = q ^ (-d X) • q ^ d X • K.coeff X p q f := by
      rw [smul_smul,← Real.rpow_add h.snd, neg_add_cancel,Real.rpow_zero,one_smul]
    _ = _ := by
      rw [H.both X h hs, e, smul_smul, smul_smul, Real.rpow_add h.fst, Real.rpow_one]
      congr 1
      ring

open Rotor

variable [RowPW G]

lemma lenses (H : K.Good E) (hr : K.Radial d) : Lenses K K.Wide d := by
  rintro X ⟨f,hf,far,hne⟩
  obtain ⟨M,hM⟩ := normalize hne
  have right (x y : Slot G) : Right (price x) (price y) f :=
    ⟨band_pos (price_band x), band_pos (price_band y),
      far_test hf.test far (price_band x) (price_band y),
      fun a ha => (band_right (price_band x) (price_band y) (far a ha)).le⟩
  refine ⟨⟨f,hf.test,far,?_,fun w => X.ρ w.1 * M * X.ρ w.2⁻¹, ?_, ?_⟩⟩
  · have c : Continuous (fun z : (Slot G × Slot G) × G × G =>
        ((price z.1.1,price z.1.2), z.1.1.2*z.2.1,z.1.2.2*z.2.2)) := by fun_prop
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have r := right z.1.1 z.1.2
    exact (H.continuous r.fst r.snd r.test _ _).tendsto.comp c.continuousAt
  · exact ((X.urep.continuous_ρ.comp continuous_fst).mul continuous_const).mul
      (X.urep.continuous_ρ.comp continuous_snd.inv)
  · intro x y
    have r := right x y
    let g := x.2⁻¹ * y.2
    have e w : quoteAt K f x y w = K.score (price x) (price y) f w.1 (g * w.2) := by
      unfold quoteAt g
      rw [← H.act r.fst r.snd f x.2 w.1, mul_assoc, mul_inv_cancel_left]
    simp only [e]
    change extract X M (fun a b => K.score (price x) (price y) f a (g*b)) = _
    have trr (a : ℝ) z : tr X (a • z) = a • tr X z :=
      map_smul ((tr X).restrictScalars ℝ) a z
    rw [H.extract_gauge X r.fst r.snd r.test,hr.unit H X r hf,smul_mul_assoc,
      trr,hM,smul_assoc,one_smul]
    unfold g bid A
    rw [sub_add_cancel,sub_add_cancel,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
      smul_smul,map_mul,ρ_inv]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel
