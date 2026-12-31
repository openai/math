module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.TensorBattery
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-! Closure properties of strong projection -/

public section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac
open Filter

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {X Y Z W W' : A} {y ε : ℝ}

theorem Projects.post {f : Mor (X ⊗ₒ W) Y}
    (h : Projects (len A) f y ε) (e : IsoA Y Z) :
    Projects (len A) (f ≫ₐ e.hom) y ε := by
  rw [projects_iff_image]
  intro Q T L q D η hb
  rw [Q.map_seq,q.map_hom]
  exact h.image q hb

theorem Projects.change {f : Mor (X ⊗ₒ W) Y}
    (h : Projects (len A) f y ε) (e : IsoA W' W) :
    Projects (len A) ((X ◁ₐ e.hom) ≫ₐ f) y ε := by
  rw [projects_iff_image]
  intro Q T L q D η hb
  rw [Q.map_seq,T.cyl_iso,(len A).iso e]
  exact h.image q hb

variable [TensorMeasured A]

theorem Projects.amp {f : Mor (X ⊗ₒ W) Y}
    (h : Projects (len A) f y ε) (V : A) :
    Projects (len A) ((tAssoc X W V).inv ≫ₐ f ▷ₐ V) y ε := by
  rw [projects_iff_image]
  intro Q T L q D η hb
  rw [Q.map_seq, ← T.cyl_assoc D W V, Q.map_inv_hom, ← T.cyl_map, q.cyl,
    len_tObj, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.image q hb) ((len A).nonneg _)

omit [TensorMeasured A] in
theorem Balanced.amp {Q : PP A} {T : TensorPP Q.toRawPP} {L : Q.Length} {D : Q.pred X}
    {η : ℝ} (h : Balanced (len A) T L D y η) (q : Eval (len A) T L)
    {V : A} (hv : len A V = 1) :
    Balanced (len A) T L (T.cyl V D) y η := by
  intro B U
  rw [TensorPP.rect, ← T.cyl_assoc U X V, T.lcyl_cyl_eq, TensorPP.cyl12, ← Q.map_hom_inf,
    q.map_hom, ← T.cyl_inf, q.cyl, hv, mul_one]
  exact h B U

theorem Projects.reduce {f : Mor ((X ⊗ₒ W) ⊗ₒ W') Y}
    (h : Projects (len A) f y ε) (hw : len A W = 1) :
    Projects (len A) ((tAssoc X W W').inv ≫ₐ f) y ε := by
  rw [projects_iff_image]
  intro Q T L q D η hb
  have u := h.image q (hb.amp q hw)
  rw [q.cyl,hw,mul_one] at u
  rw [Q.map_seq, ← T.cyl_assoc D W W', Q.map_inv_hom,len_tObj,hw,one_mul]
  exact u


theorem Strong.eventually_projects (h : Strong (len A)) (X Y : A) :
    ∀ᶠ W in batteryFilter (len A), ∃ f : Mor (X ⊗ₒ W) (Y ⊗ₒ W),
      Projects (len A) f (len A Y) 0 := by
  obtain ⟨V,f,hv,hf⟩ := h.project X Y
  apply (batteryFilter.fits hv).mono
  rintro W ⟨Z,⟨e⟩⟩
  exact ⟨_,((hf.amp Z).change e.symm).post ((tAssoc ..).trans ((tLeft Y).iso e))⟩

end OAI.NumberTheory.Langlands.Transverse
