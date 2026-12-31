module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Wave
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RowOps
import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.UDual.FourierComp

/-!
# Spectrum with SU2 scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

open _root_.MeasureTheory

def dimExp (X : UDual G) : ℝ := (X.dim - 1 : ℝ)/2

lemma Factor.Rigid.spectrum {P : Factor} (h : P.Rigid)
    {f : ℝ → P.A → ℝ} (o : Orbit P f) : Spectrum dimExp f where
  continuous ht := o.continuous ht
  decay X s t hs ht := by
    rw [o.decay X hs ht]
    by_cases n : row X (f s) = 0
    · simp [n]
    rw [h.2 X (o.square X hs n)]
    rfl

def inverseLift (f : G → ℝ) : G → ℂ := fun x => f x⁻¹

omit [CompactSpace G] in
lemma continuous_il {f : G → ℝ} (cf : Continuous f) :
    Continuous (inverseLift f) :=
  Complex.continuous_ofReal.comp (cf.comp continuous_inv)

lemma row_eq [MeasurableSpace G] [BorelSpace G] (X : UDual G)
    {f : G → ℝ} (cf : Continuous f) :
    row X f = X.fourier (inverseLift f) := by
  rw [row,haar_cen_integral (show Continuous (fun x => f x • X.ρ x) from cf.smul (continuous_ρ X)),
    ← integral_inv_eq_self]
  simp [UDual.fourier,URep.fourier,inverseLift]

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
variable {f : ℝ → G → ℝ}

lemma Spectrum.pull_dim [T2Space G] (h : Spectrum dimExp f)
    (p : H →ₜ* G) (hp : Function.Surjective p) :
    Spectrum dimExp (fun t x => f t (p x)) := by
  borelize G H
  have c t ht := (h.continuous (t:=t) ht).comp p.continuous
  refine ⟨fun ht => c _ ht, ?_⟩
  intro X s t hs ht
  have pt := hs.trans_le ht
  have eq u (hu : 0 < u) :
      row X (fun x => f u (p x)) = X.fourier (fun x => inverseLift (f u) (p x)) := by
    rw [row_eq X (show Continuous (fun x => f u (p x)) from c u hu)]
    exact congrArg X.fourier (funext fun x => by rw [inverseLift,inverseLift,map_inv])
  rw [eq t pt,eq s hs]
  have i u (hu : 0 < u) :=
    integrable_haarProb_continuous (continuous_il (h.continuous hu))
  by_cases e : ∃ Y : UDual G, X = Y.comp p hp
  · obtain ⟨Y,rfl⟩ := e
    rw [UDual.fourier_comp hp (Y.char_comp p hp) (i t pt),
      UDual.fourier_comp hp (Y.char_comp p hp) (i s hs),
      ← row_eq _ (h.continuous pt),← row_eq _ (h.continuous hs),h.decay Y hs ht,
      dimExp,dimExp, Y.dim_comp, ← Complex.coe_smul, map_smul,Complex.coe_smul]
  · have z u hu := UDual.fourier_comp_eq_zero (X:=X) hp
      (fun Y => ⟨_,fun q => e ⟨_,q.symm⟩,Y.char_comp p hp⟩) (i u hu)
    rw [z t pt,z s hs,smul_zero]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
lemma Shell.pull (h : Shell f) (p : H → G) :
    Shell (fun t x => f t (p x)) where
  crossing ht ha x := h.crossing ht ha (p x)
  far he := (h.far he).mono (fun _ b _ => b _)

lemma Spectrum.mean_dim [RowPW G] (h : Spectrum dimExp f) (sh : Shell f)
    {s} (hs : 0 < s) : (Haar G).expect (f s) = 1 := by
  have e u : row 1 (f u) = (Haar G).expect (f u) • 1 := by
    simp [row,Mean.cen_smul_const]
  have eq t (ht : s ≤ t) : (Haar G).expect (f t) = (Haar G).expect (f s) := by
    have r := h.decay 1 hs ht
    rw [e,e] at r
    refine smul_left_injective ℝ (mat_one_ne (1:UDual G)) ?_
    simpa [dimExp] using r
  apply eq_of_abs_sub_le_all
  intro ε he
  obtain ⟨t,ht,b⟩ := ((eventually_ge_atTop s).and (sh.far he)).exists
  rw [← eq t ht]
  simpa [Mean.expect_sub,Pi.sub_def] using (Haar G).abs_le
    ((h.continuous (hs.trans_le ht)).sub continuous_const) b

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
