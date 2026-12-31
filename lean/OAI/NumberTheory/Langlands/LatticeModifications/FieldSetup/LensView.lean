module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.LieChart

/-!
# The default cube chart really is smooth in the ambient model

Not just a chosen IFT witness chart. The construction in Stage is allowed
to make any choice satisfying its scanner spec, but that suffices: Slice.recognize
recovers the coordinate criterion and smoothness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix Filter _root_.Topology Function Asymptotics
open scoped Matrix.Norms.Operator ContDiff

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

private lemma recognize (h : S.OkLie) :
    S.Sees S.chassis.src S.chassis.dst ∧
    ContDiffAt ℝ ω (S.rawLie ∘ S.chart.atPt) 0 := by
  have k := h.chart_ok.toLocal
  have u : (fun y => (S.offsetW (S.chart.atPt y)).val - 1) =O[𝓝 0] (fun y => y) := by
    obtain ⟨B, _, e⟩ := h.bound
    refine isBigO_iff.mpr ⟨B, ?_⟩
    filter_upwards [k.tendsto_atPt.eventually e, k.exact] with y p q
    rwa [q] at p
  obtain ⟨L, hL⟩ := S.recoverW
  have e (g) : L (S.offsetW g).val = S.rawLie g := by
    rw [← ambientW_rawLie, hL]
  have f : L 1 = S.rawLie 1 := by simpa using e 1
  have w : (fun y => S.rawLie (S.chart.atPt y) - S.rawLie 1) =O[𝓝 0] (fun y => y) := by
    have v (g) : S.rawLie g - S.rawLie 1 = L ((S.offsetW g).val - 1) := by
      rw [map_sub, e, f]
    simp_rw [v]
    exact (L.isBigO_comp _ _).trans u
  have r := (S.surface S.chassis.src S.chassis.dst).recognize
    k.atPt_zero k.tendsto_atPt k.exact w
  rw [rawLie_one] at r
  exact r

lemma OkLie.sees (h : S.OkLie) : S.Sees S.chassis.src S.chassis.dst :=
  (recognize h).1

lemma OkLie.chart_param (h : S.OkLie) :
    S.chart.atPt 0 = 1 ∧
    ContDiffAt ℝ ω (S.rawLie ∘ S.chart.atPt) 0 ∧
    Injective (fderiv ℝ (S.rawLie ∘ S.chart.atPt) 0) := by
  have z := h.chart_ok.toLocal.atPt_zero
  have p := (recognize h).2
  refine ⟨z, p, ?_⟩
  have s := S.surface S.chassis.src S.chassis.dst
  let c := fun x => (S.retina S.chassis.src S.chassis.dst x).2
  have dc : DifferentiableAt ℝ c ((S.rawLie ∘ S.chart.atPt) 0) := by
    rw [Function.comp_apply, z]
    exact s.smooth.snd.differentiableAt (by decide)
  have e : id =ᶠ[𝓝 0] c ∘ (S.rawLie ∘ S.chart.atPt) := by
    filter_upwards [h.chart_ok.exact] with y k
    exact ((congrArg Prod.snd (s.model _)).trans k).symm
  have r := ((dc.hasFDerivAt.comp 0
    (p.differentiableAt (by decide)).hasFDerivAt).congr_of_eventuallyEq e).unique
    (hasFDerivAt_id 0)
  exact LeftInverse.injective (g := (fderiv ℝ c _)) (fun x => DFunLike.congr_fun r x)

lemma OkLie.read_param (h : S.OkLie)
    (q : (Fin S.g → ℝ) → Offset S.n F) (z : q 0 = 1)
    (hc : ContDiffAt ℝ 2 (S.rawLie ∘ q) 0)
    (hi : Injective (fderiv ℝ (S.rawLie ∘ q) 0)) :
    Tendsto q (𝓝 0) (𝓝 1) ∧ ContDiffAt ℝ 2 (S.chart.coord ∘ q) 0 ∧
    Injective (fderiv ℝ (S.chart.coord ∘ q) 0) := by
  have t : Tendsto q (𝓝 0) (𝓝 1) :=
    z ▸ (S.rawLie_embed.isInducing.continuousAt_iff.mpr hc.continuousAt).tendsto
  have p : ContDiffAt ℝ 2 (S.chart.coord ∘ q) 0 := by
    have s := S.surface S.chassis.src S.chassis.dst
    have e : S.chart.coord ∘ q =
        (fun x => (S.retina S.chassis.src S.chassis.dst x).2) ∘ (S.rawLie ∘ q) :=
      funext fun y => congrArg Prod.snd (s.model (q y)).symm
    rw [e]
    refine ContDiffAt.comp _ ?_ hc
    rw [Function.comp_apply, z]
    exact s.smooth.snd.of_le le_top
  have e : S.rawLie ∘ q =ᶠ[𝓝 0] (S.rawLie ∘ S.chart.atPt) ∘ (S.chart.coord ∘ q) := by
    filter_upwards [t.eventually h.chart_ok.near] with y hy using congrArg _ hy.symm
  have d : DifferentiableAt ℝ (S.rawLie ∘ S.chart.atPt) ((S.chart.coord ∘ q) 0) := by
    rw [Function.comp_apply, z, h.chart_ok.coord_one]
    exact h.chart_param.2.1.differentiableAt (by decide)
  have j := ((d.hasFDerivAt.comp 0
    (p.differentiableAt (by decide)).hasFDerivAt).congr_of_eventuallyEq e).fderiv
  refine ⟨t, p, fun x y k => hi ?_⟩
  exact (DFunLike.congr_fun j x).trans
    ((congrArg (fderiv ℝ (S.rawLie ∘ S.chart.atPt) ((S.chart.coord ∘ q) 0)) k).trans
      (DFunLike.congr_fun j.symm y))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
