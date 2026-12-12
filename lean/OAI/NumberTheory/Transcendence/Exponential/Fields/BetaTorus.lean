module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.BetaMonodromy
public import OAI.NumberTheory.Transcendence.Exponential.CM.Model
public import OAI.NumberTheory.Transcendence.Geo.Theta.Model

/-!
# CM periods from beta values

Specializing the monodromy argument to projective theta models and the
simultaneous period vectors supplied by `CMModel`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Beta

open Filter Set Topology Theta

variable [AGp.ExpTheory]
variable {g : ℕ} {τ : Siegel.Mat g} (X : Model τ qc)
variable {J : Type*} [Fintype J] [DecidableEq J]
  (e : (J → ℂ) ≃L[ℂ] X.A.Lie qc)
  (he : ∀ j, ∃ w : X.A.ratLie, X.A.extend qc w = e (Pi.single j 1))

include he in
open MvPolynomial PolyImplicit in
theorem arithmetic : ∃ b, X.coord (e 0) b ≠ 0 ∧ Nonempty (Law fun z i => X.ratio b (e z) i) := by
  obtain ⟨b,hb⟩ := X.exists_coord_ne 0
  have hb' : X.coord (e 0) b ≠ 0 := by rwa [map_zero]
  obtain ⟨P,hP,hadd⟩ := X.ratio_add_poly hb
  have ha (i) : AnalyticAt ℂ (fun z => X.ratio b (e z) i) 0 :=
    (X.analyticAt_ratio_apply hb' i).comp (e.analyticAt 0)
  refine ⟨b,hb',⟨⟨ha, ?_, ?_, P, P b, ?_⟩⟩⟩
  · intro i
    rw [map_zero]
    exact X.ratio_zero_mem hb i
  · intro i j
    obtain ⟨v,hv⟩ := he j
    rw [fderiv_fun_comp _ (X.analyticAt_ratio_apply hb' i).differentiableAt e.differentiableAt,
        e.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply, map_zero]
    exact hv ▸ X.fderiv_ratio_mem hb i v
  let y z := X.ratio b (e z)
  let v (u : (J → ℂ) × (J → ℂ)) := Sum.elim (y u.1) (y u.2)
  have hD : ∀ᶠ u in 𝓝 (0,0), aeval (v u) (P b) ≠ 0 := by
    have hv : ContinuousAt v (0,0) := by
      apply continuousAt_pi.mpr
      rintro (i|i)
      · exact (ha i).continuousAt.comp_of_eq continuousAt_fst rfl
      · exact (ha i).continuousAt.comp_of_eq continuousAt_snd rfl
    exact ((contDiff_aeval (n := 1) (P b)).continuous.continuousAt.comp hv).eventually_ne
      (by simpa [v,y] using hP)
  have hbN : ∀ᶠ z in 𝓝 0, X.coord (e z) b ≠ 0 :=
    ((X.analyticAt_coord_apply b _).continuousAt.comp e.continuous.continuousAt).eventually_ne hb'
  have hbS : ∀ᶠ u in 𝓝 (0,0), X.coord (e (u.1 + u.2)) b ≠ 0 :=
    (show Tendsto (fun u => u.1+u.2) (𝓝 ((0:J → ℂ),(0:J → ℂ))) (𝓝 0) from by
      simpa using! (continuousAt_fst (p := ((0:J → ℂ),(0:J → ℂ)))).add continuousAt_snd |>.tendsto).eventually hbN
  filter_upwards [hD.curry_nhds,hbS.curry_nhds,hbN] with z hd hs hz
  filter_upwards [hd,hs,hbN] with w hd hs hw
  dsimp only at hs ⊢
  rw [map_add] at hs ⊢
  exact ⟨hd, fun i => (eq_div_iff hd).mpr (hadd _ _ hz hw hs i)⟩

def torus (he : ∀ j, ∃ w : X.A.ratLie, X.A.extend qc w = e (Pi.single j 1)) :
    Torus J X.K where
  coord x := X.coord (e x)
  lattice := (X.A.lattice qc).toAddSubgroup.comap e
  countable := by
    exact Set.Countable.preimage
      ((X.A.isClosed_lattice qc).isLindelof.countable_of_isDiscrete (X.A.isDiscrete_lattice qc))
      e.injective
  analytic x := (X.analyticAt_coord _).comp (e.analyticAt x)
  nz x := X.coord_ne (e x)
  fibers x y := by rw [X.coord_smul_iff, ← map_sub]; rfl
  arithmetic := arithmetic X e he

open NumberField Family

theorem eigenperiods [CMModel] {E : Type} [Field E] [NumberField E] [IsCMField E]
    (t : CMType E) (p : t → Params) (ζ : E) (hz : IsOfFinOrder ζ)
    (hr : R p ∈ Submonoid.powers (fun x : t => x.val ζ))
    (hs : S p ∈ Submonoid.powers (fun x : t => x.val ζ)) :
    ∃ D : CMData E, D.HasType t ∧ ∀ x : t, D.Eigenperiod x.val (p x).B := by
  classical
  let : Fintype t := Fintype.ofFinite _
  obtain ⟨g,τ,X,D,e,v,-,ht,hv,he,hl⟩ := CMModel.realizes t ζ hz
  have hn (x) : B p x ≠ 0 := betaQ_ne_zero (p x).hr (p x).hs
  have hm : v / B p * B p = v := funext fun x => div_mul_cancel₀ _ (hn x)
  refine ⟨D, ht, fun x => (hv x).of_mclass_eq (hn x)
    ((mclass_eq_iff (hv x).ne (hn x)).mpr ?_).symm⟩
  refine alg p (torus X e.toContinuousLinearEquiv he) (m := v / B p) ?_ hr hs ?_ x
  · exact (RingHom.pi (fun x : t => x.val)).toMonoidHom.isOfFinOrder hz
  · intro k
    rw [hm]
    exact hl k

end OAI.NumberTheory.Transcendence.Exponential.Beta
