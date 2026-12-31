module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpectrumTransfer
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Sampling
import OAI.NumberTheory.Langlands.PureParseval
import OAI.NumberTheory.Langlands.FlathSmooth
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Assembly of scalar wave result

Pass from total mass gap to scalar using:

* spectral transfer
* cuspidal supports
* Flath
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open TopologicalSpace Filter _root_.NumberField _root_.MeasureTheory MGL

private lemma sep {G : Type} [Group G] [TopologicalSpace G] [SeparableSpace G]
    (π : HilbDual G) : SeparableSpace π.rep := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π.rep)
  have hs : IsSeparable (π.rep.cyclic x : Set π.rep) :=
    (isSeparable_range (π.rep.continuous_ρ x)).span
  obtain ⟨s, hc, hh⟩ := hs.closure
  exact ⟨s, hc, fun _ => hh (π.irred.dense_cyclic hx _)⟩

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {σ : HilbDual (MGL n (Adele F))}

local notation "G" => MGL n (Adele F)

private def space (S : CuspSupport σ) : ∀ v, Submodule ℂ (σ.loc v).rep
  | .finite v => (σ.loc v).rep.localSmooth
  | .infinite v => ((σ.loc v).rep.sVal.comp (S.arch v)).range

private lemma space_le (S : CuspSupport σ) (v) :
    space S v ≤ (σ.loc v).rep.localSmooth := by
  cases v with
  | finite v => exact le_rfl
  | infinite v =>
    rintro _ ⟨y, rfl⟩
    exact (σ.loc v).rep.sVal_mem_localSmooth _

private lemma space_dense (S : CuspSupport σ) (v) :
    Dense (space S v : Set (σ.loc v).rep) := by
  cases v with
  | finite v => exact (σ.loc v).rep.dense_localSmooth
  | infinite v =>
    have h := (σ.loc v).rep.dense_localSmooth
    rw [HilbRep.localSmooth_arch] at h
    change DenseRange ((σ.loc v).rep.sVal ∘ S.arch v)
    exact DenseRange.comp h (S.dense v) (σ.loc v).rep.sVal.continuous

private lemma lifts_act (S : CuspSupport σ) (x : σ.loc.Vectors)
    (hx : ∀ v, x v ∈ space S v) (g : G) :
    S.Lifts (fun v => (σ.loc v).rep.ρ (eval v g) (x v)) := by
  intro v
  obtain ⟨y, hy⟩ : ∃ y, (σ.loc v).rep.sVal (S.arch v y) = x v := hx v
  refine ⟨(S.D.ind v).sρ (eval v g) y, ?_⟩
  beta_reduce
  rw [S.intertwines, ← hy]
  rfl

private def spectral (φ : G → ℂ) : Prop :=
  ∃ σ x, pureSpectral σ x φ ∧ ∃ S : CuspSupport σ, S.Lifts x

private lemma samples_spectral (r : AutoRealization σ.rep) (hs : σ.rep.Split)
    (p : FlathData σ) (S : CuspSupport σ) : Samples spectral r := by
  have := sep σ
  have : ∀ v, SeparableSpace (σ.loc v).rep := fun v => sep (σ.loc v)
  have he : ∀ᶠ v in cofinite, p.base v ∈ space S v := by
    rw [Place.eventually_iff_finite]
    exact Place.eventually_iff_finite.mp p.eventually_base_localSmooth
  have ht : Dense (Submodule.span ℂ (p.pure '' {x | p.Good x}) : Set σ.rep) := by
    refine p.dense_pure.mono ?_
    change Submodule.span ℂ _ ≤ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : p.Good x
    · exact Submodule.subset_span ⟨x,hx,rfl⟩
    · rw [p.pure_bad hx]
      exact Submodule.zero_mem _
  obtain ⟨ι, b, hb⟩ := pure_basis p.norm_base p.inner_pure
    (Submodule.dense_iff_topologicalClosure_eq_top.mp ht) (space_dense S) he
  choose x hx hm hb using hb
  have hsmooth i v := space_le S v (hm i v)
  choose w hw using fun i => p.pure_mem_aVal (hsmooth i)
  refine ⟨ι, countable_of_orthonormal b.orthonormal, b, w,
    fun i => (hw i).trans (hb i), fun i g => ?_⟩
  have hgood : p.Good (x i) := hx i
  refine ⟨σ, _, ⟨hs, p, hgood.act g, fun v =>
    (σ.loc v).rep.ρ_mem_localSmooth _ (hsmooth i v),
    σ.rep.aρ g (w i), r, ?_, rfl⟩, S, lifts_act S (x i) (hm i) g⟩
  change ∀ i, σ.rep.aVal (w i) = p.pure (x i) at hw
  rw [σ.rep.aVal_aρ, hw, p.ρ_pure]

variable {a : ℝ → MGL n (Adele F) → ℂ}

private lemma center_contra (g : G) :
    centered (contragredient g) = contragredient (centered g) := by
  have h : logDet (contragredient g) = (logDet g)⁻¹ := by
    simp only [logDet, MonoidHom.comp_apply, det_contragredient, map_inv]
  rw [centered_apply, centered_apply, map_mul, contragredient_split, h]

private lemma wave_contra (hq : ∀ g : G, qheight (contragredient g) = qheight g)
    (ha : IsWave a) : IsWave (fun t => a t ∘ contragredient) where
  continuous := ha.continuous.comp
    (continuous_fst.prodMk (continuous_contragredient.comp continuous_snd))
  rat := by simp [contragredient_rat, ha.rat]
  split := by simp [-map_inv, contragredient_split, ha.split]
  rapid T hT d := by
    obtain ⟨C, h⟩ := ha.rapid T hT d
    exact ⟨C, fun t ht g => by
      simpa only [Function.comp_apply, center_contra, hq] using h t ht (contragredient g)⟩

variable [NeZero n]

private lemma mass_contra (ha : IsWave a) (p : ℝ) :
    mass (autoMeasure n F) (fun t => a t ∘ contragredient) p = mass (autoMeasure n F) a p := by
  refine lintegral_congr fun t => ?_
  have hc : Continuous (a t) :=
    ha.continuous.comp (continuous_const.prodMk continuous_id')
  exact (autoMeasure_contragredient (f := fun g => ‖a t g‖ₑ^2 * ENNReal.ofReal (Real.exp (p*t)))
    ((hc.measurable.enorm.pow_const _).mul measurable_const).stronglyMeasurable
    (by simp [ha.rat]) (by simp [ha.split])).lintegral_eq

private lemma scalar_contra (ha : IsWave a)
    (hs : σ.rep.Split) (r : AutoRealization σ.rep) (v) (hc : Continuous (r.form v)) :
    scalarWave (fun t => a t ∘ contragredient) (r.form v) =
      scalarWave a (r.form v ∘ contragredient) := by
  funext t
  have hac : Continuous (a t) :=
    ha.continuous.comp (continuous_const.prodMk continuous_id')
  exact (autoMeasure_contragredient (f := fun g => a t g * r.form v (contragredient g))
    (hac.mul (hc.comp continuous_contragredient)).stronglyMeasurable
    (by simp [ha.rat, contragredient_rat, r.rational])
    (by simp [-map_inv, ha.split, contragredient_split, r.split_inv hs])).integral_eq

/-- Final assembly for wave obstacle. -/
public theorem waveObstacle_assemble [HasFlath]
    (hq : ∀ g : G, qheight (contragredient g) = qheight g)
    (hc : ∀ (σ : HilbDual G) (r : AutoRealization σ.rep) v, Continuous (r.form v))
    (hs : ∀ (σ : HilbDual G) (r : AutoRealization σ.rep), r.eval ≠ 0 →
      Nonempty (CuspSupport σ))
    (ht : SpectrumTransfer F n) (hw : WaveTotal F n) :
    WaveObstacle F n := by
  have hp : Sampling (F := F) (n := n) spectral := by
    refine sampling_of_dual (fun σ hσ r hr => ?_)
    obtain ⟨S⟩ := hs σ r hr
    obtain ⟨p⟩ := HasFlath.data σ
    exact samples_spectral r hσ p S
  intro ψ W hW S
  filter_upwards [hw hW S] with b hb C hC
  obtain ⟨r, ha, ha', hg⟩ := hb C hC
  have hg' : MassGap (r.a W) (fun t => r.a' ψ W t ∘ contragredient)
      (1-2*b) (1+2*b) C := by
    rwa [MassGap, mass_contra ha']
  obtain ⟨φ, ⟨σ, x, he, hl⟩, hg''⟩ := ht ha (wave_contra hq ha') hC hg' _ hp
  refine ⟨r, σ, x, φ, he, hl, ?_⟩
  obtain ⟨hσ, _, _, _, w, R, _, rfl⟩ := he
  rwa [← scalar_contra ha' hσ R w (hc σ R w)]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
