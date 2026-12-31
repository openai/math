module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Paint
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Compactness for horizon outcomes
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open scoped ComplexConjugate

variable {k : ℕ} {δ : ℝ} {σ : Measure Trial} {α : Measure ℂ} {τ : Measure (Outcome k)}

theorem endsCt : Continuous (endpoints (k := k)) :=
  ((continuous_apply _).comp continuous_snd).prodMk ((continuous_apply _).comp continuous_snd)

theorem isOpen_bad (k n : ℕ) (ε : ℝ) : IsOpen (bad k n ε) :=
  isOpen_lt continuous_const
    (((continuous_empirical n).comp endsCt).sub
      (Complex.continuous_conj.comp continuous_fst)).norm

def nearEvent (k : ℕ) (δ : ℝ) : Set (Outcome k) := {x | ‖x.1 - 1‖ < δ → shortStep x}

theorem closedNear (k δ) : IsClosed (nearEvent k δ) := by
  unfold nearEvent
  simp_rw [imp_iff_not_or, not_lt, shortStep]
  rw [ofPred_or, ofPred_forall]
  refine IsClosed.union (isClosed_le continuous_const
    (continuous_fst.sub continuous_const).norm) (isClosed_iInter fun f => ?_)
  have cf j : Continuous (fun x : Outcome k => f (x.2 j)) :=
    f.continuous.comp ((continuous_apply _).comp continuous_snd)
  exact isClosed_le (continuous_const.mul (((cf 0).sub (cf 1)).norm.pow 2))
    (continuous_finsetSum _ fun j _ => (cf j).norm.pow _)

def view (j : Fin (k+2)) (x : Outcome k) := (x.1, x.2 j)

theorem ctView (j : Fin (k+2)) : Continuous (view j) :=
  continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)


structure Cloudlet (δ : ℝ) (α : Measure ℂ) (σ : Measure Trial) (τ : Measure (Outcome k)) :
    Prop where
  firstProb : IsProbabilityMeasure α
  secondProb : IsProbabilityMeasure σ
  prob : IsProbabilityMeasure τ
  single (j) : τ.map (view j) = α.prod σ
  near : ∀ᵐ x ∂τ, x ∈ nearEvent k δ

namespace Cloudlet

open MeasureTheory.Langlands Probability.Langlands

variable (h : Cloudlet δ α σ τ)
include h

omit h in
theorem scene {s : Signal} (h : Cloudlet δ s.μ σ τ) : Scene s δ σ τ := by
  let := h.secondProb
  exact ⟨h.prob, fun j => (h.single j).trans prodOrZero_eq_prod.symm, h.near⟩

private theorem fst : τ.fst = α := by
  have := h.secondProb
  rw [← Measure.fst_prod (μ := α) (ν := σ), ← h.single 0,
    Measure.fst, Measure.fst, Measure.map_map measurable_fst (ctView _).measurable]
  rfl

private theorem mark (j) : τ.map (fun x => x.2 j) = σ := by
  have := h.firstProb
  have := h.secondProb
  rw [← Measure.snd_prod (μ := α) (ν := σ), ← h.single j,
    Measure.snd, Measure.map_map measurable_snd (ctView _).measurable]
  rfl

theorem marginals :
    (τ.map endpoints).fst = σ ∧ (τ.map endpoints).snd = σ := by
  rw [Measure.fst, Measure.map_map measurable_fst endsCt.measurable,
    Measure.snd, Measure.map_map measurable_snd endsCt.measurable]
  exact ⟨h.mark _, h.mark _⟩

omit h


variable {S : Set (Measure ℂ)} {T : Set (Measure Trial)}

private theorem tight (cs : IsTightMeasureSet S) (ct : IsTightMeasureSet T) :
    IsTightMeasureSet {τ : Measure (Outcome k) | ∃ α ∈ S, ∃ σ ∈ T, Cloudlet δ α σ τ} := by
  refine IsTightMeasureSet.prodMk (cs.subset ?_) ?_
  · rintro _ ⟨_,⟨_,a,_,_,g⟩,rfl⟩
    rwa [g.fst]
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ct ⊢
  intro ε hp
  obtain ⟨K,c,b⟩ := ct (ε / ↑(k+2)) (ENNReal.div_pos hp.ne' (by simp))
  refine ⟨_, isCompact_pi_infinite (fun _ => c), ?_⟩
  rintro _ ⟨ν,⟨_,_,μ,p,g⟩,rfl⟩
  rw [Measure.snd, Measure.map_apply measurable_snd
    (isCompact_pi_infinite (fun _ => c)).measurableSet.compl]
  have bd j : ν ((fun x => x.2 j) ⁻¹' Kᶜ) ≤ ε / ↑(k+2) := by
    rw [← Measure.map_apply (show Measurable (fun x : Outcome k => x.2 j) from
        (ctView j).snd.measurable) c.measurableSet.compl, g.mark]
    exact b μ p
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun j _ => bd j).trans ?_))
  · intro x hx
    simpa using hx
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (ENNReal.mul_div_cancel (by positivity) (by simp)).le


variable {ι : Type*} {α' : ι → Measure ℂ} {σ' : ι → Measure Trial} {ρ : ι → Measure (Outcome k)}
  {U : Ultrafilter ι}

theorem limit (cs : IsTightMeasureSet S) (ct : IsTightMeasureSet T)
    (e : ∀ᶠ i in (U : Filter ι), α' i ∈ S ∧ σ' i ∈ T ∧ Cloudlet δ (α' i) (σ' i) (ρ i))
    (a : LawLimit α' U α) (b : LawLimit σ' U σ) :
    ∃ τ, LawLimit ρ U τ ∧ Cloudlet δ α σ τ := by
  obtain ⟨τ,l⟩ := LawLimit.of_tight (tight cs ct) (e.mono fun _ ⟨x,y,z⟩ =>
    ⟨z.prob, _,x,_,y,z⟩)
  refine ⟨τ,l,a.prob,b.prob,l.prob,fun j => ?_,?_⟩
  · apply (l.map (ctView j)).unique
    obtain ⟨p,hp,tp⟩ := a.represent
    obtain ⟨q,hq,tq⟩ := b.represent
    refine (LawLimit.of_tendsto
      ((ProbabilityMeasure.continuous_prod.tendsto _).comp (tp.prodMk_nhds tq))).congr ?_
    filter_upwards [hp,hq,e] with i x y z
    rw [z.2.2.single, ← x, ← y]
    rfl
  · rw [ae_iff]
    have lo := l.le_liminf (closedNear k δ).isOpen_compl
    have ez : (fun i => ρ i (nearEvent k δ)ᶜ) =ᶠ[(U : Filter ι)] fun _ => 0 :=
      e.mono fun _ z => ae_iff.mp z.2.2.near
    rw [liminf_congr ez, liminf_const] at lo
    exact le_bot_iff.mp lo


include h in
theorem rect_fixed (e : ∀ᶠ i in (U : Filter ι), Cloudlet δ (α' i) σ (ρ i))
    (l : LawLimit ρ U τ) {u v : Set Trial} (hu : MeasurableSet u) (hv : MeasurableSet v) :
    Tendsto (fun i => (ρ i).real (endpoints ⁻¹' (u ×ˢ v))) U
      (𝓝 (τ.real (endpoints ⁻¹' (u ×ˢ v)))) := by
  have g := (l.map endsCt).real_rect (by
    rw [h.marginals.1, h.marginals.2]
    exact e.mono fun _ z => z.marginals) hu hv
  simpa only [Measure.real, Measure.map_apply endsCt.measurable (hu.prod hv)] using g

end Cloudlet

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
