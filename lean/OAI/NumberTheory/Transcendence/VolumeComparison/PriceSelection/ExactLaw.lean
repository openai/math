module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.ExactSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
import Mathlib.Probability.Independence.InfinitePi
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.FixedUltrafilter
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SelectionCore
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ArchimedeanBound
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov


noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open MeasureTheory ProbabilityTheory Filter Topology PeriodBounds ExactCosts
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped EmbeddingLaw OAI.Analysis.Harmonic

namespace ExactSelection

variable {K : Type} [Field K] [NumberField K]
    {P : Prices K} (p : Press P)

attribute [local instance] Press.prob

-- as in earlier BookProof and FieldComparison.Chimney
local instance : IsProbabilityMeasure (sky K none) :=
  (inferInstance : ∀ v, IsProbabilityMeasure (sky K v)) _

/-! ## Press availability -/

lemma conjugate_twice {t : ℝ} (Q : Thermal t) :
    Q.conjugate.conjugate = Q := by
  apply Thermal.ext
  intro X _ _ L x
  rw [Thermal.conjugate_ρ, Thermal.conjugate_ρ,
    show starRingEnd ℂ ∘ starRingEnd ℂ ∘ x = x from funext fun _ => star_star _]

open NumberField in
/-- Sample independently up to conjugation:
draw a full product, keep just the lesser representative
from each pair, and fill in by conjugation. -/
lemma press [IsTotallyComplex K] (P : Prices K) :
    ∃ p : Press P, ∀ {I : Type} (σ : Seating K I),
      Function.Injective σ → (∀ i j, mirror (σ i) ≠ σ j) → ∀ b,
      MeasurePreserving (fun a i => a (σ i)) (p.law b)
        (Measure.infinitePi (fun i => (P.portion _ (tick_pos b)).law (σ i))) := by
  let e := Finite.equivFin (K →+* ℂ)
  have twice (σ : K →+* ℂ) : mirror (mirror σ) = σ :=
    ComplexEmbedding.involutive_conjugate K σ
  let pick σ := if e (mirror σ) < e σ then mirror σ else σ
  let ν (b) := (P.portion _ (tick_pos b)).law
  let flip (b) σ : Thermal (tick b) → Thermal (tick b) :=
    if e (mirror σ) < e σ then Thermal.conjugate else id
  have mp b σ : MeasurePreserving (flip b σ) (ν b (pick σ)) (ν b σ) := by
    unfold flip pick
    split
    · exact ⟨Thermal.continuous_conjugate.measurable,
        ((P.portion _ _).mirror _).trans (congrArg (ν b) (twice _))⟩
    · exact MeasurePreserving.id _
  let read b (a : Stockpile K b) σ := flip b σ (a (pick σ))
  have m b : Measurable (read b) := measurable_pi_iff.mpr fun σ =>
    (mp b σ).measurable.comp (measurable_pi_apply _)
  refine ⟨{
    law b := (Measure.infinitePi (ν b)).map (read b)
    prob b := (Measure.isProbabilityMeasure_map_iff (m b).aemeasurable).2 inferInstance
    marginal b σ := MeasurePreserving.map_of_comp
      ((mp b σ).comp (measurePreserving_eval_infinitePi (ν b) (pick σ)))
      (measurable_pi_apply _) (m b)
    coherent b := ?_ }, ?_⟩
  · refine eventually_all.mpr fun σ => (ae_map_iff (m b).aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply _)
        (Thermal.continuous_conjugate.measurable.comp (measurable_pi_apply _)))).mpr
          (.of_forall fun a => ?_)
    have ne : mirror σ ≠ σ := IsTotallyComplex.complexEmbedding_not_isReal σ
    unfold read flip pick
    rw [twice]
    rcases lt_or_gt_of_ne (e.injective.ne ne) with h | h
    · simp [h, h.not_gt, conjugate_twice]
    · simp [h, h.not_gt]
  · intro I σ inj sep b
    refine MeasurePreserving.map_of_comp ?_
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)) (m b)
    have one : Function.Injective (pick ∘ σ) := by
      intro i j h
      change pick (σ i) = pick (σ j) at h
      unfold pick at h
      split_ifs at h
      · exact inj ((ComplexEmbedding.involutive_conjugate K).injective h)
      · exact (sep i j h).elim
      · exact (sep j i h.symm).elim
      · exact inj h
    let cut (a : Stockpile K b) (i) := a (pick (σ i))
    have pull : MeasurePreserving cut (Measure.infinitePi (ν b))
        (Measure.infinitePi fun i => ν b (pick (σ i))) :=
      ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply _,
        Measure.map_infinitePi_infinitePi_of_inj one⟩
    let f (i) := flip b (σ i)
    change MeasurePreserving ((fun a i => f i (a i)) ∘ cut) _ _
    refine MeasurePreserving.comp ⟨measurable_pi_iff.mpr fun i =>
      (mp b (σ i)).measurable.comp (measurable_pi_apply _), ?_⟩ pull
    rw [Measure.infinitePi_map_pi _ (f := f) (fun i => (mp b _).measurable)]
    exact congrArg Measure.infinitePi (funext fun i => (mp b _).map_eq)

/-! ## Unconditioned draw -/

local instance fieldProb (P : Prices K) (b) : IsProbabilityMeasure (fieldLaw P b) := by
  change IsProbabilityMeasure ((sky K none) ⊗ₘ FieldComparison.archKernel (P.portion _ (tick_pos b)))
  infer_instance

abbrev take {b} (z : Stockpile K b × (K →+* ℂ)) : Stub K b :=
  (z.2, z.1 z.2)

lemma meas_take {b} : Measurable (take (K := K) (b := b)) :=
  measurable_from_prod_countable_left fun σ =>
    measurable_const.prodMk (measurable_pi_apply σ)

lemma take_mp (b) :
    MeasurePreserving take ((p.law b).prod (sky K none)) (fieldLaw P b) := by
  suffices h : MeasurePreserving (take ∘ Prod.swap) ((sky K none).prod (p.law b)) (fieldLaw P b)
    from h.comp Measure.measurePreserving_swap
  have me := meas_take (K := K) (b := b) |>.comp measurable_swap
  refine ⟨me, Measure.ext fun s hs => ?_⟩
  change _ = ((sky K none) ⊗ₘ FieldComparison.archKernel (P.portion _ (tick_pos b))) s
  rw [Measure.map_apply me hs, Measure.prod_apply (me hs), Measure.compProd_apply hs]
  exact lintegral_congr fun σ =>
    (p.marginal b σ).measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

/-! ## Admissibility guard -/

open FlagTests

lemma file_aux [Optics] {s : Set RPlace} (D : Roof K s) (hs : none ∈ s)
    (fit : ∀ b, (D.sheet _ (tick_pos b)).joint none hs = fieldLaw P b) :
    Nonempty (Backroom P p) := by
  classical
  obtain ⟨l⟩ := Optics.select D none hs
  let pass (b) (a : Stockpile K b) := ∀ σ, a σ ∈ l.good (tick b) (tick b)
  let ok (b) (a : Stockpile K b) :=
    (∀ σ, a σ ∈ ((P.portion _ (tick_pos b)).law σ).support) ∧
    a ∈ (p.law b).support ∧
    ∀ σ, a (mirror σ) = (a σ).conjugate
  have ho b : ∀ᵐ a ∂(p.law b), ok b a := by
    unfold ok
    rw [eventually_and, eventually_and, eventually_all]
    exact ⟨fun σ => (p.marginal b σ).quasiMeasurePreserving.tendsto_ae Measure.support_mem_ae,
      Measure.support_mem_ae, p.coherent b⟩
  refine ⟨⟨fun b a => pass b a ∧ ok b a, ?_, ?_⟩⟩
  · intro ε he
    let u := ((Module.finrank ℚ K : ℝ)⁻¹) / 2
    have xp : 0 < (Module.finrank ℚ K : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
    have up : 0 < u := half_pos xp
    have mass := l.mass atTop tick tick tick_pos tick_pos tick_tendsto ⟨1, by simp⟩
    simp only [fit] at mass
    have hm := (ENNReal.tendsto_toReal (by simp)).comp mass
    rw [ENNReal.toReal_one] at hm
    filter_upwards [hm.eventually_const_lt (sub_lt_self _ (mul_pos he up))] with b hb
    have h : HP (fieldLaw P b) (ε * u) (fun z => z.2 ∈ l.good (tick b) (tick b)) :=
      (HP.success_iff (measurable_snd <| l.measurable _ _)).mpr hb.le
    have cut := (h.pull (take_mp p b)).split_prod up
    rw [mul_div_cancel_right₀ _ up.ne'] at cut
    refine (cut.mono ?_).and_ae (ho b)
    intro a ha σ
    have hu : u < (sky K none).real {σ} := by
      rw [measureReal_def, sky_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact half_lt_self xp
    by_contra hn
    exact hu.not_ge ((measureReal_mono (Set.singleton_subset_iff.mpr hn)).trans ha.bound)
  · intro U free v hv
    let f b := if ok b (v b) then v b else (ho b).exists.choose
    have hf b : ok b (f b) := by
      unfold f
      split
      · assumption
      · exact (ho b).exists.choose_spec
    have eqn : ∀ᶠ b in U, f b = v b := hv.mono fun _ h => ite_eq_left h.2
    have paid : ∀ᶠ b in U, pass b (f b) := by
      filter_upwards [hv, eqn] with b hb e
      exact e.symm ▸ hb.1
    -- as in earlier Printing.print (Matches.arch inlined)
    let book : Book P U := {
      free := free
      oil σ b := f b σ
      support σ b := (hf b).1 σ
      mirror σ b := (hf b).2.2 σ
      flagTemplateLaws σ side := l.flagTemplateLaws _ ValuationType.armed_arch
        (paid.mono fun _ hb => ⟨_, hb σ, fun _ _ => rfl⟩)
      melt w σ side := Ceiling.matchedTemperature D _ (l.ceiling _
        (paid.mono fun _ hb => ⟨_, hb σ, fun _ _ => rfl⟩)) rfl
    }
    exact ⟨book, fun b => (hf b).2.1, eqn.mono fun _ h => congrFun h⟩

lemma file [FieldComparison.CentroidCosts] [Optics] : Nonempty (Backroom P p) :=
  file_aux p (FieldComparison.vent P) rfl (fun _ => rfl)

/-! ## Conditioning on packets -/

variable {I Θ : Type} [MeasurableSpace Θ]
    {packet : I → Set (K →+* ℂ)} {μ : Measure Θ}

lemma spools_prob (h : Positive packet) (i) : IsProbabilityMeasure (spools packet i) :=
  cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp (h i)).1.ne'

lemma draws (pos : Positive packet) (b : ℕ) (i : I) :
    fieldLaw P b (Prod.fst ⁻¹' packet i) = sky K none (packet i) ∧
    MeasurePreserving (fun z => seats z i) ((p.law b).prod (seated packet))
      ((fieldLaw P b)[|Prod.fst ⁻¹' (packet i)]) ∧
    ∀ {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ],
      MeasurePreserving (fun z => (seats z.1 i, z.2)) (joint packet μ p b)
        (((fieldLaw P b).prod μ)[|(Prod.fst ∘ Prod.fst) ⁻¹' (packet i)]) := by
  have := spools_prob pos
  let e : Set (Stub K b) := Prod.fst ⁻¹' packet i
  have m := (Set.to_countable (packet i)).measurableSet
  have me : MeasurableSet e := measurable_fst m
  have cost : fieldLaw P b e = sky K none (packet i) := by
    rw [← (take_mp p b).measure_preimage me.nullMeasurableSet]
    exact measurePreserving_snd.measure_preimage m.nullMeasurableSet
  have hp : MeasurePreserving take ((p.law b).prod (spools packet i)) ((fieldLaw P b)[|e]) := by
    rw [spools, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_right, cost]
    apply MeasurePreserving.smul_measure
    simpa [show take ⁻¹' e = Set.univ (α := Stockpile K b) ×ˢ packet i from
      Set.ext fun _ => (and_iff_right (Set.mem_univ _)).symm,
      ← Measure.prod_restrict] using
      (take_mp p b).restrict_preimage me
  have h := hp.comp ((MeasurePreserving.id _).prod (measurePreserving_eval_infinitePi (spools packet) i))
  refine ⟨cost, h, ?_⟩
  intro A _ μ _
  have eqn : ((fieldLaw P b)[|e]).prod μ = ((fieldLaw P b).prod μ)[|Prod.fst ⁻¹' e] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
      measurePreserving_fst.measure_preimage me.nullMeasurableSet, Measure.restrict_prod_eq_prod_univ,
      Set.prod_univ]
  change MeasurePreserving _ _ ((fieldLaw P b).prod μ)[|Prod.fst ⁻¹' e]
  rw [← eqn]
  exact h.prod (MeasurePreserving.id μ)

lemma seats_good (h : Positive packet) (i) :
    ∀ᵐ s ∂(seated packet), s i ∈ packet i := by
  have := spools_prob h
  exact (measurePreserving_eval_infinitePi (spools packet) i).quasiMeasurePreserving.tendsto_ae
    (ae_cond_mem (Set.to_countable _).measurableSet)

section

variable [Finite I] [IsProbabilityMeasure μ]

lemma passes_hp (h : Positive packet) {t : Test K I Θ} {b : ℕ} {r : ℝ}
    (risk : Risk P packet μ t b r) :
    HP (joint packet μ p b) (Nat.card I * r) (fun z => ∀ i, t b i (seats z.1 i) z.2) := by
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  refine HP.all_const fun i => ?_
  obtain ⟨cost, -, angle⟩ := draws p h b i
  let ν := (fieldLaw P b).prod μ
  let E : Set (Stub K b × Θ) := Prod.fst ⁻¹' (Prod.fst ⁻¹' packet i)
  have m : MeasurableSet (Prod.fst ⁻¹' packet i : Set (Stub K b)) :=
    measurable_fst (Set.to_countable _).measurableSet
  have price : ν E = sky K none (packet i) :=
    (measurePreserving_fst.measure_preimage m.nullMeasurableSet).trans cost
  suffices cut : HP ν[|E] r (fun z => t b i z.1 z.2) from cut.pull (angle μ)
  rw [HP, measureReal_def, cond_apply (measurable_fst m), price, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  refine (inv_mul_le_iff₀ (h i)).mpr ?_
  change ν.real (E ∩ {z | ¬ t b i z.1 z.2}) ≤ _
  refine (measureReal_mono ?_).trans (risk i).bound
  exact fun _ hz hi => hz.2 (hi hz.1)

lemma win_hp (h : Positive packet) (ref : Option I) {τ : ℝ} (ht : 0 < τ)
    {t : Test K I Θ} {b : ℕ} {r : ℝ} (risk : Risk P packet μ t b r) :
    HP (joint packet μ p b) (loss ref τ r) (ranWon packet μ ref τ t b) := by
  have := spools_prob h
  have all := passes_hp p h risk
  have cut := (all.split_prod ht).pull (measurePreserving_fst (ν := μ))
  have valid : ∀ᵐ z ∂(joint packet μ p b), ∀ i, (seats z.1 i).1 ∈ packet i :=
    eventually_all.mpr fun i =>
      (measurePreserving_snd.comp measurePreserving_fst).quasiMeasurePreserving.tendsto_ae
        (seats_good h i)
  cases ref with
  | none =>
    simp only [loss, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact (cut.and_ae valid).mono fun _ hz =>
      ⟨hz.2, fun _ => hz.1, fun _ => by simp⟩
  | some j =>
    exact ((cut.and all).and_ae valid).mono fun _ hz =>
      ⟨hz.2, by simp, fun _ _ => ⟨hz.1.1.mono (fun _ hw => hw _), hz.1.2⟩⟩

lemma win_meas (ref : Option I) (τ : ℝ) (t : Test K I Θ) (b : ℕ)
    (c : Clear packet t b) : MeasurableSet {z | ranWon packet μ ref τ t b z} := by
  let Z := Stockpile K b × Seating K I
  have m i : Measurable (fun z : Z => seats z i) :=
    meas_take.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let valid (z : Z) := ∀ i, (seats z i).1 ∈ packet i
  have mv : Measurable valid := .forall fun i =>
    measurableSet_setOfPred.mp ((m i).fst (Set.to_countable _).measurableSet)
  let good (i) (z : Z × Θ) := ¬ ((seats z.1 i).1 ∈ packet i ∧ ¬ t b i (seats z.1 i) z.2)
  have mg i : Measurable (good i) :=
    .not <| measurableSet_setOfPred.mp ((((m i).comp measurable_fst).prodMk measurable_snd) (c i))
  let all (z : Z × Θ) := ∀ i, good i z
  have ma : Measurable all := .forall mg
  let cap (e : Z × Θ → Prop) z := HP μ τ (fun θ => e (z, θ))
  have mc e (me : Measurable e) : Measurable (cap e) :=
    measurableSet_setOfPred.mp <| measurableSet_le
      (measurable_measure_prodMk_left (ν := μ) me.setOf.compl).ennreal_toReal measurable_const
  let event (z : Z × Θ) := valid z.1 ∧ (ref = none → cap all z.1) ∧
    ∀ j, ref = some j → cap (good j) z.1 ∧ all z
  have eqn : ranWon packet μ ref τ t b = event := by
    funext z
    apply propext
    constructor
    · intro h
      simp only [event, cap, all, good, h.valid, true_and, not_not]
      exact ⟨h.valid, h.all, h.one⟩
    · intro h
      have hv : valid z.1 := h.1
      simp only [event, cap, all, good, show ∀ i, (seats z.1 i).1 ∈ packet i from hv,
        true_and, not_not] at h
      exact ⟨h.1, h.2.1, h.2.2⟩
  rw [eqn]
  exact measurableSet_setOfPred.mpr ((mv.comp measurable_fst).and
    ((measurable_const.imp ((mc all ma).comp measurable_fst)).and (.forall fun j =>
      measurable_const.imp (((mc _ (mg j)).comp measurable_fst).and ma))))

end

/-! ## Extracting the book from the guard -/

variable {p} {U : Ultrafilter ℕ}

/-- Data of proposed sample sequence in its final form. -/
structure Clip {P : Prices K} (p : Press P)
    (I Θ : Type) (U : Ultrafilter ℕ) where
  page : Book P U
  stock (b) : (fun σ => page.oil σ b) ∈ (p.law b).support
  seat : Seating K I
  phase : ℕ → Θ

omit [MeasurableSpace Θ] in
abbrev Clip.sample (d : Clip p I Θ U) (b : ℕ) : Run K I Θ b :=
  ((fun σ => d.page.oil σ b, d.seat), d.phase b)

omit [MeasurableSpace Θ] in
lemma clip [Finite I] (room : Backroom P p)
    (free : U.toFilter ≤ atTop) (z : ∀ b, Run K I Θ b)
    (guard : ∀ᶠ b in U, room.guard b (z b).1.1) :
    ∃ d : Clip p I Θ U, ∀ᶠ b in U, d.sample b = z b := by
  obtain ⟨q, eqn⟩ : ∃ q, ∀ᶠ b in U, q = (z b).1.2 :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨page, stock, he⟩ := room.file U free (fun b => (z b).1.1) guard
  refine ⟨⟨page, stock, q, fun b => (z b).2⟩, ?_⟩
  filter_upwards [he, eqn] with b hb qe
  exact Prod.ext (Prod.ext (funext hb) qe) rfl

lemma lock_clip [Finite I]
    (prob : ∀ b, IsProbabilityMeasure (joint packet μ p b))
    (room : Backroom P p) (free : U.toFilter ≤ atTop)
    (G : ℕ → ∀ b, Run K I Θ b → Prop)
    (h : ∀ n, ∀ᶠ b in U, HP (joint packet μ p b) (15/16)
      (fun z => G n b z ∧ room.guard b z.1.1)) :
    ∃ d : Clip p I Θ U, ∃ᶠ n in atTop, ∀ᶠ b in U, G n b (d.sample b) := by
  obtain ⟨z, hz⟩ := lock_ultra U free (joint packet μ p)
    (fun b n z => G n b z ∧ room.guard b z.1.1)
    (by norm_num : (15:ℝ)/16 < 1) h
  obtain ⟨_, hn⟩ := hz.exists
  obtain ⟨d, eq⟩ := clip room free z (hn.mono fun _ h => h.2)
  exact ⟨d, hz.mono fun n hn => (hn.and eq).mono fun _ h => h.2.symm ▸ h.1.1⟩

/-! ## The laws of the success bit record -/

open Lockwork

structure Slip (packet : I → Set (K →+* ℂ)) (μ : Measure Θ)
    (ref : Option I) (τ : ℝ) (U : Ultrafilter ℕ)
    (p : Press P) (t : ℕ → Test K I Θ) (r : ℝ)
    extends Charts (joint packet μ p) (recordWin packet μ ref τ t) U where
  prob (b) : IsProbabilityMeasure (joint packet μ p b)
  measurable (b) : Measurable (recordWin packet μ ref τ t b)
  bare : ref = none → ∀ (b : ℕ) (θ : Θ), MeasurePreserving
    (fun z => recordWin packet μ ref τ t b (z, θ))
    ((p.law b).prod (seated packet)) (law b).toMeasure
  bound (n : ℕ) : HP lim.toMeasure (loss ref τ r) (fun x => x n = true)

section

variable {ref : Option I} {τ : ℝ} {t : ℕ → Test K I Θ} {r : ℝ}
    (s : Slip packet μ ref τ U p t r)

def slip (x : PrintRun P packet μ ref τ U p t r)
    (prob : ∀ b, IsProbabilityMeasure (joint packet μ p b)) :
    Slip packet μ ref τ U p t r :=
  ⟨⟨x.law, x.lim, x.spec, x.weak, fun b => (x.measurable b).aemeasurable⟩,
    prob, x.measurable, x.bare, x.bit_hp⟩

lemma joint_prob [IsProbabilityMeasure μ] (h : Positive packet) (b : ℕ) :
    IsProbabilityMeasure (joint packet μ p b) := by
  have := spools_prob h
  unfold joint seated
  infer_instance

lemma get_slip [Finite I] [IsProbabilityMeasure μ] (h : Positive packet)
    (hc : ∀ n b, Clear packet (t n) b)
    (hr : ∀ n, ∀ᶠ b in U, Risk P packet μ (t n) b r) (ht : 0 < τ) :
    Nonempty (Slip packet μ ref τ U p t r) := by
  classical
  have := spools_prob h
  let m := joint packet μ p
  have prob : ∀ b, IsProbabilityMeasure (m b) := joint_prob h
  let x := recordWin packet μ ref τ t
  have meas b : Measurable (x b) := by
    refine measurable_pi_iff.mpr fun n => ?_
    have hw := win_meas (μ := μ) ref τ (t n) b (hc n b)
    -- piecewise constant
    have g : Measurable (fun z => if ranWon packet μ ref τ (t n) b z then true else false) :=
      measurable_const.ite hw measurable_const
    simpa [x, recordWin] using g
  obtain ⟨c⟩ := charted (μ := m) (U := U) (fun b => (meas b).aemeasurable)
  refine ⟨⟨c, prob, meas, ?_, c.marginal (fun n => (hr n).mono fun _ hb =>
    (win_hp p h ref ht hb).mono fun _ hw => decide_eq_true hw)⟩⟩
  rintro rfl b θ
  have fill (z : Run K I Θ b) : x b (z.1, θ) = x b z := by
    funext n
    have flip {u v : Θ} (w : ranWon packet μ none τ (t n) b (z.1, u)) :
        ranWon packet μ none τ (t n) b (z.1, v) :=
      ⟨w.valid, w.all, fun _ => by simp⟩
    exact decide_eq_decide.mpr ⟨flip, flip⟩
  let y (v : Stockpile K b × Seating K I) := x b (v, θ)
  have pull : MeasurePreserving Prod.fst (m b) ((p.law b).prod (seated packet)) :=
    measurePreserving_fst
  have my : Measurable y := (meas b).comp (measurable_id.prodMk measurable_const)
  rw [c.spec]
  change MeasurePreserving y _ ((m b).map (x b))
  refine ⟨my, ?_⟩
  rw [← pull.map_eq, Measure.map_map my measurable_fst, show y ∘ Prod.fst = x b from
    funext fill]

/-! ## Cylinder feasibility and certifying print runs -/

private def cyl (a : bits) (J : Finset ℕ) : Set bits :=
  {y | ∀ i ∈ J, y i = a i}

private lemma cyl_clopen (a : bits) (J : Finset ℕ) : IsClopen (cyl a J) := by
  have hi : Continuous (fun y : bits => fun i : J => y i) :=
    continuous_pi fun _ => continuous_apply _
  simpa [cyl,Set.preimage] using
    ((isClopen_discrete {g | ∀ i : J, g i = a i}).preimage hi)

private lemma cyl_money {a} (ha : a ∈ s.lim.toMeasure.support) (J : Finset ℕ) :
    0 < s.lim.toMeasure.real (cyl a J) :=
  ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall a).mp ha _
      ((cyl_clopen a J).isOpen.mem_nhds fun _ _ => rfl)).ne'
    (measure_ne_top _ _)

lemma Slip.feas_pos
    {a} (ha : a ∈ s.lim.toMeasure.support) (J : Finset ℕ)
    (X : ∀ b, Run K I Θ b → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in U, HP (joint packet μ p b) ε (X b)) :
    ∀ᶠ b in U,
      let Z := {z | X b z ∧ ∀ i ∈ J, recordWin packet μ ref τ t b z i = a i}
      Z.Nonempty ∧ 0 < (joint packet μ p b).real Z := by
  have := s.prob
  obtain ⟨e, pos, lt⟩ := exists_between (cyl_money s ha J)
  filter_upwards [h e pos, (s.ev _ (cyl_clopen a J)).eventually_const_lt lt]
    with b hb he
  intro Z
  have hdiff := (sub_pos.mpr (hb.bound.trans_lt he)).trans_le
    (le_measureReal_sdiff (measure_ne_top _ _))
  have cost : 0 < (joint packet μ p b).real Z :=
    hdiff.trans_le (measureReal_mono fun _ hz => ⟨not_not.mp hz.2,hz.1⟩)
  exact ⟨nonempty_of_measureReal_ne_zero cost.ne', cost⟩

def Slip.certify (d : Clip p I Θ U) (a : bits)
    (ha : a ∈ s.lim.toMeasure.support) (freq : ∃ᶠ n in atTop, a n = true)
    (ok : ∀ n, ∀ᶠ b in U, a n = true ↔
      ranWon packet μ ref τ (t n) b (d.sample b)) :
    PrintRun P packet μ ref τ U p t r where
  page := d.page
  in_stock := d.stock
  seat := d.seat
  here i := by
    obtain ⟨n, hn⟩ := freq.exists
    obtain ⟨_, hb⟩ := (ok n).exists
    exact (hb.mp hn).valid i
  phase := d.phase
  record := a
  law := s.law
  spec := s.spec
  measurable := s.measurable
  bare := s.bare
  lim := s.lim
  weak := s.weak
  clopen := s.cl
  bit_hp := s.bound
  freq_hp := bits_frequent s.bound
  frequent := freq
  support := ha
  money := cyl_money s ha
  feasible J X h := (s.feas_pos ha J X h).mono fun _ h => h.1
  realized := ok

/-! ## Getting a record through shadows -/

def Slip.near (n b : ℕ) (z : Run K I Θ b) : Prop :=
  recordWin packet μ ref τ t b z ∈ shadow s.lim.toMeasure.support n

lemma Slip.cheap (n : ℕ) :
    ∀ᶠ b in U, HP (joint packet μ p b) (1/16) (s.near n b) :=
  s.shadow_hp _
    ((HP.zero_iff.mpr (eventually_mem_set.mpr Measure.support_mem_ae)).bound.trans_lt
      (by norm_num)) n

def Slip.hit (n b : ℕ) (z : Run K I Θ b) : Prop :=
  ranWon packet μ ref τ (t n) b z ∧ s.near n b z

lemma deepen {ν : Measure bits} {x : bits}
    (h : ∃ᶠ n in atTop, x ∈ shadow ν.support n) : x ∈ ν.support := by
  obtain ⟨g, mono, hg⟩ := extraction_of_frequently_atTop h
  choose y hy eqn using hg
  have t : Tendsto y atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr'
      ((mono.tendsto_atTop.eventually (eventually_ge_atTop i)).mono fun _ hn =>
        pre_eq.mp (eqn _) i hn)
  exact Measure.isClosed_support.mem_of_tendsto t (.of_forall hy)

lemma Slip.read (d : Clip p I Θ U)
    (hits : ∃ᶠ n in atTop, ∀ᶠ b in U, s.hit n b (d.sample b)) :
    ∃ y : PrintRun P packet μ ref τ U p t r,
      y.page = d.page ∧ y.seat = d.seat ∧ y.phase = d.phase ∧
        ∀ n, (∀ᶠ b in U, s.hit n b (d.sample b)) → y.record n = true := by
  classical
  let f b := recordWin packet μ ref τ t b (d.sample b)
  let a := (U.map f).lim
  have tend : Tendsto f U (𝓝 a) := (U.map _).le_nhds_lim
  have sup : a ∈ s.lim.toMeasure.support :=
    deepen (hits.mono fun n hn => (shadow_clopen _ n).isClosed.mem_of_tendsto tend
      (hn.mono fun _ hb => hb.2))
  have pass n : ∀ᶠ b in U, a n = true ↔ ranWon packet μ ref τ (t n) b (d.sample b) := by
    have eq : ∀ᶠ b in U, a n = f b n :=
      (tendsto_pi_nhds.mp tend n) (by rw [nhds_discrete]; exact Eq.refl _)
    exact eq.mono fun _ e => e ▸ decide_eq_true_iff
  have mark n (hn : ∀ᶠ b in U, s.hit n b (d.sample b)) : a n = true := by
    obtain ⟨_, ok, hb⟩ := ((pass n).and hn).exists
    exact ok.mpr hb.1
  exact ⟨s.certify d a sup (hits.mono mark) pass, rfl,rfl,rfl,mark⟩

end

/-! ## Selection -/

variable (p) [Finite I] [IsProbabilityMeasure μ]

lemma bonus (room : Backroom P p) (h : Positive packet)
    {U : Ultrafilter ℕ} (free : U.toFilter ≤ atTop)
    {t : ℕ → Test K I Θ} (hc : ∀ n b, Clear packet (t n) b)
    {r : ℝ} (hr : ∀ n, ∀ᶠ b in U, Risk P packet μ (t n) b r)
    {ref : Option I} {τ : ℝ} (ht : 0 < τ) (hl : loss ref τ r ≤ 1 / 2)
    {e : ℕ → Test K I Θ} {s : ℝ}
    (he : ∀ n, ∀ᶠ b in U, Risk P packet μ (e n) b s)
    (hs : (Nat.card I : ℝ) * s ≤ 1 / 8) :
    ∃ x : PrintRun P packet μ ref τ U p t r,
      ∃ᶠ n in atTop, x.record n = true ∧
        ∀ i, ∀ᶠ b in U, HP μ (1/2) (e n b i (x.seat i, x.page.oil (x.seat i) b)) := by
  have := spools_prob h
  obtain ⟨c⟩ := get_slip (p := p) (ref := ref) h hc hr ht
  let G n b z := c.hit n b z ∧ ranWon packet μ none (1/2) (e n) b z
  obtain ⟨d, freq⟩ := lock_clip c.prob room free G (by
    intro n
    filter_upwards [hr n, c.cheap n, he n, (room.safe (1/8) (by norm_num)).filter_mono free]
      with b hb cheap eb gb
    have joint_hit := (win_hp p h ref ht hb).and cheap
    refine ((joint_hit.and (win_hp p h none (by norm_num : (0:ℝ) < 1/2) eb)).and
      (gb.pull (measurePreserving_fst.comp measurePreserving_fst))).weaken ?_
    suffices loss (none : Option I) (1/2) s ≤ 1/4 by linarith
    simp [loss]
    linarith)
  obtain ⟨y, page, seat, _, mark⟩ := c.read d (freq.mono fun _ h => h.mono fun _ => And.left)
  refine ⟨y, freq.mono fun n hn => ⟨mark n (hn.mono fun _ => And.left), ?_⟩⟩
  rw [page, seat]
  exact fun i => hn.mono fun _ hb => (hb.2.all rfl).mono fun _ hz => hz i

lemma serve (room : Backroom P p) (h : Positive packet) : Service P packet μ p where
  prob := joint_prob h
  measurable := win_meas
  win ref _ _ _ _ ht risk := win_hp p h ref ht risk
  pick free _ c _ hr _ _ ht hl := by
    obtain ⟨x, _⟩ := bonus p room h free c hr ht hl (e := fun _ _ _ _ _ => True) (s := 0)
      (fun _ => .of_forall fun _ _ => HP.of_forall (fun _ _ => trivial) (by simp))
      (by simp)
    exact ⟨x⟩
  bonus free _ c _ hr _ _ ht hl _ _ he hs := bonus p room h free c hr ht hl he hs

public theorem Engine.of_prerequisites [FieldComparison.CentroidCosts] [Optics] : Engine where
  available P := ⟨(press P).choose⟩
  service h _ _ p := serve p (file p).some h
  backroom p := file p

end ExactSelection

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
