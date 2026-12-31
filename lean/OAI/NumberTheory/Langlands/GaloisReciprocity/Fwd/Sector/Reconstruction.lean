module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Bessel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Feature
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.TangentLens

/-!
# Last sector step

A finale gives empirical accuracy both on an independent pair
(marked with the horizon response) and at every aperture. Finite
dimensionality gives a sphere-valued feature representation for a
limiting empirical kernel. Apply it at once on all pairs by a.e.
pairwise uniqueness of the in-probability limit, then recode.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector


open ArithmeticIntersections
open scoped ComplexConjugate

private theorem in_prob {Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : ℕ → Ω → ℂ} {y : Ω → ℂ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, μ.real {ω | ε < ‖x n ω - y ω‖} ≤ ε) :
    TendstoInMeasure μ x atTop y := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε he
  refine tendsto_order.mpr
    ⟨fun _ hl => .of_forall fun _ => hl.trans_le measureReal_nonneg, fun z hz => ?_⟩
  obtain ⟨a,ap,h'⟩ := exists_between (lt_min he hz)
  filter_upwards [h a ap] with n hn
  refine lt_of_le_of_lt ?_ (h'.trans_le (min_le_right ..))
  exact (measureReal_mono (fun ω hω => show a < _ from
    (h'.trans_le (min_le_left ..)).trans_le hω)).trans hn

private theorem identify {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : ℕ → Ω → ℂ} {y z : Ω → ℂ} {u : ℕ → ℕ}
    (h : TendstoInMeasure μ x atTop y) (hu : Tendsto u atTop atTop)
    (he : ∀ᵐ ω ∂μ, Tendsto (fun n => x (u n) ω) atTop (𝓝 (z ω))) : z =ᵐ[μ] y := by
  obtain ⟨v,hv,e⟩ := (h.comp hu).exists_seq_tendsto_ae
  filter_upwards [he, e] with ω hw hw'
  exact tendsto_nhds_unique (hw.comp hv.tendsto_atTop) hw'


private theorem good_exists {s : Signal} (h : s.Valid) : s.good.Nonempty := by
  have := h.prob
  have t := h.horizon 0 1 zero_lt_one (fun _ => 1) continuous_const ⟨1, by simp⟩
  simp only [integral_const, probReal_univ, one_smul, sub_zero, mul_one] at t
  obtain ⟨n,hn⟩ := (t.eventually (lt_mem_nhds zero_lt_one)).exists
  have nonempty : s.primes 0 1 n ≠ ∅ := fun e => by rw [e, Finset.sum_empty] at hn; exact lt_irrefl _ hn
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
  exact ⟨p, ((s.mem_primes ..).mp hp).1⟩

variable {R : Arith} {P : PrimePlaces R} {s : Signal} {L : ℝ}
    {q : Probe L} {T : ℕ → SlotTape R L Trial} {σ : Measure Trial} {k : ℕ} {τ : Measure (Outcome k)}
    {r : ℕ → ℕ}

private theorem diagonal (h : Finale s P q T σ τ r)
    (hs : s.Valid) (hp : P.ValidOn s.good) :
    TendstoInMeasure σ (fun n x => empirical (r n) x x) atTop (fun _ => (1 : ℂ)) := by
  have v := h.valid 0
  have := v.prob
  obtain ⟨p,hp'⟩ := good_exists hs
  have := hp.spec hp'
  obtain ⟨B,hb⟩ := exists_small v.bw v.width_pos
  obtain ⟨C,d,read⟩ := SlotTape.exists_reads hp' 0 hb
  have le : B ≤ C := by
    have e : pitch B p 0 = B := by ext <;> simp [pitch]
    exact e.ge.trans read.pitch_le
  have m := v.markAt_mono hp' le read.tgt read.pos
  have hd : Measurable (fun x : Trial => (x,x)) := (measurable_id.prodMk (measurable_id' (α := Trial)))
  have e : (T 0).lensPair P p d B C = ((T 0).markAt P p d B).map (fun x => (x,x)) hd := by
    refine PMeter.pair_unique ?_ ?_
    · exact (PMeter.fst_map_pair measurable_id measurable_id).trans (PMeter.map_id ..)
    · exact le_trans ((PMeter.snd_map_pair measurable_id measurable_id).trans (PMeter.map_id ..)).le m
  apply in_prob
  intro ε he
  filter_upwards [h.localLaw 0 _ _ _ _ _ read ε he] with n hn
  rw [e, PMeter.law_map, v.markAt_law hp' hb read.pos, hs.zero p hp', Measure.real,
    Measure.map_apply hd (isOpen_error ..).measurableSet] at hn
  exact hn

open Feature

section

variable {d : ℕ} {M : Set (EuclideanSpace ℂ (Fin d))} {f : Trial → M} {u : ℕ → ℕ} {E : Set Trial}
    (h : Finale s P q T σ τ r) (hf : Measurable f) (hu : Tendsto u atTop atTop)
    (hE : E ∈ ae σ)
    (ht : ∀ x ∈ E, ∀ y ∈ E, Tendsto (fun n => empirical (r (u n)) x y)
        atTop (𝓝 (inner ℂ (f x).val (f y).val)))
include h hf hu hE ht

omit h hf hu hE ht in
private theorem mkern :
    Measurable (fun z : M × M => inner ℂ z.1.val z.2.val) :=
  ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd) : Continuous (fun z : M × M => inner ℂ z.1.val z.2.val)).measurable


private theorem law :
    ((σ.map f).prod (σ.map f)).map (fun z => inner ℂ z.1.val z.2.val) = s.μ := by
  obtain ⟨δ,_,c⟩ := h.scene
  have := c.prob
  have := (h.valid 0).prob
  have me : Measurable (endpoints (k := k)) :=
    ((measurable_pi_apply _).comp measurable_snd).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  have sub : ∀ᵐ x ∂τ, endpoints x ∈ E ×ˢ E := by
    apply ae_of_ae_map me.aemeasurable
    rw [h.iid]
    exact (ae_of_ae_map measurable_fst.aemeasurable (by simpa using hE)).and
      (ae_of_ae_map measurable_snd.aemeasurable (by simpa using hE))
  have eq : (fun x : Outcome k =>
      inner ℂ (f (endpoints x).1).val (f (endpoints x).2).val) =ᵐ[τ] fun x => conj x.1 :=
    identify (x := fun n x => empirical (r n) (endpoints x).1 (endpoints x).2)
      (in_prob h.sky) hu (sub.mono fun _ hx => ht _ hx.1 _ hx.2)
  have fst : τ.map Prod.fst = s.μ := by
    have m : Measurable (fun x : Outcome k => (x.1,x.2 0)) :=
      measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
    exact (Measure.map_map measurable_fst m).symm.trans (by rw [c.single_eq_prod]; simp)
  rw [Measure.map_prod_map σ σ hf hf, ← Measure.prod_swap (μ := σ) (ν := σ), ← h.iid,
    Measure.map_map measurable_swap me, Measure.map_map (hf.prodMap hf) (measurable_swap.comp me),
    Measure.map_map mkern ((hf.prodMap hf).comp (measurable_swap.comp me)), ← fst]
  apply Measure.map_congr
  filter_upwards [eq] with x hx
  rw [← inner_conj_symm] at hx
  exact (starRingEnd ℂ).injective hx

private theorem local_pair [R.IsDense] [R.Excess] (hp : P.ValidOn s.good) (n p j B C z)
    (hr : ((T n).map f hf).Reads s.good p j B C z) :
    ∀ᵐ x : M × M ∂(((T n).map f hf).lensPair P p z B C).law,
      inner ℂ x.1.val x.2.val = s.rho p j := by
  rw [SlotTape.reads_map] at hr
  have v := h.valid n
  have e : (((T n).map f hf).lensPair P p z B C).law =
      ((T n).lensPair P p z B C).law.map (Prod.map f f) :=
    (congrArg PMeter.law (v.lensPair_map f hf hr)).trans (PMeter.law_map ..)
  rw [e,
    ae_map_iff (hf.prodMap hf).aemeasurable (measurableSet_eq_fun mkern measurable_const)]
  have := hp.spec hr.mem
  have := v.lensPair_prob hr
  refine identify (z := fun x : Trial × Trial => inner ℂ (f x.1).val (f x.2).val)
    (y := fun _ => s.rho p j) (x := fun n x => empirical (r n) x.1 x.2)
    ?_ hu ?_
  · apply in_prob
    exact h.localLaw n p j B C z hr
  exact ((ae_of_ae_map (p := (· ∈ E)) measurable_fst.aemeasurable (by rw [v.lensPair_map_fst hr]; exact hE)).and
    (ae_of_ae_map (p := (· ∈ E)) measurable_snd.aemeasurable (by rw [v.lensPair_map_snd hr]; exact hE))).mono
      fun _ hx => ht _ hx.1 _ hx.2

end

public theorem reconstruction [Stock] : Reconstruct := by
  intro B _ s hs hf
  obtain ⟨L,q,T,σ,k,τ,r,h⟩ := hf
  have := Stock.excess B
  have := (h.valid 0).prob
  have hp := Stock.places B s.good
  obtain ⟨_,hd,c⟩ := h.scene
  have := c.finite hs hd h.iid h.square
  obtain ⟨d,M,f,u,E,hc,hn,sp,mf,supp,tu,_,hE,he⟩ := realization (diagonal h hs hp)
  exact ⟨d,M,σ.map f,L,q,fun n => (T n).map f mf,hc, hn, sp, supp,
    law h mf tu hE he, h.toSlotTower.map .., h.probe,
    fun n => (h.cheap n).map .., local_pair h mf tu hE he hp⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
