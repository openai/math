module

public import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Interface
public import OAI.NumberTheory.ShaAV.Seed.Small.API
public import OAI.NumberTheory.ShaAV.Seed.Trap.API
public import OAI.NumberTheory.ShaAV.Seed.Volume.API
public import OAI.NumberTheory.ShaAV.Torus.API
import OAI.NumberTheory.ShaAV.Seed.Auxiliary.PrepField
import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Pads
import OAI.NumberTheory.ShaAV.Seed.Ram.Sampling
import OAI.NumberTheory.ShaAV.Seed.SecCRT
import OAI.NumberTheory.ShaAV.Twist.Bounds
import OAI.NumberTheory.ShaFiniteness.Pad.Global
import OAI.NumberTheory.HeckeWeil.Money


namespace SAV.Auxiliary

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Module Real Filter

attribute [local instance] pads

section

variable [MetricKit] [TorusKit] [SeedSmall.Theory]
  (X : AV) [X.Standard] [X.Algebraic] (F : Amb) [NumberField F] (d : X.Defined F)

/-- The spanning input uses any low-cost field defining the twisted zero.
Crucially the sections produced are defined already over `F`; the field
used here need **not** occur in subsequent field constructions. -/
private theorem small_span :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m →
      ∀ (T : Twist (X.auto d)), T.Killed m →
      ∀ V : Amb, F ≤ V → ∀ H : ℝ, C * (1 + log m)^2 ≤ H →
        X.sec m 1 ≤ Submodule.span ℂ {b | X.SmallSec m 1 T.actAll V H b} := by
  obtain ⟨S,hS,sp⟩ := SeedSmall.Theory.small_span X F d
  obtain ⟨E,hE,split⟩ := Twist.split X d
  obtain ⟨B,hB,hS',hE'⟩ := ((eventually_ge_atTop (100 : ℝ)).and
    ((eventually_ge_atTop S).and (eventually_ge_atTop E))).exists
  refine ⟨B^3, by money only [hB], fun m hm T hT V hV H hH => ?_⟩
  obtain ⟨K,_,hFK,hK,hdeg,hcost⟩ := split m (by omega) T hT
  refine (sp m hm T hT K hFK hK).ge.trans (Submodule.span_mono ?_)
  intro b hb
  change X.SmallSec .. at hb
  refine (hb.mono_field hV).mono ?_
  money only [hB,hS,hS',hE,hE',hm,hH,hdeg,hcost]

variable [Trap.Theory]

/-- Choose coefficient field `V` and global equations cutting transversely.
We retain control of local differents at representative pads, for each
point of the cut. -/
private theorem cut (S : Finset Nat.Primes) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Nat.Primes) (m : ℕ), p.val ≤ m →
      ∀ (T : Twist (X.auto d)), T.Killed m →
      let H := C * (1 + log m)^2
      ∃ (V : Amb) (_ : NumberField V), F ≤ V ∧ adelicCost V ≤ H ∧
        X.sec m 1 ≤ Submodule.span ℂ {b | X.SmallSec m 1 T.actAll V H b} ∧
        ∃ f : Fin X.g → X → ℂ,
          (∀ i, X.SmallSec m 1 T.actAll V H (f i)) ∧
          X.Transverse (m ^ 2 * 1) (fun i => X.geo m 1 (f i)) ∧
          ∀ q ∈ insert p S, ∀ e : Pad q, IsRep V e →
            ∀ u ∈ zeros f, T.Smooth u → ∀ [NumberField (T.field V u)],
              localDiff (T.field V u) e ≤ C := by
  obtain ⟨a,r,trap⟩ := Trap.Theory.trap X d
  obtain ⟨E,hE,prep⟩ := prepField F S a r
  obtain ⟨J,hJ,span⟩ := small_span X F d
  obtain ⟨B,hB,ha,hE',hJ',hcard⟩ := ((eventually_ge_atTop (100 : ℝ)).and
    ((eventually_ge_atTop (a : ℝ)).and
      ((eventually_ge_atTop E).and
        ((eventually_ge_atTop J).and
          (eventually_ge_atTop (Fintype.card X.ι : ℝ)))))).exists
  refine ⟨B^8, by money only [hB], ?_⟩
  intro p m hpm T hT H
  have hm := p.property.two_le.trans hpm
  obtain ⟨V,_,hFV,hcost,hsum,hlocal⟩ := prep p m hpm
  have sp := span m hm T hT V hFV
  -- Local targets
  have ex : ∀ q ∈ insert p S, ∀ e : Pad q, ∃ t, Trap.Target X T m V e r a t :=
    fun q hq => trap m hm T hT V hFV q (hlocal q hq).1
  choose! t ht using ex
  -- Approximation by global sections
  choose f small close using fun i : Fin X.g =>
    T.secCRT hFV hT (sp _ le_rfl) (insert p S) (fun _ => r)
      (fun q e => t q e i) (fun q hq e _ => (ht q hq e).sections i)
  -- These hit the traps, giving both transversality and the local bound
  have hit := fun q hq (e : Pad q) (he : IsRep V e) =>
    (ht q hq e).robust f (fun i => (small i).mem) (fun i => (small i).cov)
      (fun i => close i q hq e he)
  refine ⟨V,inferInstance,hFV,by money only [hcost,hE,hE',hm,hB],
    sp H (by money only [hB,hJ',hm]), f, ?_, ?_, ?_⟩
  · intro i
    apply (small i).mono
    have hd := X.log_finrank_sec_le m 1
    have hd : log (finrank ℂ (X.sec m 1)) ≤ B^2 * (1 + log m) := by
      rw [Nat.cast_one,mul_one] at hd
      have gap : (m : ℝ)^2 + 1 ≤ (m : ℝ)^3 := by money only [hm]
      have hl := log_le_log (by positivity) gap
      rw [log_pow] at hl
      money only [hd,hcard,hm,hB,hl]
    money only [hd,hm,hB,hcost,hsum,hJ,hJ',hE,hE']
  · obtain ⟨e,he,_⟩ := exists_rep V (Classical.ofNonempty : Pad p)
    exact (hit p (Finset.mem_insert_self ..) e he).1
  · intro q hq e he u hu hus _
    apply ((hit q hq e he).2 u hu hus).trans
    money only [(hlocal q hq).2 e,hE',ha,hB]

end

public instance [MetricKit] [TorusKit] [SeedSmall.Theory] [Trap.Theory]
    [NNData] [Volume.Theory] : Theory where
  origin X _ _ _ F _ d S := by
    obtain ⟨J,hJ,build⟩ := cut X F d S
    obtain ⟨E,hE,vol⟩ := Volume.Theory.exists_bound X
    obtain ⟨B,hB,hJ',hE',hr⟩ := ((eventually_ge_atTop (100 : ℝ)).and
      ((eventually_ge_atTop J).and
        ((eventually_ge_atTop E).and (eventually_ge_atTop (exp (3*J)))))).exists
    refine ⟨B^20, by money only [hB], fun m T hT p hp hpm => ?_⟩
    have hm := p.property.two_le.trans hpm
    obtain ⟨V,_,hFV,hV,sp,f,small,tr,hrep⟩ := build p m hpm T hT
    -- Apply the arithmetic volume bound, using the same sec space and metrics
    have report := vol.twist T hFV (by omega) (by decide) (by money only [hJ,hm])
      sp small tr
    have hh := report.height
    rw [Set.ncard_eq_toFinset_card _ report.finite, ← nsmul_eq_mul,
      ← Finset.sum_const] at hh
    obtain ⟨u,hu,hheight⟩ := Finset.exists_le_of_sum_le
      (report.finite.toFinset_nonempty.mpr report.nonempty) hh
    rw [Set.Finite.mem_toFinset] at hu
    -- Use the orbit field
    let L := T.field V u
    have smooth := report.smooth hu
    haveI : NumberField L := smooth.numberField_field V
    -- The representative-pad different bound gives a bound at all places
    -- over each requested prime since it also holds for conjugate roots
    have diff (q) (hq : q ∈ insert p S) (e : Pad q) : localDiff L e ≤ J := by
      obtain ⟨e',x,_,he,hx,heq,_⟩ := T.exists_rep_localDiff hFV smooth e
      have hz := report.orbit hu hx
      exact heq.ge.trans (hrep q hq e' he x hz (report.smooth hz))
    -- Final accounting: absorb the costs into the fixed coefficient
    have cost := report.cost hu
    simp only [mul_one,Nat.cast_pow,Nat.cast_one,log_pow] at cost hheight
    have ht : (m : ℝ)^2 * X.height u ≤ B^8 * (1 + log m)^2 := by
      money only [hheight,hB,hJ,hJ',hE,hE',hm]
    have hc : adelicCost L ≤ B^20 * (1 + log m)^2 := by
      money only [cost,hV,ht,hB,hJ,hJ',hE,hE',hm]
    refine ⟨u,L,inferInstance,T.base_le_field ..,smooth.defined_field _,report.rat hu,
      by money only [ht,hB],?_,hc,?_,?_⟩
    · unfold adelicCost at hc
      money only [hc,rdLog_nonneg L,hm,hB]
    · apply unram_of_small
      intro e
      refine (diff p (Finset.mem_insert_self ..) e).trans_lt ?_
      money only [hp,hr,hB,hJ]
    · exact fun q hq e => (diff q (Finset.mem_insert_of_mem hq) e).trans
        (by money only [hB,hJ'])

end SAV.Auxiliary
