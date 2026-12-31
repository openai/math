module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Echoes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Cloudlet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Batch

/-!
# A finite screen from studying the one-wide tape

On each batch of probe primes, the paid incidence experiment augments
to an outcome. On every layer it sees independent marker and response
(single pitch), having the step constraint near response one.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open Probability.Langlands

open ArithmeticIntersections
open scoped Ac ComplexConjugate

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {s : Signal}
  [LengthComplete R.G]
  {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
  {w : Paint r Trial} {q : Probe L} {t : SlotTape R L Trial} {I : A → t.base.Cut}
  {e : Echoes} {B : Box L}

def responses (s : Signal) (b : Batch Nat.Primes) : Measure ℂ :=
  b.mix fun p => Measure.dirac (s.rho p 1)

def goodAt (t : SlotTape R L Trial) (P : PrimePlaces R) (s : Signal) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ p j B C d, t.Reads s.good p j B C d →
    (t.lensPair P p d B C).law.real (error n (s.rho p j) ε) ≤ ε


structure Screen (w : Paint r Trial) (t : SlotTape R L Trial) (q : Probe L)
    (P : PrimePlaces R) (s : Signal) (I : A → t.base.Cut) (e : Echoes) (B : Box L)
    (i : Probe.Index) (y : Paint r (Outcome e.k)) : Prop where
  cloud (l) : Cloudlet e.δ (responses s (q.batch s.good B i)) (w.law l) (y.law l)
  accurate (n ε) : goodAt t P s n ε → (y.mass ⊤).real (bad e.k n ε) ≤ ε
  rect (x) {u v : Set Trial} : MeasurableSet u → MeasurableSet v →
    (y.mass x).real (endpoints ⁻¹' (u ×ˢ v)) =
      t.sampleInc q P s.good (I x) B (u ×ˢ v) i / (q.batch s.good B i).mass

namespace Studied

private structure Film (w : Paint r Trial) (t : SlotTape R L Trial)
    (P : PrimePlaces R) (s : Signal) (I : A → t.base.Cut) (e : Echoes)
    (H B : Box L) (p : Nat.Primes) (d : ℝ)
    (m : A → Measure (Outcome e.k)) : Prop where
  finite (x) : IsFiniteMeasure (m x)
  mono : Monotone m
  single (x j) : (m x).map (view j) = (Measure.dirac (s.rho p 1)).prod (w.mass x)
  near : ∀ᵐ x ∂m ⊤, x ∈ nearEvent e.k e.δ
  accurate (n ε) : goodAt t P s n ε → (m ⊤).real (bad e.k n ε) ≤ ε

  rect (x) {u v : Set Trial} : MeasurableSet u → MeasurableSet v →
    (t.incident P p d H B (I x)).measure.real (u ×ˢ v) =
      (P.place p).weight * d * (H.mass * (m x).real (endpoints ⁻¹' (u ×ˢ v)))

private theorem film [Arith.Excess R] [Arith.IsDense R]
    (sv : s.Valid) (ev : Echoes.Valid s e) (g : Studied w t q P s I)
    {H : Box L} {p : Nat.Primes} {d} (h : t.Reads s.good p (-1) H B d) :
    ∃ m, Film w t P s I e H B p d m := by
  have := g.places.spec h.mem
  obtain ⟨ν,a⟩ := g.valid.hours h.mem h.src
  have := a.finite
  let μ x := H.mass⁻¹.toNNReal • ν (I x)
  have val x E : H.mass * (μ x).real E = (ν (I x)).real E := by
    rw [measureReal_nnreal_smul_apply,Real.coe_toNNReal _ (inv_pos.mpr H.mass_pos).le,
      mul_inv_cancel_left₀ H.mass_pos.ne']
  let f := e.sample (s.rho p 1)
  have mf : Measurable f := e.measurable_sample _
  have ends (x) : endpoints (f x) = two 0 (-1) x := by simp [f,endpoints,Echoes.sample,two]
  refine ⟨fun x => (μ x).map f,fun _ => by unfold μ; infer_instance,?_,?_,?_,?_,?_⟩
  · intro x y hh
    apply Measure.map_mono _ mf
    intro E
    simp only [μ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    gcongr
    exact a.mono (g.coat.optic _) (g.coat.optic _) (g.coat.mono hh)

  · intro x j
    have me := measurable_pi_apply (X := fun _ : ℤ => Trial) (e.pitchList j)
    have single : (μ x).map (fun z => z (e.pitchList j)) = w.mass x := by
      ext E hE
      apply of_real
      apply mul_left_cancel₀ H.mass_pos.ne'
      rw [real_map me hE,val,a.single (g.coat.optic _) _ hE,
        g.coat.cell x (by rw [pitch_mass]; exact h.src) hE,pitch_mass]
    rw [Measure.map_map (ctView _).measurable mf, Measure.dirac_prod, ← single,
      Measure.map_map (measurable_const.prodMk measurable_id') me]
    rfl
  · apply (ae_map_iff mf.aemeasurable (closedNear _ e.δ).measurableSet).mpr
    rw [ae_iff]
    have ok : ν ⊤ {x | ¬ (‖(f x).1 - 1‖ < e.δ → shortStep (f x))} = 0 :=
      ae_iff.mp (Echoes.graph sv ev h.mem g.valid g.calibrated h.src a)
    unfold μ
    rw [Measure.smul_apply, g.top,ok]
    simp
  · intro n ε good
    refine le_trans (le_of_eq ?_) (good _ _ _ _ _ h)
    apply mul_left_cancel₀ H.mass_pos.ne'
    have pre : f ⁻¹' bad e.k n ε = two 0 (-1) ⁻¹' error n (s.rho p (-1)) ε := by
      ext x
      rw [sv.symmetric p h.mem,mem_preimage,bad,mem_ofPred_eq,ends]
      rfl
    rw [real_map mf (isOpen_bad ..).measurableSet,val,g.top,pre,
      ← real_map (measurable_two ..) (isOpen_error ..).measurableSet,
      a.pair_zero g.valid h,g.one,one_mul,measureReal_nnreal_smul_apply,
      Real.coe_toNNReal _ H.mass_pos.le]

  · intro x u v hu hv
    have pre : f ⁻¹' (endpoints ⁻¹' (u ×ˢ v)) = two 0 (-1) ⁻¹' (u ×ˢ v) := by
      ext; simp only [mem_preimage, ends]
    rw [real_map mf (endsCt.measurable (hu.prod hv)),val,pre,
      a.rect_zero (g.coat.optic _) h hu hv]

private theorem clouds {k : ℕ} {δ : ℝ} (y : Paint r (Outcome k)) (w : Paint r Trial)
    (α : Measure ℂ) [IsProbabilityMeasure α]
    (single : ∀ j (x : A) (c : Set ℂ) (d : Set Trial), MeasurableSet c → MeasurableSet d →
      y.mass x (view j ⁻¹' (c ×ˢ d)) = α c * w.mass x d)
    (near : ∀ᵐ z ∂y.mass ⊤, z ∈ nearEvent k δ)
    (l : Layer A) : Cloudlet δ α (w.law l) (y.law l) := by
  refine ⟨inferInstance,inferInstance,inferInstance,fun j => ?_,y.law_ae l near⟩
  refine (Measure.prod_eq fun c d hc hd => ?_).symm
  have mj := (ctView j).measurable
  rw [Measure.map_apply mj (hc.prod hd),Paint.law,Measure.smul_apply,
    Measure.sub_apply (mj (hc.prod hd)) (y.mono l.lt.le),single _ _ _ _ hc hd,
    single _ _ _ _ hc hd,Paint.law,Measure.smul_apply,Measure.sub_apply hd (w.mono l.lt.le),
    ← ENNReal.mul_sub (fun _ _ => measure_ne_top _ _),smul_eq_mul,smul_eq_mul,mul_left_comm]


theorem screen [Arith.Excess R] [Arith.IsDense R]
    (g : Studied w t q P s I) (sv : s.Valid) (ev : Echoes.Valid s e)
    (hb : B.mass < t.width) :
    ∀ᶠ i in q.flt, ∃ y, Screen w t q P s I e B i y := by
  filter_upwards [g.probe.batch g.horizon B, g.informed.reads hb] with i v h
  let b := q.batch s.good B i
  change b.Valid at v
  choose! m hm using fun p (hp : p ∈ b.active) => g.film sv ev (h p hp)
  let ν x := b.mix (fun p => m p x)
  have : IsProbabilityMeasure (responses s b) := v.mix_prob (fun _ _ => inferInstance)
  have single (j) (x : A) c d (hc : MeasurableSet c) (hd : MeasurableSet d) :
      ν x (view j ⁻¹' (c ×ˢ d)) = responses s b c * w.mass x d := by
    rw [b.mix_apply,responses,b.mix_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Measure.map_apply (ctView j).measurable (hc.prod hd), (hm p hp).single,
      Measure.prod_prod,mul_assoc]
  have total x : ν x univ = ENNReal.ofReal (r.cut x) := by
    simpa [w.total] using single 0 x _ _ .univ .univ
  have mono : Monotone ν := by
    intro x y l E
    rw [b.mix_apply,b.mix_apply]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_right ((hm p hp).mono l E) _
  have real x E : (ν x).real E = b.avg (fun p => (m p x).real E) :=
    v.mix_real (fun p hp => (hm p hp).finite x) E

  let y : Paint r (Outcome e.k) := ⟨ν,mono,total⟩
  refine ⟨y, clouds y w (responses s b) single (b.ae_mix fun p hp => (hm p hp).near), ?_,?_⟩
  · intro n ε good
    exact (real _ _).trans_le ((v.avg_mono fun p hp => (hm p hp).accurate n ε good).trans_eq
      (v.avg_const ε))
  · intro x u u' hu hu'
    refine (real _ _).trans ((eq_div_iff v.pos.ne').mpr ?_)
    rw [mul_comm,v.mass_avg,SlotTape.sampleInc,Probe.total,Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hm p hp).rect _ hu hu',g.places.weight (h p hp).mem]
    change q.sampleWeight B i p * _ = _
    rw [Probe.sampleWeight,Probe.beta]
    field_simp [(q.high i).mass_pos.ne']

end Studied

theorem responses_limit (sv : s.Valid) (v : q.Valid) (h : Horizon s.good) (B : Box L) :
    let α i := responses s (q.batch s.good B i)
    LawLimit α q.flt s.μ ∧ ∃ S, IsTightMeasureSet S ∧ ∀ᶠ i in q.flt, α i ∈ S := by
  intro α
  have e := v.batch h B
  refine ⟨⟨e.mono (fun _ g => g.mix_prob fun _ _ => inferInstance), sv.prob, fun f => ?_⟩,
    {μ | μ (Metric.closedBall 0 1)ᶜ = 0}, ?_,?_⟩
  · have t := v.sample_limit (U := s.good) B (fun a b hab =>
      sv.horizon a b hab f f.continuous ⟨‖f‖, fun z => by simpa using f.norm_coe_le_norm z⟩)
    have gt := t.div (v.mass_batch h B) B.mass_pos.ne'
    rw [mul_div_cancel_left₀ _ B.mass_pos.ne'] at gt
    refine gt.congr' ?_
    filter_upwards [e] with i g
    refine (div_eq_iff g.pos.ne').mpr ?_
    dsimp only [α,responses]
    rw [g.integral_mix (μ := fun p => Measure.dirac (s.rho p 1)) (f := f)
      (fun _ _ => integrable_dirac (by simp)),mul_comm,g.mass_avg]
    simp_rw [integral_dirac]
    rfl
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    exact fun _ hp => ⟨_, isCompact_closedBall .., fun _ h' => le_trans (le_of_eq h') hp.le⟩

  · refine .of_forall fun i => ?_
    change α i _ = 0
    dsimp only [α,responses]
    rw [Batch.mix_apply]
    refine Finset.sum_eq_zero fun p hp => mul_eq_zero_of_right _ ?_
    simp [sv.bound _ (Probe.sample_mem hp)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
