module

import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FieldMonodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.MenuProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LowerContinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LabelBlocks

/-!
# The lower bound (*Arithmetic estimates* §E.9)

Pass to the limit on any fixed band for a field given by approximants
on expanding bands. Pointwise convergence suffices. No coherence
between approximants is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

open Expo
open scoped Alphabet

namespace TruncationCosts

/-- Shorten the argument list. -/
class Pass : Prop where
  wires : Arena.Facts
  arena : ArenaPricing
  finite : Expo.FinitePricing
  menu : CircuitInequalities
  costs : CostSemicontinuity.{1}
  laws : StateLaws

attribute [scoped instance] Pass.wires Pass.arena Pass.finite Pass.menu Pass.costs Pass.laws

end TruncationCosts
open TruncationCosts

namespace Arena

variable [Digit] {A : Arena} [A.Spry]
  {X : Type} [Alphabet X]
  {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
  {r : deck p →* Equiv.Perm X}

lemma Hosts.total_nonneg [ArenaPricing] [FinitePricing]
    {f : T → A X} (hf : A.Hosts Ω r f) :
    0 ≤ A.total Ω f := by
  rw [hf.cash]
  exact (FinitePricing.schedule Ω _).nonneg hf.tame

lemma hosts_limit [ArenaPricing] [CostSemicontinuity.{1}]
    {g : ℕ → T → A X} {f : T → A X} {b : Ω.Budget}
    (hg : ∀ n, A.Hosts Ω r (g n)) (hs : ∀ n, Ω.Span b (g n))
    (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    A.Hosts Ω r f ∧ ∀ c < A.total Ω f, ∀ᶠ n in atTop, c < A.total Ω (g n) := by
  have s := span_lim (.of_forall hs) (fun x y => (hl x).dist (hl y))
  have hf : A.Hosts Ω r f := by
    refine ⟨fun γ x => tendsto_nhds_unique (hl _) ?_, b, s⟩
    exact (((isometry_run (X := A) (A := X) (B := X) (r γ)).continuous.tendsto _).comp (hl x)).congr
      (fun n => ((hg n).eqv γ x).symm)
  have h := ArenaPricing.tariff A X
  exact ⟨hf, (CostSemicontinuity.casts Ω b h.valid (h.monodromy r)).lower
    (fun n => (hg n).tame.eqv) hs hf.tame.eqv s hl⟩

end Arena

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
variable {ρ : deck p → Matrix ι ι ℤ}

namespace StateSpace

/-- Field on a common band. A field with values in any cap interval
will suffice for the capping condition used here. -/
structure Entry (Ω : Expo p) (hρ : IsIntegralRep ρ) (R : Region)
    (f : T → A (Labels (R.all ι))) : Prop where
  hosts : A.Hosts Ω (hρ.labels R) f
  capped : ∀ x, ∃ s : Therm, Arena.Caps s.l s.u (f x)

namespace Entry

variable [Pass] [A.Spry] {hρ : IsIntegralRep ρ} {R : Region} {f : T → A (Labels (R.all ι))}

lemma part {Q K : Region} (hf : Entry Ω hρ R f)
    (c : (R.all ι).Parts (Q.all ι) (K.all ι)) :
    Entry Ω hρ Q (fun x => Arena.gradeQ c.split (f x)) ∧
    Entry Ω hρ K (fun x => Arena.gradeK c.split (f x)) ∧
    A.total Ω (fun x => Arena.gradeQ c.split (f x)) +
      A.total Ω (fun x => Arena.gradeK c.split (f x))
      ≤ A.total Ω f := by
  obtain ⟨q,k,h⟩ := (CircuitInequalities.menu A Ω).gradeFlag c.good hf.hosts hf.capped
    (τ := hρ.labels Q) (μ := hρ.labels K) (fun γ => by
      classical
      cases nonempty_fintype ι
      rw [hρ.labels_aut,hρ.labels_aut,hρ.labels_aut]
      exact c.triangular_op _)
  exact ⟨⟨q, fun x => (hf.capped x).imp fun _ hx => hx.gradeQ c.good⟩,
    ⟨k, fun x => (hf.capped x).imp fun _ hx => hx.gradeK c.good⟩, h⟩

lemma crop {J : Region} (hf : Entry Ω hρ R f) (hj : J.all ι ≤ R.all ι) :
    Entry Ω hρ J (fun x => DigitBand.crop hj (f x)) ∧
      A.total Ω (fun x => DigitBand.crop hj (f x)) ≤ A.total Ω f := by
  obtain ⟨a,b,c⟩ := hf.part (Q := R.low J.lo) (K := R.high J.lo) (DigitBand.cut _ (J.all ι).lo)
  obtain ⟨d,e,s⟩ := b.part (Q := J) (K := R.high J.hi) (DigitBand.finish hj)
  exact ⟨d, ((le_add_of_nonneg_right e.hosts.total_nonneg).trans s).trans
    ((le_add_of_nonneg_left a.hosts.total_nonneg).trans c)⟩
end Entry

/-- The general lower bound on costs. We will also use a specialization
for approximating the result of each operation. -/
lemma lower_bound [Pass] [A.Spry] [A.FlagInterpolation] [A.Fold]
    {hρ : IsIntegralRep ρ} {R : ℕ → Region} (hR : Tendsto R atTop atTop)
    {f : (n : ℕ) → T → A (Labels ((R n).all ι))} {g : T → AmbientSpace A t ι}
    (hf : ∀ n, Entry Ω hρ (R n) (f n))
    (hs : ∃ d, ∀ n, Ω.Span d (f n))
    (hg : ∀ x, Tendsto (fun n => AmbientSpace.embed t (f n x)) atTop (𝓝 (g x)))
    (J : Region) :
    A.Hosts Ω (hρ.labels J) (fun x => (g x).restrict (J.all ι)) ∧
    ∀ b < A.total Ω (fun x => (g x).restrict (J.all ι)),
      ∀ᶠ n in atTop, b < A.total Ω (f n) := by
  obtain ⟨d,hs⟩ := hs
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_atTop.1 hR) J)
  let B := J.all ι
  let u (n : ℕ) (x : T) := (AmbientSpace.embed t (f (n+M) x)).restrict B
  have hu (n : ℕ) : A.Hosts Ω (hρ.labels J) (u n) ∧
      Ω.Span d (u n) ∧ A.total Ω (u n) ≤ A.total Ω (f (n+M)) := by
    have hj : B ≤ (R (n+M)).all ι := fun _ => hM _ (Nat.le_add_left ..)
    rw [show u n = fun x => DigitBand.crop hj (f (n+M) x)
      from funext (fun _ => AmbientSpace.restrict_le_embed hj _)]
    obtain ⟨h,c⟩ := (hf _).crop hj
    exact ⟨h.hosts, (hs _).post (LipschitzWith.of_dist_le_mul fun x y =>
      by simpa using DigitBand.dist_crop hj x y), c⟩
  have hu' x : Tendsto (fun n => u n x) atTop (𝓝 ((g x).restrict B)) := by
    have he : ∀ᶠ n in atTop, (AmbientSpace.embed t (f n x)).Lives :=
      .of_forall fun _ => AmbientSpace.embed_lives _
    have lives : (g x).Lives := isClosed_closure.mem_of_tendsto (hg x) he
    exact (AmbientSpace.restrict_lim B lives (hg x) he).comp (tendsto_add_atTop_nat M)
  obtain ⟨hosts,bound⟩ := Arena.hosts_limit (fun n => (hu n).1) (fun n => (hu n).2.1) hu'
  refine ⟨hosts, fun b hb => ?_⟩
  rw [← map_add_atTop_eq_nat M, eventually_map]
  exact (bound b hb).mono (fun n hn => hn.trans_le (hu n).2.2)

/-- A radial approximation by fields on finite bands. -/
abbrev Rolls (A : Arena) (ι : Type) (T : Type) :=
  (n : ℕ) → T → A (Labels (radial (ι := ι) n))

structure Manifest (Ω : Expo p) (ρ : deck p → Matrix ι ι ℤ)
    (u : Rolls A ι T) (f : T → StateSpace A t ι) : Prop where
  mono : IsIntegralRep ρ
  entry (n) : Entry Ω mono (.radius n) (u n)
  span : ∃ d, ∀ n, Ω.Span d (u n)
  tends (x) : Tendsto (fun n => AmbientSpace.embed t (u n x)) atTop (𝓝 (f x).val)

abbrev radialRows (f : T → StateSpace A t ι) : Rolls A ι T :=
  fun n x => (f x).rho n

abbrev rowCost (Ω : Expo p) (R : Region) (f : T → StateSpace A t ι) :=
  A.total Ω (fun x => (f x).restrict (R.all ι))

variable {f : T → StateSpace A t ι} {u : Rolls A ι T} [A.FlagInterpolation] [A.Fold]

lemma Hosts.manifest [StateLaws] (hf : Hosts Ω ρ f) :
    Manifest Ω ρ (radialRows f) f where
  mono := hf.mono
  entry _ := ⟨hf.board _, fun x => ⟨t, caps_restrict _ (f x)⟩⟩
  span := hf.span.imp fun _ h _ => h.post (lipschitz_restrict _)
  tends x := tendsto_rho (f x)

namespace Manifest

variable [Pass] [A.Spry]

lemma fixed (h : Manifest Ω ρ u f) (R : Region) :
    A.Hosts Ω (h.mono.labels R) (fun x => (f x).restrict (R.all ι)) ∧
      ∀ c < rowCost Ω R f, ∀ᶠ n in atTop, c < A.total Ω (u n) :=
  lower_bound (tendsto_atTop.2 Region.eventually_radius) h.entry h.span h.tends R

lemma hosts (h : Manifest Ω ρ u f) : Hosts Ω ρ f := by
  obtain ⟨d,s⟩ := h.span
  refine hosts_of_board h.mono ⟨d, span_lim (l := atTop) (.of_forall s) ?_⟩ (fun R => (h.fixed R).1)
  intro x y
  exact ((h.tends x).dist (h.tends y)).congr (fun _ => AmbientSpace.dist_embed ..)

end Manifest

abbrev bills (Ω : Expo p) (u : Rolls A ι T) (n : ℕ) := A.total Ω (u n)

abbrev Quote (Ω : Expo p) (f : T → StateSpace A t ι) (J : ℝ) : Prop :=
  Tendsto (bills Ω (radialRows f)) atTop (𝓝 J)

namespace Quote

variable {J : ℝ}

lemma lower [Pass] [A.Spry] (hJ : Quote Ω f J)
    (h : Manifest Ω ρ u f) {c} (hc : c < J) :
    ∀ᶠ n in atTop, c < bills Ω u n := by
  obtain ⟨m,hm⟩ := (hJ.eventually (lt_mem_nhds hc)).exists
  exact (h.fixed (.radius m)).2 c hm

variable [Pass] [A.Spry]

lemma row_le_of_limit {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hJ : Tendsto (bills Ω (radialRows f)) l (𝓝 J)) (hf : Hosts Ω ρ f) (R : Region) :
    rowCost Ω R f ≤ J :=
  le_of_forall_lt_imp_le_of_dense fun b hb =>
    ge_of_tendsto hJ (hl (((hf.manifest.fixed R).2 b hb).mono (fun _ hn => le_of_lt hn)))

lemma of_limit {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hJ : Tendsto (bills Ω (radialRows f)) l (𝓝 J)) (hf : Hosts Ω ρ f) :
    Quote Ω f J := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨m,hm⟩ := (hJ.eventually (lt_mem_nhds hb)).exists
    exact (hf.manifest.fixed (.radius m)).2 b hm
  · exact fun b hb => .of_forall fun n => (row_le_of_limit hl hJ hf (.radius n)).trans_lt hb

lemma row_le (hJ : Quote Ω f J) (hf : Hosts Ω ρ f) (R : Region) :
    rowCost Ω R f ≤ J :=
  row_le_of_limit le_rfl hJ hf R

lemma sup (hJ : Quote Ω f J) (hf : Hosts Ω ρ f) :
    J = ⨆ R, rowCost Ω R f := by
  have : Nonempty Region := ⟨Region.radius 0⟩
  refine le_antisymm (le_of_tendsto' hJ ?_) (ciSup_le (hJ.row_le hf))
  have b : BddAbove (Set.range (fun R => rowCost Ω R f)) := by
    exact ⟨J, by rintro _ ⟨R,rfl⟩; exact hJ.row_le hf R⟩
  exact fun n => le_ciSup b (.radius n)

lemma le (hJ : Quote Ω f J) (h : Manifest Ω ρ u f)
    {a : ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 a)) (hu : ∀ n, bills Ω u n ≤ b n) :
    J ≤ a :=
  le_of_forall_lt_imp_le_of_dense fun _ hc =>
    ge_of_tendsto hb ((hJ.lower h hc).mono (fun n hn => hn.le.trans (hu n)))

lemma add_le {κ : Type} [Finite κ] {s : Therm}
    {v : Rolls A κ T} {g : T → StateSpace A s κ} {τ} {K : ℝ}
    (hJ : Quote Ω f J) (hK : Quote Ω g K)
    (h : Manifest Ω ρ u f) (i : Manifest Ω τ v g)
    {a : ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 a))
    (hu : ∀ n, bills Ω u n + bills Ω v n ≤ b n) :
    J + K ≤ a := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨x,cx,xj⟩ := exists_between (sub_lt_iff_lt_add.mpr hc)
  have lt : c - x < K := sub_lt_comm.mp cx
  apply ge_of_tendsto hb
  filter_upwards [hJ.lower h xj, hK.lower i lt] with n y z
  exact (sub_le_iff_le_add'.mp z.le).trans ((add_le_add y.le le_rfl).trans (hu n))

end Quote

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
