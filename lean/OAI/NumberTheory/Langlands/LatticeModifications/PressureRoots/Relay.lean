module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Program.Excess

/-!
# Relaying pressure comparisons from recession cuts

Assume the actual measurements are near re-scaled recession measurements on
costs of each array, with width-relative errors up to a prescribed width.
No need to commute a mean with directed limits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter _root_.MeasureTheory
open scoped _root_.Topology

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {j : Program f U l y}
  {Ω : Type*} [MeasurableSpace Ω]

/-- Accuracy of approximating a finite-duration assay by a recession program.
Enough to ask the gap law on arrays, eventually in the microscopic limit, on
tier-wise bounded above prices. -/
structure Relay (j : Program f U l y) (A : Assay j.poses Ω) (s : Ω → f.Single) : Prop where
  probability : IsProbabilityMeasure A.prob
  tier : A.tier = j.tier
  mass : A.mass = j.mass
  unit : A.unit = j.unit
  width (i) : j.v.width i = 1
  W : A.W = j.v.W
  near (a : j.arrays) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ (b : j.price) (B : ℝ), 0 < B → B ≤ j.v.W i →
      (∀ x ∈ a.val i, b ⟨i,x⟩ ≤ B) →
      Integrable (A.total b a i) A.prob ∧
      ∀ e, |A.total b a i e - j.length b a i (s e)| ≤ ε * B
  gap {b c : j.price} (hb : TierTop U j.tier b) (hc : TierTop U j.tier c)
    {u : ℝ} (hu : 0 ≤ u) (a : j.arrays) :
    ∀ᶠ i in U.f, A.gap b c u a i = A.total (Assay.mixed b c u) a i - A.total c a i

namespace Relay
variable {A : Assay j.poses Ω} {s : Ω → f.Single} (g : Relay j A s) (r₀ : Reading Ω)

include g

lemma arrays : A.arrays U.f = j.arrays := by
  unfold Assay.arrays
  rw [g.tier, g.mass, g.unit]
  rfl

lemma sound : A.Sound U.f where
  probability := g.probability
  mono := g.tier.symm ▸ j.tier_mono
  mass_pos := g.mass.symm ▸ j.mass_pos
  unit_pos i := by
    rw [g.unit]; unfold Program.unit; positivity
  ne := g.arrays.symm ▸ j.arrays_nonempty
  directed := g.arrays.symm ▸ j.arrays_atTop

def observer : Statistic f.Single :=
  match r₀ with
  | .eval e => Statistic.pin (s e)
  | .total => letI := g.probability; Statistic.upper A.prob s

lemma fair : (g.observer r₀).Fair := by
  cases r₀
  · exact Statistic.pin_fair _
  · let := g.probability; intro _ _; exact Statistic.upper_fair A.prob s

abbrev statistics (r : I → Reading Ω) (i : I) := g.observer (r i)

lemma read_near {d : ℝ} {x : Ω → ℝ} {y : f.Single → ℝ}
    (hx : Integrable x A.prob) (hy : Boxed y)
    (h : ∀ e, |x e - y (s e)| ≤ d) :
    |A.read r₀ x - (g.observer r₀).mean y| ≤ d := by
  cases r₀
  · exact h _
  let := g.probability
  let m := Statistic.upper A.prob id
  have h1 : Boxed (y ∘ s) := by
    obtain ⟨a,b,hb⟩ := hy; exact ⟨a,b,fun e => hb (s e)⟩
  have h2 : Boxed x := by
    obtain ⟨a,b,hb⟩ := hy
    refine ⟨a-d, b+d, fun e => ?_⟩
    have ⟨L,R⟩ := hb (s e)
    constructor <;> linarith [(abs_le.mp (h e)).1, (abs_le.mp (h e)).2]
  have eq : m.mean x = A.read .total x :=
    Statistic.upper_eq A.prob id hx
  change |A.read .total x - m.mean (y ∘ s)| ≤ d
  rw [← eq]
  apply abs_sub_le_iff.mpr
  exact ⟨m.sub_le h2 h1 fun e => (abs_sub_le_iff.mp (h e)).1,
    m.sub_le h1 h2 fun e => (abs_sub_le_iff.mp (h e)).2⟩

variable {r : I → Reading Ω} {b c : j.price}

lemma passed (hb : TierTop U j.tier b) (h : j.Regular (g.statistics r) b)
    (a : j.arrays) :
    (∀ᶠ i in U.f, Integrable (A.total b a i) A.prob) ∧
    Tendsto (fun i => A.read (r i) (A.total b a i)) U.f
      (𝓝 (j.meter (g.statistics r) b a)) := by
  obtain ⟨n,_,ha⟩ := a.prop
  obtain ⟨H,hH⟩ := hb n
  let B := max H 1
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have base (ε) (hε : 0 < ε) :
      ∀ᶠ i in U.f, Integrable (A.total b a i) A.prob ∧
        dist (A.read (r i) (A.total b a i))
          ((g.statistics r i).mean (j.length b a i)) ≤ ε := by
    filter_upwards [ha, UFrame.eventually_sites.mp hH, j.v.wide B, h.boxed a,
      g.near a (ε/B) (div_pos hε hp)] with i ha hH hw box near
    rw [g.width, one_mul] at hw
    obtain ⟨hint,close⟩ := near b B hp hw fun x hx =>
      (hH _ (ha.1 x hx)).trans (le_max_left _ _)
    rw [div_mul_cancel₀ _ hp.ne'] at close
    exact ⟨hint, g.read_near (r i) hint box close⟩
  refine ⟨(base _ zero_lt_one).mono fun _ => And.left, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [base _ (half_pos hε),
    Metric.tendsto_nhds.mp (Program.passed h a).1 _ (half_pos hε)] with i x y
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add_of_le_of_lt x.2 y).trans_eq (add_halves ε))

lemma pressure (hb : TierTop U j.tier b) (h : j.Regular (g.statistics r) b) :
    A.pressure U.f r b = j.pressure (g.statistics r) b := by
  rw [Assay.pressure, g.arrays]
  exact iSup_congr fun a => (g.passed hb h a).2.limUnder_eq

lemma regular (hb : TierTop U j.tier b) (h : j.Regular (g.statistics r) b) :
    A.Regular U.f r b := by
  have pass := g.passed hb h
  constructor
  · constructor
    · rw [g.arrays]; exact fun a => (pass a).1
    · rw [g.arrays]
      intro a
      rw [(pass a).2.limUnder_eq]; exact (pass a).2
    · rw [g.arrays, g.pressure hb h]
      exact (Program.passed_lim h).congr fun a => (pass a).2.limUnder_eq.symm
  rw [g.arrays, g.pressure hb h]
  intro a
  exact (pass a).2.limUnder_eq.trans_le (Program.passed h a).2

end Relay

namespace Assay
omit [GenericKit]
variable {X : I → Type} (A : Assay X Ω) (r : I → Reading Ω)

lemma read_sub (r : Reading Ω) {x y : Ω → ℝ} (hx : Integrable x A.prob) (hy : Integrable y A.prob) :
    A.read r (x - y) = A.read r x - A.read r y := by
  cases r
  · rfl
  · exact integral_sub hx hy

lemma Measures.sub {F : Filter I} [F.NeBot] {x y z : Sample X → I → Ω → ℝ} {d e : ℝ}
    (h : A.Measures F r x d) (k : A.Measures F r y e)
    (eq : ∀ a : A.arrays F, ∀ᶠ i in F, z a i = x a i - y a i) :
    A.Measures F r z (d - e) := by
  have pass (a : A.arrays F) :
      Tendsto (fun i => A.read (r i) (z a i)) F (𝓝 (
        limUnder F (fun i => A.read (r i) (x a i)) - limUnder F (fun i => A.read (r i) (y a i)))) := by
    refine ((h.array a).sub (k.array a)).congr' ?_
    filter_upwards [h.integrable a, k.integrable a, eq a] with i hx hy e
    rw [e, A.read_sub (r i) hx hy]
  constructor
  · intro a
    filter_upwards [h.integrable a, k.integrable a, eq a] with i hx hy e
    rw [e]; exact hx.sub hy
  · intro a
    rw [(pass a).limUnder_eq]; exact pass a
  · exact (h.directed.sub k.directed).congr fun a => (pass a).limUnder_eq.symm

end Assay

namespace Relay
variable {A : Assay j.poses Ω} {s : Ω → f.Single} (g : Relay j A s)
  {r : I → Reading Ω} {b c : j.price}

lemma mixed_top (hb : TierTop U j.tier b) (hc : TierTop U j.tier c) (u : ℝ) :
    TierTop U j.tier (Assay.mixed b c u) := by
  intro n
  obtain ⟨a,ha⟩ := hb n
  obtain ⟨d,hd⟩ := hc n
  use max d (a-u)
  filter_upwards [ha, hd] with i hi hi' h
  exact max_le_max (hi' h) (sub_le_sub_right (hi h) _)

lemma const_top (j : Program f U l y) (d : ℝ) : TierTop U j.tier (fun _ => d) :=
  fun _ => ⟨d, .of_forall fun _ _ => le_rfl⟩

lemma diff (hb : TierTop U j.tier b) (hc : TierTop U j.tier c)
    (h : j.Regular (g.statistics r) c) (u)
    (k : j.Regular (g.statistics r) (j.mix b c (-u))) :
    A.difference U.f r b c u =
      j.pressure (g.statistics r) (j.mix b c (-u)) - j.pressure (g.statistics r) c := by
  unfold Assay.difference
  rw [g.pressure (mixed_top hb hc u) k, g.pressure hc h]; rfl

lemma relative (hb : TierTop U j.tier b) (hc : TierTop U j.tier c)
    (h : j.Regular (g.statistics r) b) (k : j.Regular (g.statistics r) c)
    (hk : ∀ t, j.Regular (g.statistics r) (j.mix b c t)) :
    A.Relative U.f r b c := by
  have x := g.regular hc k
  have y (u) := g.regular (mixed_top hb hc u) (hk (-u))
  refine ⟨g.regular hb h, x, y, fun u hu => ?_⟩
  exact Assay.Measures.sub _ _ (y u).measures x.measures <| by rw [g.arrays]; exact g.gap hb hc hu

lemma rank {u d : ℝ} (hb : TierTop U j.tier b) (hc : TierTop U j.tier c)
    (k : j.Regular (g.statistics r) c) (h : j.Tail (g.statistics r) b c u d) :
    A.Rank U.f r b c u d := by
  let f (t : ℝ) := j.pressure (g.statistics r) (j.mix b c t)
  have eq : (fun t => A.difference U.f r b c (-t)) =
      (fun t => f t - j.pressure (g.statistics r) c) := by
    funext t
    rw [g.diff hb hc k (-t) (h.1 _), neg_neg]
  obtain ⟨hsec, a, ha, der⟩ := h.2
  rw [Assay.Rank, eq]
  refine ⟨⟨a, ha, der.sub_const _⟩, fun t ht => ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact hsec _ ht

lemma upper {d : ℝ} (h : j.Upper (g.statistics r) d) :
    A.Upper U.f r d := by
  have eq := funext fun t => g.pressure (const_top _ t) (h.1 _)
  rw [Assay.Upper, eq]
  exact fun c => ⟨g.regular (const_top _ _) (h.1 _), (h.2 c).2⟩

lemma saturates {d : ℝ} (h : j.Saturates (g.statistics r) d) :
    A.Saturates U.f r d := by
  have eq t (ht : 0 < t) :
      A.pressure U.f r (fun _ => t) = t * d :=
    (g.pressure (const_top _ _) (h t ht).1).trans (h t ht).2
  intro c hc
  have der : HasDerivAt (fun t => t * d) d c := by
    simpa using (hasDerivAt_id' c).mul_const d
  exact ⟨g.regular (const_top _ _) (h c hc).1, eq c hc, der.congr_of_eventuallyEq
    ((lt_mem_nhds hc).mono eq)⟩

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
