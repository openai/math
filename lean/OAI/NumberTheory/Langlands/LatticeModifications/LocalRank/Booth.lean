module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet.Cofinal
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Desk.Readout
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Longer
public import OAI.NumberTheory.Langlands.LatticeModifications.WindowOutput

/-!
# Booth for one assay

The scalar window interpretation (the `book`) is available even
if our goal is a statement about pressure using a reading
involving the mean.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter PressureRoots

section
variable {I} {U : UFrame I} {X : I → Type} {c : (Σ i, X i) → ℝ}
lemma Cheap.tier (h : Cheap U c) (t) : TierTop U t c :=
  fun _ => h.imp (fun _ e => e.mono (fun _ hx _ => hx))

end

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    [Serre.Available.{0}] {Ω : Type} [MeasurableSpace Ω]

structure Booth (r : Station I l y) (U : UFrame I) (A : Badges) (f : Fleet R p)
    (Ω : Type) [MeasurableSpace Ω] where
  bank : Bank
  test : Assay (r.poses A) Ω
  read : I → Reading Ω
  v : Viewport U
  seat : Ω → f.Single
  relay : Relay (bank.program r A U f v) test seat
  rv : r.Valid U A
  constants (c : ℝ) : test.Regular U.f read (fun _ => c)
  valid (e : I → Ω) : ((bank.program r A U f v).cap (seat ∘ e)).Valid U
  upper (e : I → Ω) (s : Stand r.v A.slots) :
    s.Good U r.v0.tariff → s.Staffed r A U →
    s.Upper r A v
      ((((bank.program r A U f v).cap (seat ∘ e)).book (valid e) v).book.surface)

namespace Booth

variable (g : Booth r U A f Ω)

abbrev arrays := g.test.arrays U.f
abbrev P := g.test.pressure U.f g.read
abbrev prog := g.bank.program r A U f g.v
abbrev cap (e : I → Ω) := g.prog.cap (g.seat ∘ e)
abbrev book (e : I → Ω) := ((g.cap e).book (g.valid e) g.v).book
abbrev take (e : I → Ω) (c) (a : g.arrays) :=
  (g.book e).take (rollTab c a.val)

lemma prob : MeasureTheory.IsProbabilityMeasure g.test.prob :=
  g.relay.probability

lemma width (i) : g.v.width i = 1 := g.relay.width _

lemma wide (b : ℝ) : ∀ᶠ i in U.f, b ≤ g.v.W i := by
  simpa [g.width] using g.v.wide b

lemma rolls (a : g.arrays) : a.val ∈ g.prog.arrays := g.relay.arrays.le a.property

lemma ne_top : (atTop : Filter g.arrays).NeBot := g.relay.sound.directed

variable {c d : Bouquet.Price r A}

lemma files (hc : Cheap U c) (a : g.arrays) (e) :
    (g.book e).Files (rollTab c a.val) :=
  Capsule.files_roll (g.valid e) g.v (hc.tier g.prog.tier) (g.rolls a)

lemma tendsto (hc : Cheap U c) (a : g.arrays) (e) :
    Tendsto ((g.cap e).cost g.v c a.val) U.f (nhds (rk (g.take e c a))) :=
  Capsule.tendsto_roll (g.valid e) g.v (hc.tier g.prog.tier) (g.rolls a)

abbrev total (c) (a : g.arrays) := g.test.total c a.val

lemma test_total (hc : Cheap U c) (a : g.arrays) :
    Test g.test U (g.total c a) (fun e => rk (g.take e c a)) := by
  obtain ⟨b,hb⟩ := hc
  let M := max b 1
  have mp : 0 < M := by unfold M; positivity
  have link (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ i in U.f, MeasureTheory.Integrable (g.total c a i) g.test.prob ∧
      ∀ e, |g.total c a i (e i) - (g.cap e).cost g.v c a.val i| ≤ δ := by
    filter_upwards [g.relay.near ⟨a.val,g.rolls a⟩ (δ/M) (div_pos hd mp),
      UFrame.eventually_sites.mp hb, g.wide M] with i h hb hw
    have near := h c M mp hw (fun x _ => (hb x).trans (le_max_left ..))
    exact ⟨near.1, fun e => (near.2 (e i)).trans_eq (div_mul_cancel₀ _ mp.ne')⟩
  refine ⟨(link 1 zero_lt_one).mono (fun _ h => h.1), ?_⟩
  intro e
  apply (g.tendsto ⟨b,hb⟩ a e).congr_dist
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [link _ (half_pos he)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  exact (hi.2 e).trans_lt (half_lt_self he)


abbrev desk : Desk (r.poses A) U Ω
    (fun e => ((g.cap e).sound g.v).Pic ((g.cap e).bus g.v)) where
  test := g.test
  read := g.read
  book := g.book
  sound := g.relay.sound
  constants := g.constants
  files := g.files
  test_total := g.test_total

end Booth
end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
