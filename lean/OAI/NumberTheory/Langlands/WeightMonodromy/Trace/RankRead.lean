module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Expansion.Ratio
public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Match
import OAI.NumberTheory.Langlands.FRep.TestJordan
import OAI.NumberTheory.Langlands.FRep.Order
import OAI.NumberTheory.Langlands.FRep.RootsClass
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.SameJordan
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Reading Jordan data by ranks
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open _root_.Filter

noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

/-- Root bound needed on the left. -/
def Bound (X : FRep (QpBar p) (AbsGal F)) (β : ℝ) : Prop :=
  ∀ v, X.BigGood v → ∀ t ∈ X.aFrobRoots v,
    IsIntegral ℤ t ∧ AllNormLe t ((v.q : ℝ) ^ β)

/-- A filter supporting rank tests. -/
def SampleFilter (l : Filter (FinPlace F)) : Prop :=
  ∃ S u, SampleSet S u ∧ l = cofinite ⊓ 𝓟 S

variable {l : Filter (FinPlace F)} {v : FinPlace F}

theorem SampleFilter.le_cofinite (h : SampleFilter l) : l ≤ cofinite :=
  let ⟨_, _, _, e⟩ := h
  e.le.trans inf_le_left

theorem Bound.recognized (h : X.Recognized ι E β) : Bound X β :=
  fun v hv t ht => ⟨h.integral v hv t ht, h.bound v hv t ht⟩

theorem Bound.mem (h : Bound X β) (hv : X.BigGood v) (t) (ht : t ∈ X.aFrobRoots v) :
    t ∈ Set.range ι :=
  (range_emb_iff _ _).mpr (h v hv t ht).2.1

theorem Expansion.roots_support (c : Expansion X) :
    c.support.aFrobRoots v ⊆ X.aFrobRoots v := by
  intro t ht
  rw [FRep.aFrobRoots, support, FRep.roots_pi, Multiset.mem_sum] at ht
  obtain ⟨i, _, hi⟩ := ht
  rw [FRep.copies, FRep.roots_pi, Multiset.mem_sum] at hi
  obtain ⟨_, _, hi⟩ := hi
  exact Multiset.mem_of_le ((c.embeds i).roots_le _) hi

namespace RankJ

variable (J : RankJ) (hl : SampleFilter l) (c : Expansion X) (d : Expansion Y)
include J hl

theorem virtual {a b} (h : Match ι ι' E β l (c.chorus a).char (d.chorus b).char)
    (hx : X.BigGood v) (hy : Y.BigGood v) (f) :
    (c.chorus a).rank ι v f = (d.chorus b).rank ι' v f := by
  obtain ⟨S, u, hs, rfl⟩ := hl
  exact J.eq (c.chorusOK _) (d.chorusOK _) ⟨S, u, hs, h.matches_chorus⟩
    (c.chorusGood _ hx) (d.chorusGood _ hy) _

theorem mult (h : Match ι ι' E β l X.char Y.char)
    (hx : X.BigGood v) (hy : Y.BigGood v) (f) :
    (c.chorus c.mult).rank ι v f = (d.chorus d.mult).rank ι' v f :=
  J.virtual hl c d (by rw [c.char_mult, d.char_mult]; exact h) hx hy f

theorem support (hb : Bound X β) (h : Match ι ι' E β l X.char Y.char)
    (hx : X.BigGood v) (hy : Y.BigGood v) :
    SameJordan ι ι' (c.support.ρ v.aFrob) (d.support.ρ v.aFrob) := by
  apply FRep.sameJordan_of_testRank
  · exact fun t ht => hb.mem hx t (c.roots_support ht)
  intro f
  rw [← c.rank_mult, ← d.rank_mult]
  exact J.mult hl c d h hx hy f

/-- Now the traces of both supports are common in the same finite field. The
field assertion uses comparison with self after changing embedding. -/
theorem support_match (hb : Bound X β) (h : Match ι ι' E β l X.char Y.char) :
    Match ι ι' E β l c.support.char d.support.char := by
  apply Match.of_roots h.finite h.nonneg
  · filter_upwards [c.ok.eventually_bigGood.filter_mono hl.le_cofinite] with v hv
    exact fun t ht => hb v hv t (c.roots_support ht)
  apply Eventually.filter_mono hl.le_cofinite
  filter_upwards [c.ok.eventually_bigGood, d.ok.eventually_bigGood] with v hx hy
  obtain ⟨t, ht, he⟩ := FRep.descent_aFrobTrace_of_roots (ι := ι) (E := E) fun j hj =>
    (J.support hl c c hb (h.self hj) hx hx).roots
  obtain ⟨s, hs, hs'⟩ := FRep.pair_aFrobTrace_of_roots (J.support hl c d hb h hx hy).roots
  obtain rfl := ι.injective (he.symm.trans hs)
  exact ⟨_, ht, he, hs'⟩

theorem cutoff (hb : Bound X β) (h : Match ι ι' E β l X.char Y.char) (r : ℚ) :
    Match ι ι' E β l (c.chorus (c.cutoff r)).char (d.chorus (d.cutoff r)).char := by
  convert (h.int (r.den : ℤ)).add ((J.support_match hl c d hb h).int (-r.num)) using 1 <;>
    funext g <;> simp [Expansion.char_cutoff, sub_eq_add_neg]

include c d

theorem jordan (hb : Bound X β) (h : Match ι ι' E β l X.char Y.char)
    (hx : X.BigGood v) (hy : Y.BigGood v) :
    SameJordan ι ι' (X.ρ v.aFrob) (Y.ρ v.aFrob) :=
  FRep.sameJordan_of_testRank _ _ _ _ _ _ (hb.mem hx) fun f =>
    c.testRank_eq d (J.mult hl c d h hx hy f)
      fun r => J.virtual hl c d (J.cutoff hl c d hb h r) hx hy f

theorem compare_match (hb : Bound X β) (h : Match ι ι' E β l X.char Y.char) :
    X.RecognizedPair ι Y ι' := by
  refine ⟨?_, fun _ => J.jordan hl c d hb h⟩
  obtain ⟨w, hx, hy⟩ := (c.ok.eventually_bigGood.and d.ok.eventually_bigGood).exists
  exact (J.jordan hl c d hb h hx hy).dim

end RankJ

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
