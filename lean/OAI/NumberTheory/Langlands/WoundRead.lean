module

public import OAI.NumberTheory.Langlands.IndepPair.Wound
public import OAI.NumberTheory.Langlands.RectReads
public import OAI.NumberTheory.Langlands.PairInd

/-!
# Read moving cuts over passive grids

The rank inequalities here use raw ranks in both factors.
In particular the grid law has total mass equal to the passive rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {L N : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice N] [Ranked N] [CutOK N]

namespace RectReader

variable {R : RectReader Ω L N}
    {f g : Ω → L} {y z : N}

lemma Reads.rk_inf_right (hf : R.Reads f y) {s : Set Ω} (hs : UpperEvent s) :
    rk (y ⊓ R.right s) = ∫ ω in s, rk (f ω) ∂R.law := by
  rw [← top_rect, (hf.inf (R.reads_rect ⊤ hs)).rk_eq, ← integral_indicator hs.meas]
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  by_cases h : ω ∈ s <;> simp [h]

lemma Reads.gap_eq (hf : R.Reads f y) (hg : R.Reads g z) :
    gap y z = ∫ ω, gap (f ω) (g ω) ∂R.law := by
  simp only [Langlands.gap_eq]
  rw [(hf.sup hg).rk_eq, hg.rk_eq, integral_sub (hf.sup hg).integrable hg.integrable]

lemma Reads.rdist_eq (hf : R.Reads f y) (hg : R.Reads g z) :
    rdist y z = ∫ ω, rdist (f ω) (g ω) ∂R.law := by
  simp only [Langlands.rdist_eq]
  rw [(hf.sup hg).rk_eq, (hf.inf hg).rk_eq,
    integral_sub (hf.sup hg).integrable (hf.inf hg).integrable]

end RectReader

namespace IndepPair

variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
    (P : IndepPair L M N)
    {x : ℝ → L}

omit [CutOK M] in
lemma reads_wound {G : Grid Ω M} {F : Score M} {f : Ω → ℝ}
    (rf : G.Realizes F f) (hx : Monotone x) :
    (P.reader G).Reads (fun ω => x (f ω)) (P.wound x F) := by
  simp_rw [wound, ← rf.cut_ge]
  exact (P.reader G).reads_slit rf.meas rf.mono hx

lemma rk_wound (hx : Monotone x) (F : Score M) :
    rk (P.wound x F) = ∫ t, rk (x t) ∂F.law :=
  (P.reads_wound F.realizes hx).rk_eq

lemma wound_min (hx : Monotone x) (F H : Score M) :
    P.wound x (F ⊓ H) = P.wound x F ⊓ P.wound x H := by
  have f := F.realizes_fst H
  have h := F.realizes_snd H
  refine (P.reads_wound (f.inf h) hx).unique ?_
  refine ((P.reads_wound f hx).inf (P.reads_wound h hx)).congr (.of_forall fun t => ?_)
  dsimp only
  rcases le_total t.1 t.2 with h | h
  · rw [min_eq_left h, inf_eq_left.mpr (hx h)]
  · rw [min_eq_right h, inf_eq_right.mpr (hx h)]

lemma rdist_wound {y : ℝ → L} (hx : Monotone x) (hy : Monotone y) (F H : Score M) :
    rdist (P.wound x F) (P.wound y H) =
      ∫ t, rdist (x t.1) (y t.2) ∂F.pairLaw H := by
  rw [← Score.law_pairGrid]
  exact (P.reads_wound (F.realizes_fst H) hx).rdist_eq (P.reads_wound (F.realizes_snd H) hy)

lemma wound_inf_family {y : ℝ → L} (hx : Monotone x) (hy : Monotone y) (F : Score M) :
    P.wound (fun t => x t ⊓ y t) F = P.wound x F ⊓ P.wound y F :=
  (P.reads_wound F.realizes (hx.inf hy)).unique
    ((P.reads_wound F.realizes hx).inf (P.reads_wound F.realizes hy))

lemma wound_inf_left (hx : Monotone x) (F : Score M) (z : L) :
    P.wound x F ⊓ P.left z = P.wound (fun t => x t ⊓ z) F := by
  simpa using (P.wound_inf_family hx (y := fun _ => z) monotone_const F).symm

section

variable (hx : Monotone x) {a b c : ℝ}
    (hc : ∀ t ∈ Set.Icc a b, rk (x t) = c * t)

include hx hc

/-- If active cuts have rank linear in the parameter, then
pairing the wound cut against a passive cut is like pairing
the passive score itself. -/
lemma rk_wound_inf_right {F : Score M} (hf : F.InRange a b) (z : M) :
    rk (P.wound x F ⊓ P.right z) = c * F.pair (.ind z) := by
  have f := F.realizes_fst (.ind z)
  have g := F.realizes_snd (.ind z)
  let G := F.pairGrid (.ind z)
  let s := {t : ℝ × ℝ | 1 ≤ t.2}
  have hs : UpperEvent s := g.event_ge 1
  have hz : G.cut s = z := by
    simpa [not_le.mpr (zero_lt_one (α := ℝ))] using g.cut_ge 1
  rw [← hz, f.pair_ind hs, ← integral_const_mul]
  change rk (_ ⊓ (P.reader G).right s) = _
  rw [(P.reads_wound f hx).rk_inf_right hs]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [(f.inRange_iff _ _).mp hf] with t ht using hc _ ht

lemma rk_wound_linear {F : Score M} (hf : F.InRange a b) :
    rk (P.wound x F) = c * F.mean := by
  simpa using P.rk_wound_inf_right hx hc hf ⊤

lemma rdist_wound_linear {F H : Score M} (hf : F.InRange a b) (hh : H.InRange a b) :
    rdist (P.wound x F) (P.wound x H) = c * F.d1 H := by
  rw [P.rdist_wound hx hx, Score.d1, ← integral_const_mul, ← Score.law_pairGrid]
  apply integral_congr_ae
  filter_upwards [((F.realizes_fst H).inRange_iff _ _).mp hf,
    ((F.realizes_snd H).inRange_iff _ _).mp hh] with t ht hu
  rcases le_total t.1 t.2 with h | h
  · rw [rdist_of_le (hx h), hc _ ht, hc _ hu,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), mul_sub]
  · rw [rdist_comm, rdist_of_le (hx h), hc _ ht, hc _ hu,
      abs_of_nonneg (sub_nonneg.mpr h), mul_sub]

end

end IndepPair

end OAI.NumberTheory.Langlands
