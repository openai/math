module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Mask

/-!
# Jet comparison on all facet intervals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac
open Filter Topology

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

local notation "col" => AF.sub (tLeft C.gen)
local notation "F₀" => r.facet B w
local notation "J" => r.arrayJet B w C Y

variable [LengthComplete R.G]

omit [LengthComplete R.G] in
lemma facet_inter {f} (fit : ∀ i, f i ≤ B.profile) :
    rk (J ⊓ col (F₀ f)) = rk Y * rk (F₀ f) := by
  rw [jet_eq, facet, Mixer.row, ← Mix.inf, Mixer.rank, Mixer.rank, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (rk Y)]
  refine congrArg _ ?_
  have g := (h.slots i).grade h.code.core B (w + r.offset i) (fit i) le_rfl
  have a := g.size
  have b := g.rank
  rw [(h.slots i).bottom, Sb.rk_bot, sub_zero] at a
  unfold Slot.gr Slot.den at b
  rw [(h.slots i).bottom, AF.sub_bot, grCut, sup_bot_eq, Sb.rk_bot, sub_zero, ← a] at b
  rw [mul_comm]; exact b

lemma thin {ε : ℝ} (pos : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧
      ∀ (B : Box L) (w : ℝ) {f g} (z), f ≤ g → (∀ i, g i ≤ B.profile) →
        (∀ i, Profile.Thin (g i - f i) U c z) →
        dist (grCut (col (r.facet B w g)) (col (r.facet B w f)) (r.arrayJet B w C Y))
          (grCut (col (r.facet B w g)) (col (r.facet B w f))
            ((tRight (r.S B w).gen).sub (h.model z))) ≤
          (rk (r.facet B w f) - rk (r.facet B w g)) * ε := by
  choose U hut using fun i => (h.slots i).thin h.code.core ε pos
  choose d hd k using fun i => (hut i).2
  obtain ⟨c,hc,ch⟩ : ∃ c, 0 < c ∧ ∀ i, c ≤ d i :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (hd i)))).exists
  refine ⟨_, iInter_mem.mpr (fun i => (hut i).1), c, hc, ?_⟩
  intro A v f g z fg fit sm
  rw [h.ready.facet_rank A v fg fit, Finset.sum_mul, jet_eq,
    (r.mixer A v).column C]
  simp only [grCut, facet, Mixer.row, ← Mix.inf, ← Mix.sup]
  rw [Mixer.dist]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h.model_eq i, mul_assoc (r.coeff i).rank, mul_assoc (r.coeff i).rank]
  exact mul_le_mul_of_nonneg_left (k i A _ z (fg i) (fit i)
    ((sm i).mono (Set.iInter_subset _ _) (ch i))) (R.rank_nonneg _)

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
