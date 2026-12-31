module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Target
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Engine
public import OAI.NumberTheory.Langlands.Space
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Apply
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.SectionProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Price
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.ChipRules

/-!
# Capacity for a finite request

The polylog price allows summing over up to three chips and absorbing slack.
Pass to a sufficiently wide stage on the reel; this works jointly for the entire
request, over every cut with the indicated remaining width.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
open Thick Packet Filter SFR SFR.Chips

variable {K P : GField} {r : Request K P} {Ω : Type} {L : Panel.Law Ω}
  {c₀ B c : ℝ} {g : Reel r Ω} {t : Test K}
  (cap : Capacity c₀ B)
  (price : Price B (logPrime r.anchor) c)
  (hg : g.Ready L c₀)
  (ht : t.OK)

include ht in
private theorem positive (hc : 8 ≤ c) : 0 < t.error c := by
  have rd : 0 ≤ NumberField.rootDiscr K := by rw [NumberField.rootDiscr_def]; positivity
  have hW := div_nonneg ht.width ht.order.le
  have hT := mul_nonneg (div_nonneg ht.narrow.radius.le ht.order.le)
    (add_nonneg ht.degree ht.total)
  have hS := ht.narrow.radius
  have hw := ht.order
  exact mul_pos (by positivity) (mul_pos (by linarith)
    (pow_pos (Real.log_pos (by linarith [ht.narrow.one])) _))

private theorem double :
    t.error (2*c) = 2 * t.error c := by
  unfold Test.error error
  dsimp only
  ring

private def chipFee (t : Test K) (c : ℝ) (j : Index t.J) : ℝ :=
  K.d * (t.W * cost t.w (part t.J j) + t.d * mass t.w (part t.J j) + 2*(t.error c / 3))

include ht in
private theorem fee (hc : 8 ≤ c) : ∑ j, chipFee t c j ≤ t.cap (2*c) := by
  simp only [chipFee, ← Finset.mul_sum, Finset.sum_add_distrib, sum_mass, sum_cost]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Test.cap, double]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have := positive ht hc
  have hf : (Fintype.card (Index t.J) : ℝ) ≤ 3 := by exact_mod_cast few ht.narrow
  nlinarith

include cap price hg ht in
private theorem chip (j : Index t.J) :
    ∀ᶠ i in g.U.f, ∀ (C : Chart (g.A i)), C.Law →
      ∀ ν, FitsCut (g.D i) ν → rest (g.D i) ν = t.W →
        Ticket C ν t.d t.T t.w (part t.J j) (chipFee t c j) := by
  obtain ⟨e, hb, he⟩ :=
    price.apply ht.width ht.degree ht.total ht.order (narrow ht.narrow j) (Chips.ne _ j)
  have he' : e ≤ t.error c / 3 := he
  have hε : 0 < t.error c / 3 := by have := positive ht price.large; positivity
  have hp := cap (r := r) ht.width ht.degree ht.total ht.order (thin _ j) hb hε
  filter_upwards [hg.tendsto.eventually hp] with i hi
  intro C hC ν hν hW
  obtain ⟨U, hU⟩ := hi hg.price (hg.good i) hC hν hW
  refine ⟨U, ?_⟩
  rw [gap_eq, sup_comm]
  refine hU.trans (EReal.coe_le_coe (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [add_assoc, two_mul]
  exact add_le_add le_rfl (add_le_add he' le_rfl)

include cap price hg ht in
private theorem earn [OrbitLaw] :
    ∀ᶠ i in g.U.f, ∀ (C : Chart (g.A i)) (M : Ledger (g.A i)), C.Law → Sections M →
      Earned (2*c) C M t := by
  filter_upwards [hg.tendsto.eventually (eventually_ge_atTop (t.w * logPrime r.anchor)),
    eventually_all.mpr (chip cap price hg ht)] with i hw pay
  intro C M hC hM
  apply earned_of_ticket ht (hg.good i) hC hM hw
  intro ν hν hW
  have all := Ticket.many (hg.good i) hC hν ht.degree ht.total ht.order.le hw
    (fun j => pay j C hC ν hν hW) Finset.univ
  rw [cover] at all
  exact all.mono (fee ht price.large)

public theorem of_inputs [ChartAPI] [OrbitLaw] (boxes : AR.BoxesThm) :
    ForReels := by
  intro c₀ hc₀ anchor
  obtain ⟨B, hB, cap⟩ := ChartAPI.capacity hc₀
  obtain ⟨c, price⟩ := Price.exists_price hB (logPrime anchor)
  refine ⟨2*c, by linarith [price.large], ?_⟩
  intro K P r he Ω L g hg tests
  subst anchor
  let T := {t : Test K // t ∈ tests ∧ t.OK}
  have : Finite T := Finite.of_injective
    (fun t : T => (⟨t.val, t.property.1⟩ : ↥tests)) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  have hall := eventually_all.mpr (fun t : T => earn cap price hg t.property.2)
  filter_upwards [hall] with i hi
  exact ⟨ChartAPI.chart (hg.good i),
    sections_of_boxes boxes Subtype.val_injective _ ((hg.good i).tower.flat 0) (g.A i).clock,
    fun C M hC hM t ht hok => hi ⟨t, ht, hok⟩ C M hC hM⟩

public theorem to_result (reel : ReelTheorem) (h : ForReels) : Result := by
  obtain ⟨c₀, hc₀, build⟩ := reel
  intro anchor
  obtain ⟨c, hc, h⟩ := h c₀ hc₀ anchor
  refine ⟨c, hc, ?_⟩
  intro K P r he hr tests d₀
  obtain ⟨L, g, _, hg⟩ := build r hr Unit 1 zero_lt_one
  obtain ⟨i, ⟨⟨C, hC⟩, ⟨M, hM⟩, hi⟩, hD⟩ :=
    ((h he g hg tests).and (hg.tendsto.eventually (eventually_ge_atTop d₀))).exists
  exact ⟨_, _, _, _, C, M, hD, hg.good i, hC, hM, hi C M hC hM⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
