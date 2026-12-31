module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.GlazingArrow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Batch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Prices.Eligible

/-! # Glazing is tight along a live batch -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {A C : Box L}
variable {f g : Profile G}

omit [R.Ambient] in
lemma epic_fare (X Y : R.Bundle) {r : Mor X.obj Y.obj} (e : r.Epic) :
    X.d (X.map Y r).ker = ((X.deg - Y.deg : ℝ) : EReal) := by
  rw [(X.isSat_ker Y _).d_eq]
  have d := R.deg_exact ⟨r.ker.incl_monic,r.exact_ker,e⟩
  congr 1
  exact (sub_eq_of_eq_add d).symm

omit [R.Ambient] in
lemma slot_fare (slots : l.HasSlots) {w} (hf : l.SlotOK w f) (le : f ≤ A.profile) :
    (t.S A w).d (l.slotK A w f) = (((t.S A w).deg - (l.slots.slot w f).deg : ℝ) : EReal) := by
  rw [← epic_fare _ _ (slots.valid.boxMap_epic _ hf le), ← Bundle.fiber_ker,
    slots.valid.boxMap_ker _ hf le, (hf.regular A w).fiber_sat]

lemma Kit.clipped (k : Kit l m) (ef : l.Eligible f) (A : Box L) :
    l.SlotOK 0 (f ⊓ A.profile) :=
  k.prices.slotOK_iff.mpr
    ⟨(k.prices.lattice ef (k.box 0 A).eligible).2, .inr ⟨A,inf_le_right⟩⟩

namespace Batch

abbrev fog (B : Batch I k) (A : Box L) (w) (f : Profile G) (i) : (B.wall A w i).Cut :=
  (B.q i).glaze A _ f

namespace Live

variable (h : B.Live U)
include h

lemma fog_fit (w) (hf : l.SlotOK 0 f) (le : f ≤ A.profile) :
    Tendsto (fun i => (B.wall A w i).d (B.fog A w f i)) U.f
      (𝓝 (((t.S A w).deg - (l.slots.slot w f).deg : ℝ) : EReal)) := by
  refine (EReal.tendsto_coe.mpr ((h.wall_deg A w).sub (h.jet_deg hf w))).congr (fun i => ?_)
  rw [fog, (B.q i).glaze_kernel (hf.all_width _) le]
  exact (epic_fare _ _ ((B.q i).res_epic (k.box _ A) (hf.all_width _) le)).symm

lemma fog_limit (A : Box L) (w) (ef : l.Eligible f) :
    Tendsto (fun i => (B.wall A w i).d (B.fog A w f i)) U.f
      (𝓝 ((t.S A w).d (l.slotK A w f))) := by
  have hf := k.clipped ef A
  rw [← (k.dark _ _).clip, slot_fare k.prices.slots (hf.all_width w) inf_le_right]
  refine (h.fog_fit w hf inf_le_right).congr (fun i => ?_)
  rw [fog, ((B.q i).glazing ..).clip]

lemma fog_tight (A : Box L) (w) (f) :
    Tight U (B.wall A w) (B.fog A w f) := by
  rw [tight_iff]
  intro ε hε
  let := k.prices.ambient
  obtain ⟨g,hg,close⟩ := (k.separation.dense k.label k.tape).exists_dist_lt f hε
  have eg := Tape.Label.RegularLSC.eligible hg
  obtain ⟨c,_,hc⟩ := EReal.exists_between_coe_real
    (bot_lt_iff_ne_bot.mpr (Bundle.d_ne_bot.mpr (hg.1 A w)))
  refine ⟨c,B.fog A w g,?_⟩
  filter_upwards [(h.fog_limit A w eg).eventually (le_mem_nhds hc),
    (h.rank.mul_const (dist f g)).eventually (gt_mem_nhds (show 1 * dist f g < ε by simpa using close))]
    with i d z
  exact ⟨d,lt_of_le_of_lt (((B.q i).glazing A _).toIsKernel.rdist_le f g) z⟩

end Live
end Batch
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
