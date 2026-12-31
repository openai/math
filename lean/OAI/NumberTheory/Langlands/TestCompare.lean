module

public import OAI.NumberTheory.Langlands.BraidPrep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSqueeze
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.BraidSupport
public import OAI.NumberTheory.Langlands.IdealExtend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
import OAI.NumberTheory.Langlands.Profile.ShadowBasic

/-!
# Comparing ideal assignments on a cone

Only one direction needed, and only across strict test heights.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Profile _root_.MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
  {μ : Measure (TimeGroup G)}

namespace Profile.ContactTest

variable {b : Profile G}

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] in
theorem asCone (hb : b.ContactTest) : ConeTest b :=
  ⟨b.nonneg,hb.continuous,b.hasCompactSupport,hb.off⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem pad (hb : b.ContactTest) (μ : Measure (TimeGroup G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Profile G, d.ContactTest ∧ d.Covers b.shadow ∧
      ∫ z, ‖d z - b z‖ ∂μ ≤ ε := by
  obtain ⟨a,ha,_,ha',_⟩ := exists_bump b.hasCompactSupport hb.off isOpen_univ (subset_univ _)
  let m := ∫ z, a z ∂μ
  have hm : 0 < max m 1 := one_pos.trans_le (le_max_right ..)
  have ht := div_pos hε hm
  let t : ℝ≥0 := ⟨_, ht.le⟩
  refine ⟨_, hb.add (ha.smul t), fun p hp => ?_, ?_⟩
  · change _ < _ + (t : ℝ) * a _
    rw [ha' _ (b.fst_shadow hp), mul_one]
    exact (b.le_of_shadow hp hb.continuous.continuousAt).trans_lt (lt_add_of_pos_right _ ht)
  · have e z : ‖(b+t • a) z - b z‖ = (t : ℝ) * a z := by
      change ‖b z + ↑t * a z - b z‖ = _
      rw [add_sub_cancel_left, Real.norm_of_nonneg (mul_nonneg t.coe_nonneg (a.nonneg z))]
    simp_rw [e,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_left m 1) ht.le).trans_eq (div_mul_cancel₀ _ hm.ne')

end Profile.ContactTest
omit [IsTopologicalGroup G] in
theorem FiniteOffOne.paired (hμ : FiniteOffOne μ) {f} (hf : InCone μ f) :
    ∃ b d : ℕ → Profile G, (∀ n, (b n).ContactTest) ∧ (∀ n, (d n).ContactTest) ∧
      (∀ n, (d n).Covers (b n).shadow) ∧
      Tendsto (fun n => ∫ z, ‖b n z - f z‖ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ z, ‖d n z - f z‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨a,h,lim⟩ := hμ.approx_seq hf
  let b (n) : Profile G := ⟨a n,.of_continuous (h n).continuous (h n).compact,(h n).nonneg⟩
  have hb n : (b n).ContactTest := ⟨(h n).continuous,(h n).away⟩
  obtain ⟨e,_,he,el⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose d hd hdb k using fun n => (hb n).pad μ (he n)
  refine ⟨b,d,hb,hd,hdb,lim,?_⟩
  have hi := el.add lim
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun _ => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
  refine le_trans ?_ (add_le_add (k n) le_rfl)
  have bi := ((hb n).asCone.cone hμ).integrable
  have di := ((hd n).asCone.cone hμ).integrable
  refine le_trans ?_ (integral_add (di.sub bi).norm (bi.sub hf.integrable).norm).le
  exact integral_mono (di.sub hf.integrable).norm
    ((di.sub bi).norm.add (bi.sub hf.integrable).norm) (fun _ => norm_sub_le_norm_sub_add_norm_sub ..)
end

open FundamentalCurve
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]

namespace ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G}

/-- Internal package of prerequisites. -/
structure Gear (l : t.Label G) : Prop extends l.BraidPrep where
  firm {A} : l.Regular A → Jet.Firm l A
  rational {A w} : l.Regular A → 0 ≤ w → (t.T w).Rational (l.kernel w A)

/-- A marker's lower bound, phrased in tape subobjects. -/
def etched (l : t.Label G) (w : ℝ) (A C : Profile G) (I : R.Ideal) : Prop :=
  (t.T w).sat (l.kernel w C) ≤ I.act (t.T w).obj ⊔ (t.T w).sat (l.kernel w A)

namespace Gear

variable (g : l.Gear) {w : ℝ} {A C : Profile G}

include g

lemma ok (ha : l.RegularLsc A) (hw : A.mass < w) : l.slots.OK w A :=
  ha.slot_ok (g.firm ha.regular) hw

lemma rank_pos (ha : l.RegularLsc A) (hw : A.mass < w) (pos : 0 < A.mass) :
    0 < (l.slots.slot w A).rank :=
  ha.rank_slot_pos g.slots (g.firm ha.regular) hw pos
lemma etch (ha : l.RegularLsc A) (hw : A.mass < w) (I : R.Ideal) :
    l.etched w A C I ↔ l.mark w A C ≤ I.act _ := by
  have o := g.ok ha hw
  have push : (l.eval w A).push (I.act _) = I.act _ := by
    rw [I.push_act, (g.slots.valid.eval_epic o hw).range, I.actSub_top]
  rw [etched, mark, ← push, Mor.push_le_iff, Mor.pull_push,
    g.slots.valid.eval_ker o (A.mass_nonneg.trans hw.le)]

end Gear

def MatchesMark (l : t.Label G) : Prop :=
  ∀ {w A C}, l.BraidOK w 0 A C →
    let f := l.slots.inc w 0 (0 + A) ≫ₐ l.slots.res w (0 + A) A
    f.IsIso ∧ f.push (l.slots.braid w 0 A C).range = l.mark w A C

end ArithmeticIntersections.Tape.Label

namespace ArithmeticIntersections.PrimeMotion.TracksIdeals

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G}
  {I : (TimeGroup G → ℝ) → R.Ideal} (k : TracksIdeals I l)
  {w : ℝ} {A C b : Profile G}
include k

lemma lower (g : l.Gear) (ok : l.BraidOK w 0 A C)
    (hb : b.ContactTest) (cov : C.Covers (grow A.shadow b.shadow)) :
    l.etched w A C (I b) :=
  (g.etch ok.left ok.left_lt _).mpr (k.erode ok.left ok.right ok.left_lt hb cov)
lemma upper_mark (match_ : l.MatchesMark) (ok : l.BraidOK w 0 A C)
    (hb : b.ContactTest) (cov : b.Covers (upper A C)) :
    (I b).act _ ≤ l.mark w A C := by
  have ⟨e,h⟩ := match_ ok
  refine le_trans ?_ ((Mor.push_mono _ (k.cap ok hb cov)).trans_eq h)
  rw [Ideal.push_act, e.epic.range, Ideal.actSub_top]

lemma upper_of_etch (g : l.Gear) (match_ : l.MatchesMark)
    (ok : l.BraidOK w 0 A C) (pos : 0 < A.mass)
    (hb : b.ContactTest) (cov : b.Covers (upper A C)) {J} (h : l.etched w A C J) :
    I b ≤ J :=
  (Ideal.act_order _ _ _ (g.rank_pos ok.left ok.left_lt pos)).mp
    ((k.upper_mark match_ ok hb cov).trans ((g.etch ok.left ok.left_lt _).mp h))

end ArithmeticIntersections.PrimeMotion.TracksIdeals

/-- Input to persistence proofs. -/
class FundamentalCurve.GearTheory : Prop where
  gear {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
      {m : PrimeMotion B.P G} {L : ℝ} {t : Tape B.P L} {l : t.Label G} :
    l.Speaks m → l.Gear

end OAI.NumberTheory.Langlands
