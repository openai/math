module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeOverlap
public import OAI.NumberTheory.Langlands.Profile.Pull
import all OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Contact
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Triangle
import OAI.NumberTheory.Langlands.OverlapExt
import OAI.NumberTheory.Langlands.ContactSupport

import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# From overlap witnesses to contact laws
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Contact ArithmeticIntersections Arith Function _root_.MeasureTheory TimeGroup

variable {B : Base} {T : Tower B}

section

variable (L : T.Level) [SecondCountableTopology L.K]

/-- A contact candidate at one evaluation. -/
def Witness {v} (e : (B.compact v).Eval) (μ : Measure L.Z) : Prop :=
  FiniteOffOne μ ∧
    ∀ {r} {t : Tape B.P r} {l : t.Label L.K}, L.IsTape l →
      OverlapLaw μ t.mult (e.tapeOverlap (B.compact v).canSpec l)

def Witnessed : Prop := ∀ v (e : (B.compact v).Eval), ∃ μ, L.Witness e μ

theorem Witnessed.witness_eval [B.R.NeutralTensor] (h : L.Witnessed) (x : L.CompactPt) :
    L.Witness x.eval (L.contact x) := by
  obtain ⟨μ,hμ⟩ := h x.label x.eval
  let P (ν : Measure L.Z) := FiniteOffOne ν ∧
      ∀ [SecondCountableTopology L.K] {r} {t : Tape B.P r} {l : t.Label L.K},
        L.IsTape l → OverlapLaw ν t.mult
          (x.eval.tapeOverlap (B.compact x.label).canSpec l)
  have hm : P μ := ⟨hμ.1, fun hl => hμ.2 hl⟩
  have hw : P (L.contact x) := Classical.epsilon_spec (p := P) ⟨μ,hm⟩
  exact ⟨hw.1, fun hl => hw.2 hl⟩

end

variable [HaveAtlas] [Windows] [B.Valid] [T.Valid]
  {L : T.Level} [SecondCountableTopology L.K]

theorem Witness.covariance {v v'} {e : (B.compact v).Eval} {e' : (B.compact v').Eval}
    {μ ν} (h : L.Witness e μ) (h' : L.Witness e' ν)
    {z : L.Z} (hz : z • L.compactPt v e = L.compactPt v' e') :
    ν = μ.map (fun u => z * u * z⁻¹) := by
  obtain ⟨a,_,_⟩ := HaveAtlas.valid T
  have hl := a.proj_isTape L
  exact OverlapLaw.covariance z (h'.2 hl) (h.2 hl) h'.1 h.1.zero (Windows.packet hl).pos
    (fun _ _ hw _ _ _ => ((Windows.bridge hl).tapeOverlap_translate z hz hw ..).symm)

namespace Witnessed

open MeasureTheory.Langlands

variable (h : L.Witnessed)

include h

theorem witness (v) (e : (B.compact v).Eval) : L.Witness e (L.contact (L.compactPt v e)) := by
  obtain ⟨μ,hμ⟩ := h v e
  have hm := h.witness_eval L (L.compactPt v e)
  have he := hμ.covariance hm (z := 1) (by simp)
  rwa [he, show (fun u : L.Z => 1 * u * 1⁻¹) = id by funext u; simp, Measure.map_id]

theorem smul (x : L.CompactPt) (z : L.Z) :
    L.contact (z • x) = (L.contact x).map (fun u => z * u * z⁻¹) :=
  (h.witness_eval L x).covariance (h.witness_eval L _) (by simp)

variable [RankQuotients.{0}] [TangentAPI] [EvalRank] [ChamberGrade]

open scoped Pointwise in
theorem support (x : L.CompactPt) {z : L.Z} (hz : z ≠ 1) :
    z ∈ (L.contact x).support ↔ z ∈ stab L.K x := by
  obtain ⟨a,_,_⟩ := HaveAtlas.valid T
  have hl := a.proj_isTape L
  have pk := Windows.packet hl
  have hwit := h.witness_eval L x
  have := Windows.specContact B (B.compact x.label)
  refine support_of_split (stab L.K x) (stab L.K x).isClosed'
    (d := L.tanOverlap x.pt (a.proj L)) ?_ ?_ ?_ hz
  · intro A E w hd hw
    apply x.eval.d_pos_iff (hwit.2 hl) pk.pos (hd.mono (subset_tsupport _) (subset_tsupport _)) hw.le
    have h0 := (add_nonneg A.mass_nonneg E.mass_nonneg).trans hw.le
    have ht := (Windows.bridge hl).tendsto_div (e := x.eval) pk h0 A E
    rwa [x.compactPt_eval] at ht
  · intro A E w _ hw hd
    unfold tanOverlap
    rw [pk.split x.pt hw.le, sub_eq_zero]
    · exact (Sb.rk_top (a.tape.T w).gen).symm
    · apply Set.disjoint_left.mpr
      rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
      refine @Set.disjoint_left.mp hd (u⁻¹*v) ⟨u⁻¹,?_,v,subset_tsupport _ hv,rfl⟩ ?_
      · simpa using subset_tsupport _ hu
      · change _ • x = x
        apply CompactPt.ext
        change (v : L.Z) • x.pt = (u : L.Z) • x.pt at he
        rw [CompactPt.pt_smul, mul_smul, he, inv_smul_smul]
  · intro A w u hw hu ha
    change u • x = x at hu
    have h0 := ha.le.trans hw
    rw [tanOverlap, ← pk.tanKernel_smul _ _ h0, ← CompactPt.pt_smul, hu, sup_idem,
      pk.rk_tanKernel _ h0, pk.codim _ h0, min_eq_right hw]
    exact mul_pos pk.pos ha

theorem laws : L.ContactLaws where
  good_contact x := by
    obtain ⟨a,_,_⟩ := HaveAtlas.valid T
    have hl := a.proj_isTape L
    have pk := Windows.packet hl
    have hwit := h.witness_eval L x
    have := Windows.specContact B (B.compact x.label)
    refine ⟨hwit.1, fun hz => h.support x hz, ?_, ?_, ?_⟩
    · rw [mapOrZero_eq_map (by fun_prop)]
      exact (hwit.2 hl).inversion hwit.1 pk.pos (fun _ _ _ _ _ _ => x.eval.overlap_comm ..)
    · intro z hz
      rw [mapOrZero_eq_map (by fun_prop), ← h.smul x z, show z • x = x from hz]
    · intro I J r hi hj _ _ hn hr
      exact triangle pk.toRankedPackets (hwit.2 hl) hi hj hr hwit.1 hn
  contact_smul := h.smul
  contactLaws hl :=
    { Windows.packet hl with
      tendsto_div := fun v _ _ hw _ _ =>
        letI := Windows.specContact B (B.compact v)
        (Windows.bridge hl).tendsto_div (Windows.packet hl) hw ..
      overlapLaw := fun v e => (h.witness v e).2 hl }

end Witnessed

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open FundamentalCurve.Contact _root_.MeasureTheory

variable {R : Arith} {P : PrimePlaces R} {r : ℝ} {t : Tape P r}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
      [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {l : t.Label G} {m : t.Label H} {v : R.Place} {e : v.Eval}
    {μ : Measure (TimeGroup G)} {ν : Measure (TimeGroup H)}

theorem map_contact
    (hl : OverlapLaw μ t.mult (e.tapeOverlap v.canSpec l))
    (hm : OverlapLaw ν t.mult (e.tapeOverlap v.canSpec m))
    (hf : FiniteOffOne μ) (hp : 0 < t.mult) (φ : H →ₜ* G)
    (hs : Function.Surjective φ)
    (he : ∀ w, 0 ≤ w → ∀ A : Profile G, m.kernel w (A.pull φ) = l.kernel w A) :
    μ = mapOffOne (TimeGroup.map φ) ν := by
  apply hl.unique _ hf (mapOffOne_one ..) hp
  refine OverlapLaw.map φ hs hm ?_
  intro w d hw _ A B
  unfold Arith.Place.Eval.tapeOverlap
  rw [he _ hw, he _ hw]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower.Level Contact

class Contact.Pull : Prop where
  kernel {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L M : T.Level} (h : L ≤ M) {r} {t : Tape B.P r} {l : t.Label M.K}
    (hl : M.IsTape l) (w : ℝ) (hw : 0 ≤ w) (A : Profile L.K) :
    l.kernel w (A.pull (projOfLE h)) = (l.post (projOfLE h)).kernel w A

variable [Windows] [HaveAtlas] [HaveSC] [Pull]

theorem Tower.Level.Witnessed.map
    {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {L M : T.Level} (h : L ≤ M) (hl : L.Witnessed) (hm : M.Witnessed) (v e) :
    L.contact (L.compactPt v e) =
    mapOffOne (TimeGroup.map (projOfLE h)) (M.contact (M.compactPt v e)) := by
  obtain ⟨a,_,_⟩ := HaveAtlas.valid T
  have hL := a.proj_isTape L
  have hM := a.proj_isTape M
  refine Tape.Label.map_contact ((hl.witness v e).2 hL) ((hm.witness v e).2 hM)
    (hl.witness v e).1 (Windows.packet hL).pos _ (projOfLE_surjective h) ?_
  intro w hw A
  rw [Pull.kernel h hM w hw, a.proj_mono]

theorem Contact.of_witness [HaveStabilizers] [RankQuotients.{0}] [TangentAPI]
    [EvalRank] [ChamberGrade]
    (h : ∀ {B : Base} [B.Valid] {T : Tower B} [T.Valid] (L : T.Level), L.Witnessed) :
    HaveLevelContact where
  ratContact := Windows.ratWindows
  lawsContact L := (h L).laws
  contact_map he := Witnessed.map he (h _) (h _)

end OAI.NumberTheory.Langlands.FundamentalCurve
