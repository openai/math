module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Disp.Refine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
public import Mathlib.MeasureTheory.Measure.Support
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Displacement with essential supports

Also avoids reliance on representatives: even the sweep made using any raw
profiles has the displacement estimates with essential bounds.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections Arith TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} {T : Tower B}

section
variable [B.R.NeutralTensor] (L : T.Level)
variable {r : ℝ} {t : Tape B.P r}

/-- Same sweep as usual but allow any a.e. thickness bound d. -/
@[implicit_reducible] def essSweep
    (l : t.Label L.K) (w : ℝ) (a b : Profile L.K) (d : ℝ) : L.Sweep :=
  { L.slotSweep l w a b with
    foot := ((kappa L.K).restrict {z | 0 < (b-a) z}).support
    thick := fun _ => d }

def essSweeps : Set L.Sweep :=
  { s | ∃ (r : ℝ) (t : Tape B.P r) (l : t.Label L.K) (w : ℝ) (a b : Profile L.K) (d : ℝ),
    L.IsTape l ∧ l.slots.GOK w a b ∧ (∀ᵐ z ∂kappa L.K, (b-a) z ≤ d) ∧ s = L.essSweep l w a b d }


theorem ess_data (l : t.Label L.K) (w : ℝ) (a p : Profile L.K) (d : ℝ) :
    let s := L.essSweep l w a (a+p) d
    s.factor = t.mult * p.moment ∧ s.thick = (fun _ => d) ∧
      s.foot = ((kappa L.K).restrict {z | 0 < p z}).support := by
  simp [essSweep, slotSweep]

variable {L}

theorem IsTape.essSweep_mem {l : t.Label L.K} {w : ℝ} {a p : Profile L.K} {d : ℝ}
    (hl : L.IsTape l) (ok : l.slots.GOK w a (a+p))
    (hd : ∀ᵐ z ∂kappa L.K, p z ≤ d) :
    L.essSweep l w a (a+p) d ∈ L.essSweeps :=
  ⟨_,_,_,_,_,_,_,hl,ok,by rwa [add_tsub_cancel_left],rfl⟩

omit [B.R.NeutralTensor] in
theorem exists_thickness (p : Profile L.K) :
    ∃ d : ℝ, ∀ᵐ z ∂kappa L.K, p z ≤ d := by
  obtain ⟨d,h⟩ := p.bdd
  exact ⟨d,Filter.Eventually.of_forall fun z => by simpa only [Profile.norm_apply] using h z⟩


private theorem displaces_match [B.R.Spot] [TraceKit B.R]
    {D E : Set L.Sweep} (h : L.Displaces D)
    (m : ∀ s ∈ E, ∃ u ∈ D, u.foot ⊆ s.foot ∧ u.thick ≤ s.thick ∧
      Nonempty (∀ X, IsoA (s.jet.c X) (u.jet.c X))) :
    L.Displaces E where
  strict s hs := by
    intro A C f hf x hx
    obtain ⟨u,hu,foot,-,⟨e⟩⟩ := m s hs
    refine ⟨s.jet.rat hf, ?_⟩
    rw [Bundle.obsDefect, x.toPoint.iso (s.jet.lossIso hf), x.toPoint.iso (e _),
      ← x.toPoint.iso (u.jet.lossIso hf)]
    exact (h.strict u hu hf x (fun z p => hx z (foot p))).eq
  uniform {K} hk inv {g} hc hn z {ε} he := by
    obtain ⟨U,hU,d,hd,good⟩ := h.uniform hk inv hc hn z he
    refine ⟨_,hU,_,hd,fun s hs thin x hx v => ?_⟩
    obtain ⟨u,hu,foot,thick,⟨e⟩⟩ := m s hs
    obtain ⟨lo,hi⟩ := good u hu
      ⟨foot.trans thin.1, fun p => (thick p).trans (thin.2 p)⟩ x hx v

    have tr y : x.trace (s.jet.isogeny v).loss y = x.trace (u.jet.isogeny v).loss y := by
      rw [x.trace_iso (v.mapLoss s.jet), x.trace_iso (v.mapLoss u.jet), x.trace_iso (e _)]
    constructor
    · intro a
      rw [x.test_lower, tr]
      exact (x.trace_iso (e v.tgt.obj) _).trans
        ((x.test_lower ..).mp (lo (fun p hp => a p (foot hp))))
    · intro a
      have n := add_nonneg (mul_nonneg z.scale_pos.le (hn _ (inv z hx))) he.le
      simp_rw [x.test_upper _ n, x.done_iff_trace, tr]
      rw [← x.done_iff_trace, ← x.test_upper _ n]
      exact hi (fun p hp => a p (foot hp))


variable {q : LieQuotient T.K} {l : t.Label q.G}

open Filter

omit [B.R.NeutralTensor] in
private theorem trim (p : Profile q.G) {d : ℝ} (h : ∀ᵐ z ∂kappa q.G, p z ≤ d) :
    ∃ p' ≤ p, p'.toFun =ᵐ[kappa q.G] p.toFun ∧
      tsupport p'.toFun ⊆ ((kappa q.G).restrict {z | 0 < p z}).support ∧ ∀ z, p' z ≤ d := by
  let F := ((kappa q.G).restrict {z | 0 < p z}).support
  have c : IsClosed F := Measure.isClosed_support
  have ok : MeasurableSet (F ∩ {z | p z ≤ d}) :=
    c.measurableSet.inter (measurableSet_le p.measurable measurable_const)
  refine ⟨p.restrict ok, ?_, ?_, closure_minimal ?_ c, ?_⟩
  · rw [Profile.le_def, Profile.coe_restrict]
    intro z
    rw [Set.indicator]
    split <;> simp
  · have u : ∀ᵐ z ∂kappa q.G, 0 < p z → z ∈ F :=
      (ae_restrict_iff' (measurableSet_lt measurable_const p.measurable)).mp
        Measure.support_mem_ae
    rw [Profile.coe_restrict]
    filter_upwards [u,h] with z hz b
    rcases (p.nonneg z).eq_or_lt with h|h
    · rw [Set.indicator]; split <;> simp [← h]
    · apply Set.indicator_of_mem; exact ⟨hz h,b⟩
  · rw [Profile.coe_restrict]
    exact Set.support_indicator_subset.trans Set.inter_subset_left
  · obtain ⟨x,hx⟩ := h.exists
    rw [Profile.coe_restrict]
    intro z
    exact Set.indicator_apply_le' (fun hz => hz.2) (fun _ => (p.nonneg x).trans hx)


omit [B.R.NeutralTensor] in
theorem congrRegular {f g : Profile q.G} (e : f.toFun =ᵐ[kappa q.G] g.toFun)
    (h : l.Regular g) : l.Regular f := by
  have eq (p : Profile q.G) : (p-f).mass = (p-g).mass := by
    apply integral_congr_ae
    filter_upwards [e] with z hz
    simp [hz]
  unfold Tape.Label.Regular Tape.Label.slotK Tape.Label.candidate
  simp_rw [eq]
  exact h

end

open Filter
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
variable [Ambient B.R] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [JetLevelAPI] [SlotJetAPI]

private theorem trimIso (hl : (lie q).IsTape l) {w a b c}
    (h : l.slots.GOK w a b) (i : l.slots.GOK w b c) (m : c.mass = b.mass) :
    Nonempty (∀ X, IsoA (((lie q).slotSweep l w a c).jet.c X)
      (((lie q).slotSweep l w a b).jet.c X)) := by
  let u := (lie q).slotSweep l w b c
  have van (X : (lie q).H.C) : IsZeroA (u.jet.c X) := by
    obtain ⟨A,f,j,p⟩ := (lie q).H.cover' X
    let : IsBundle A := ⟨j⟩
    have rk : (u.jet.bundle (Bundle.of A)).rank = 0 := by
      exact (((Disp.exactJet hl).hasJet ((Disp.all hl).gok i)).valid.rank _).trans (by simp [m])
    rw [Bundle.rank_eq_rk, (lie q).H.rk_eq_zero_bundle] at rk
    have van : IsZeroA (u.jet.c A) := rk
    apply (u.jet.exactC.map_epic p).cancel.mp
    rw [van.eq_from (u.jet.c.map f)]; simp
  have k := Disp.split hl h i
  refine ⟨fun X => Classical.choice ?_⟩
  obtain ⟨f,g,ex⟩ := k.short X
  exact ⟨((ex.exact.monic_iff.mpr ((van X).eq_from f)).isIso ex.epic).iso⟩


omit [B.R.Ambient] [SlotJetAPI] in
private theorem trimOK (hl : (lie q).IsTape l) {w b c}
    (hc : l.SlotOK w c) (le : b ≤ c) (e : b.toFun =ᵐ[kappa q.G] c.toFun) :
    l.SlotOK w b where
  toFirm := hl.firm (congrRegular e hc.regular)
  fits := by
    rcases hc.fits with h|⟨x,h⟩
    · exact Or.inl ((Profile.mass_le_mass le).trans_lt h)
    · exact Or.inr ⟨x, le.trans h⟩

theorem ess_displaces [B.R.Spot] [TraceKit B.R] [HaveDisplacement]
    (q : LieQuotient T.K) :
    (lie q).Displaces (lie q).essSweeps := by
  apply displaces_match (T.displacement q).toDisplaces
  rintro _ ⟨r,t,l,w,a,c,d,hl,ok,hd,rfl⟩
  obtain ⟨x,hx,e,foot,thin⟩ := trim _ hd
  let b := a + x
  have eq : a + (c-a) = c := add_tsub_cancel_of_le ok.le
  have be : b.toFun =ᵐ[kappa q.G] c.toFun := by
    rw [← eq]
    filter_upwards [e] with z hz using congrArg (a z + ·) hz
  have le : b ≤ c := (add_le_add le_rfl hx).trans_eq eq
  have k := trimOK hl ok.right le be
  have g : l.slots.GOK w a b := ⟨ok.left,k,le_self_add⟩
  refine ⟨_, hl.slotSweep_mem g, ?_, ?_, trimIso hl g ⟨k,ok.right,le⟩
    (integral_congr_ae be.symm)⟩
  · simp only [slotSweep,b,add_tsub_cancel_left]; exact foot
  · simp only [slotSweep,b,add_tsub_cancel_left]; exact thin

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
