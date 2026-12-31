module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactPrimeBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Prime at its own place

Pay for a power of the radical directly via sharpness through the
lower box depth of a narrow slot around the identity. Its expense
against the exact marker tends to zero.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open _root_.Topology _root_.Filter ArithmeticIntersections

private theorem lower_arbitrary {r} (hr : 0 < r) (p : Nat.Primes) {s ε : ℝ}
    (hs : 0 ≤ s) (he : 0 < ε) :
    ∃ C : Box r, |C.lowerDepth p s - s| < ε ∧ 0 ∈ C.band.interior := by
  let f := fun δ => max (s - δ * logPrime p) 0 * Real.exp (-δ)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 s) := by
    have hc : Continuous f := by unfold f; fun_prop
    convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 1
    simp [f, max_eq_left hs]
  obtain ⟨δ,hδ,h₁,h₂⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hr))).and
      (Metric.tendsto_nhds.mp ht ε he))).exists
  change 0 < δ at hδ
  change δ < _ at h₁
  refine ⟨⟨⟨-δ, δ, by linarith, by linarith⟩,δ,hδ⟩, h₂, ?_⟩
  exact ⟨neg_neg_of_pos hδ, hδ⟩

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open _root_.MeasureTheory
open ArithmeticIntersections Arith _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {v : Option Nat.Primes} {d : L.CompactPt → ℝ}

variable [HaveCompactRead] [HaveMixed] [WindowCore] [HaveCanSpec]
    [B.Valid] [T.Valid]


variable {p : Nat.Primes} (hp : p ∈ t.uses) (le : u ≤ w)

private noncomputable def image (p : Nat.Primes) (a : NNReal) (W : NNReal) :
    L.unary.pred (hl.wire W) :=
  L.unary.map (hl.rad p (W-a) W) ⊤

include hp

variable [ChamberGrade]

private theorem low_image (q : Nat.Primes) (a : NNReal) (d) :
    (hl.path q).Low (B.compact (some p)).law (receive L (some p) d)
      (fun _ => a) (hl.image p a) := by
  intro ε he
  obtain ⟨C,close,hC⟩ := lower_arbitrary hl.tape.pos p a.coe_nonneg he
  filter_upwards [eventually_gt_atTop a] with W hW
  have U : {z : L.Z | z.1.toAdd ∈ C.band.interior} ∈ 𝓝 1 := by
    have h : Continuous (fun z : L.Z => z.1.toAdd) := continuous_fst
    exact ((h.tendsto 1) (isOpen_Ioo.mem_nhds hC))
  refine ⟨L.constants.map _ L.constants.top, ?_⟩
  have k := l.source.aims_focusing W 1
  filter_upwards [k.le C.pos, k.support U,
    k.mass_lt tendsto_const_nhds (a.coe_nonneg.trans_lt hW)] with f small sup fit
  have hf : f ≤ C.profile := by
    intro z
    by_cases hz : f z = 0
    · exact hz.trans_le (C.profile.nonneg_apply z)
    · rw [C.profile_apply, ite_eq_left (show _ ∈ C.band.region from Set.Ioo_subset_Ioc_self (sup hz))]
      exact small z
  refine ⟨fun _ => C.lowerDepth p a, integrable_const _, by simpa using close.le,
    Eventually.of_forall fun e => ?_⟩
  unfold image receive
  have t := @evalRead_tangent _ inferInstance _ inferInstance L inferInstance inferInstance (some p) e
  rw [(t.lights _).sp_map _ L.constants.top, (t.good _).sp_top, sup_comm]
  have h := hl.compact_lower hp e (d (L.compactPt _ e)) hf
    (tsub_le_self (a := W) (b := a)) fit.le
  rw [NNReal.coe_sub hW.le, sub_sub_cancel] at h
  exact h

include le

variable {hl} {q : Nat.Primes} (hq : q ∈ t.uses)
    {h : (hl.path q).Lit (L.compactLaw v) (B.compact v).law
      (L.compactPt v) w d (receive L v d)}

include hq

theorem image_realizes (g : h.Complete)
    (hv : some p = v) (hd : d = fun _ => (w : ℝ) - u) (X) :
    g.beam.Realizes (L.unary.map (X ◁ₐ hl.rad p u w) ⊤) d ⊥ := by
  subst v
  have hd' : d = fun _ => ((w-u : NNReal) : ℝ) := by simpa [NNReal.coe_sub le]
  clear hd
  subst d
  let a := w-u
  refine ⟨h.date.self, ?_, ?_⟩
  · intro ε he
    apply Focus.Path.eventually_rolls.mpr
    filter_upwards [eventually_ge_atTop w, h.opened.budget_den (hl.low_image hp q a _) X w ε he]
      with W hW hf
    filter_upwards [hf] with f hf
    have eq (e) := (h.opened.good e).sp_bot (X := X)
    simp only [eq, bot_sup_eq]
    refine ⟨_, ?_, hf⟩
    apply le_trans _ he.le
    rw [gap_nonpos]
    apply L.unary.map_le_iff.mp
    have ha : a ≤ W := tsub_le_self.trans hW
    have uw : u ≤ W - a := (le_tsub_of_add_le_right (by
      simpa [a, add_tsub_cancel_of_le le]))
    have comm : hl.rad p u w ≫ₐ hl.rad q w W =
        hl.rad q u (W-a) ≫ₐ hl.rad p (W-a) W :=
      hl.tape.radT_comm hp hq u.property le uw
        (by rw [NNReal.coe_sub ha, sub_sub_cancel]; exact (NNReal.coe_sub le).symm)
    have inc : L.unary.map (hl.rad q w W) (L.unary.map (hl.rad p u w) ⊤) ≤ hl.image p a W := by
      rw [← L.unary.map_seq, comm, L.unary.map_seq]
      exact L.unary.map_mono _ le_top
    have inc := L.unary.ten.lcyl_mono X inc
    rw [TensorPP.lcyl_map, TensorPP.lcyl_map, TensorPP.lcyl_top] at inc
    exact inc
  · have rkmap : rk (L.unary.map (hl.rad p u w) ⊤) = t.mult * u := by
      obtain ⟨i,hi⟩ := hl.tape.radT_split hp u.property le
      change Mor (hl.wire w) (hl.wire u) at i
      change hl.rad p u w ≫ₐ i = aid _ at hi
      refine Eq.trans ?_ (hl.ledgerOK.mass u)
      refine le_antisymm (L.unary.mono.map_le _ _) ?_
      have h := L.unary.mono.map_le i (L.unary.map (hl.rad p u w) ⊤)
      rw [← L.unary.map_seq, hi, L.unary.map_aid] at h
      exact h
    rw [← L.unary.ten.lcyl_top (X := X), ← TensorPP.lcyl_map, L.unary.rk_lcyl,
      rkmap, L.unary.rk_bot, integral_const, probReal_univ, one_smul, NNReal.coe_sub le,
      sub_sub_cancel, mul_zero, zero_add, mul_comm]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
