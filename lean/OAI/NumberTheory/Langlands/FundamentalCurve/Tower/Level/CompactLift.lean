module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryConst
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FiberBand

/-!
# Compact window lift along a tower

Records exact compatibility across levels on their common tape.
Compare the two point spaces using a basepoint over the same
evaluation, and orbit projection there.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith _root_.MeasureTheory TimeGroup

variable [HaveCompactArc] [JetLevelAPI] [LevelSourceAPI]
  {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]
  {L M : T.Level}
  {v : Option Nat.Primes} (e : (B.compact v).Eval)
  {X : B.R.N}

omit [JetLevelAPI] in
private theorem common
    (hsub : ∀ {X} (b : L.unary.pred X), M.D.sub.mem (L.D.sub.incl b))
    (a : L.unary.pred X) (b : M.unary.pred X)
    (he : M.D.sub.incl b = L.D.sub.incl a) :
    M.D.sub.incl ((M.compactPt v e).residue b) =
    L.D.sub.incl ((L.compactPt v e).residue a) := by
  obtain rfl : b = ⟨L.D.sub.incl a, hsub a⟩ := M.D.sub.incl.injective he
  let r := (L.compactPt v e).residue a
  change _ = M.D.sub.incl ⟨L.D.sub.incl r, hsub r⟩
  congr 1
  apply (evalRead_tangent (L := M) v e).unique
  · exact (evalRead_tangent (L := L) v e).matches' a
  · erw [M.const_iff]
    exact (L.const_iff _).mp ((evalRead_tangent (L := L) v e).mem a)

variable {r : ℝ} {t : Tape B.P r} {w : NNReal} {d : L.CompactPt → ℝ}

omit [JetLevelAPI] [LevelSourceAPI] in
private theorem band {l : t.Label L.K} (hl : L.IsTape l)
    (hd : Arc.EndDate (L.compactLaw v) w d)
    (c : ℝ) (hc : c = span (stab L.K (L.compactPt v e)))
    (f : Profile L.K)
    (hf : ∀ z : L.Z, f z = (Set.Ico 0 (0+c)).indicator (fun _ =>
        d (z • L.compactPt v e) / c) z.1.toAdd) :
    f.mass ≤ w ∧
    (L.compactPt v e).residue (hl.kernel w f) = (hl.arc v).kernel w d ∧
    ∀ {X} (a : L.unary.pred X),
    (L.compactPt v e).residue (hl.jet w f a) = (hl.arc v).wCut w d a := by
  let x := L.compactPt v e
  have hx : x.label = v := label_compactPt ..
  have hd' : Arc.EndDate (L.compactLaw x.label) w d := hx ▸ hd
  have he : f.fiber x =ᵐ[L.compactLaw x.label] d := by
    rw [Profile.fiber_onBand x.hasPeriod_stab 0 (l := c) ⟨1, by simpa using hc⟩
      (fun y => d y / c) hf]
    filter_upwards [x.ae_compactLaw_orbit] with y hy
    rw [Set.indicator_of_mem hy]
    exact mul_div_cancel₀ _ (by rw [hc]; exact (span_pos _).ne')
  have fm : f.mass ≤ w := by
    rw [← x.integral_fiber, integral_congr_ae he]
    exact hd'.fits
  have da := x.endDate fm
  rw [hx] at da he
  have lws := hl.arcLaws v
  have D := (lws.shows hd).toReady
  have A := (lws.shows da).toReady
  exact ⟨fm, (lws.kernel fm hx).trans (A.kernel_congr_ae D he),
    fun a => (lws.jet fm hx a).trans (A.wCut_congr_ae D he a)⟩

public theorem IsTape.arc_lift (h : L ≤ M) {l : t.Label M.K} (hm : M.IsTape l)
    (hl : L.IsTape (l.post (projOfLE h)))
    {s : M.CompactPt → ℝ}
    (hd : Arc.EndDate (L.compactLaw v) w d)
    (hs : Arc.EndDate (M.compactLaw v) w s)
    {C : ℝ} (hb : ∀ y, d y ≤ C)
    (hds : ∀ z : M.Z, s (z • M.compactPt v e) =
        d (TimeGroup.map (projOfLE h) z • L.compactPt v e)) :
    M.D.sub.incl ((hm.arc v).kernel w s) =
      L.D.sub.incl ((hl.arc v).kernel w d) ∧
    ∀ {X} (a : L.unary.pred X) (b : M.unary.pred X),
    M.D.sub.incl b = L.D.sub.incl a →
      M.D.sub.incl ((hm.arc v).wCut w s b) =
        L.D.sub.incl ((hl.arc v).wCut w d a) := by
  let c := span (stab L.K (L.compactPt v e))
  have c0 : 0 < c := span_pos _
  have hc : c = span (stab M.K (M.compactPt v e)) := by
    have al := (L.compactPt v e).hasPeriod_stab
    have am := (M.compactPt v e).hasPeriod_stab
    rw [label_compactPt] at al am
    rcases lt_or_eq_of_le al.nonneg with h' | h'
    · exact (al.span_pos h').trans (am.span_pos h').symm
    rw [← h'] at al am
    exact al.span_zero.trans am.span_zero.symm
  obtain ⟨f, hf⟩ := Profile.exists_onBand (G := L.K) (L.compactPt v e) 0 c
    (hd.measurable.div_const c) (fun y => div_nonneg (hd.nonneg y) c0.le)
    (fun y => div_le_div_of_nonneg_right (hb y) c0.le)
  obtain ⟨fl, kl, jl⟩ := band e hl hd c rfl f hf
  obtain ⟨fm, km, jm⟩ := band e hm hs c hc (f.pull (projOfLE h)) (fun z => by
    simp only [hds]
    exact hf (TimeGroup.map (projOfLE h) z))
  have j := hm.jetMap h hl
  have core {X} (a : L.unary.pred X) :=
    (L.mem_iff_core _).mp (L.D.sub.incl_mem a)
  have sub {X} (a : L.unary.pred X) :=
    (M.mem_iff_core _).mpr (j.core (core a))
  constructor
  · rw [← km, ← kl]
    apply common e sub
    rw [hm.onWires.incl_kernel, hl.onWires.incl_kernel, j.kernel]
  · intro X a b hab
    rw [← jm, ← jl]
    apply common e sub
    rw [hm.onWires.incl_jet fm, hl.onWires.incl_jet fl, hab]
    exact j.jet_eq fl (core a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
