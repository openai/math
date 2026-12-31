module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Scaling

/-!
# Clean approximation transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


theorem guardDepth_mem {K : Set L.CompactPt} {x : L.CompactPt}
    (hx : x ∈ K) (h δ) : L.guardDepth K h δ x = h x + δ := ite_eq_left hx

theorem guardDepth_off {K : Set L.CompactPt} {x : L.CompactPt}
    (hx : x ∉ K) (h δ) : L.guardDepth K h δ x = 0 := ite_eq_right hx

theorem guardDepth_mono (K h) {δ ε} (he : δ ≤ ε) :
    L.guardDepth K h δ ≤ L.guardDepth K h ε := by
  intro x
  by_cases hx : x ∈ K <;> simp [guardDepth, hx, he]

theorem guardDepth_nonneg {K : Set L.CompactPt} {h : L.CompactPt → ℝ} {δ}
    (hn : ∀ x ∈ K, 0 ≤ h x) (hd : 0 ≤ δ) : 0 ≤ L.guardDepth K h δ := by
  intro x
  by_cases hx : x ∈ K
  · rw [L.guardDepth_mem hx]
    exact add_nonneg (hn x hx) hd
  · rw [L.guardDepth_off hx]
    exact le_rfl

variable {L} [Spot B.R]

namespace Around

variable {u : L.H.Isogeny} {K : Set L.CompactPt} {h : L.CompactPt → ℝ} {δ ε : ℝ}

theorem mono (hu : L.Around u K h δ) (he : δ ≤ ε) : L.Around u K h ε :=
  Envelope.mono hu (L.guardDepth_mono _ _ (neg_le_neg he)) (L.guardDepth_mono _ _ he)


theorem withRight [TraceKit B.R] [TraceReading B.R]
    (hu : L.Around u K h δ) (hn : ∀ x ∈ K, 0 ≤ h x) (hd : 0 ≤ δ)
    (A : L.H.Bundle) : L.Around (u.withRight A) K h δ :=
  Envelope.withRight hu (L.guardDepth_nonneg hn hd) A

theorem compare [HaveCompact] [B.Valid] [T.Valid] [TotalOnKit B.R] [SlopeKit B.R]
    {v} {k} (hu : L.Around u K h δ) (hv : L.Around v K k ε)
    (hle : ∀ x ∈ K, h x + δ ≤ k x - ε) :
    u.Compare v := by
  apply Envelope.compare hu hv
  intro x
  by_cases hx : x ∈ K
  · rw [L.guardDepth_mem hx, L.guardDepth_mem hx]
    exact hle x hx
  · rw [L.guardDepth_off hx, L.guardDepth_off hx]

end Around

namespace Bench

variable [HaveCompact] [B.Valid] [T.Valid] [TotalOnKit B.R] [SlopeKit B.R] [TraceReading B.R]
variable {D : Set L.Sweep}

theorem guards (hb : L.Bench D) : L.Guards D := by
  rintro K hk inv h hc hn ε he
  obtain ⟨U,hU,δ,hd,t⟩ := hb.displaces.uniform hk inv hc hn 1 he
  refine ⟨U,hU,δ,hd,?_⟩
  rintro s hs ht u ⟨pu,lo,hi⟩
  refine ⟨(hb.scales _ hs).pure pu, ?_, ?_⟩

  · intro x
    by_cases hx : x ∈ K
    · rw [L.guardDepth_mem hx]
      simpa [sub_eq_add_neg] using (t _ hs ht x hx u).1
        (fun g _ => by simpa [L.guardDepth_mem (inv g hx), sub_eq_add_neg] using lo (g • x))
    · rw [L.guardDepth_off hx]
      exact x.test_basic.lower_zero _
  · intro x
    by_cases hx : x ∈ K
    · rw [L.guardDepth_mem hx]
      simpa using (t _ hs ht x hx u).2
        (fun g _ => by simpa [L.guardDepth_mem (inv g hx)] using hi (g • x))
    · rw [L.guardDepth_off hx, ← DepthTest.pull_upper, DepthTest.Upper, neg_zero]
      apply (hb.sound _ hs).jet_test x u.inv_rat
      intro g _
      have hout : g • x ∉ K := fun hg => hx (by simpa using inv g⁻¹ hg)
      simpa [L.guardDepth_off hout, DepthTest.Upper] using hi (g • x)

theorem displacement (hb : L.Bench D) : L.Displacement D :=
  ⟨hb.displaces, hb.scales, hb.guards⟩

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
