module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile

/-!
# Unramified masks via the wider neutral pin
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

class HaveMask : Prop extends HaveCompactRead where
  pre_kernel {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}
    (hl : L.IsTape l) {q} (hq : q ∈ t.uses)
    {v} (hne : some q ≠ v) (e : (B.compact v).Eval) (d : ℝ)
    {w u : NNReal} (h : w ≤ u) {f : Profile L.K} (hf : f.mass ≤ w) :
    (L.evalRead v e d).pre (hl.rad q w u)
        ((L.evalRead v e d).sp (hl.kernel u f)) =
      (L.evalRead v e d).sp (hl.kernel w f)
  mask {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}
    (hl : L.IsTape l)
    (p : Nat.Primes) (e : (B.compact (some p)).Eval)
    {s} (hs : MeasurableSet s)
    (hi : ∀ z : L.Z, z • L.compactPt (some p) e = L.compactPt (some p) e →
      z.1 = 1 → ∀ k, k ∈ s ↔ k * z.2 ∈ s)
    (A C : Box r) (hb : A.band = C.band) (ha : A.age ≤ C.age)
    {d : ℝ} (hd : 0 ≤ d)
    (hv : d ≤ (C.age - A.age) * logPrime p * A.band.lower)
    {w : NNReal} (hw : C.mass ≤ w) :
    (L.evalRead (some p) e d).sp (hl.kernel w (A.bar hs)) =
      (L.evalRead (some p) e d).sp (hl.kernel w A.profile) ⊔
      (L.evalRead (some p) e d).sp
        ((L.compactPt (some p) e).residue (hl.kernel w (C.bar hs)))

namespace Tower.Level.IsTape
export HaveMask (pre_kernel mask)
end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
