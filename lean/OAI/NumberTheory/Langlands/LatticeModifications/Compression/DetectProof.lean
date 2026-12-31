module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.DetectorAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Detect.Gap
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo

/-!
# Detector theorem

The margin is fixed before choosing a target precision n for reading.
Dealer independent table size may be enormous, but this does not affect
the speed or panel precision. With n fixed we make all errors except
target offset error negligible by sufficiently sharp accuracy.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN
variable [RealAPI] [ReadAPI] [ThermalAPI] [ReadingComparisonResults] [StructuralAPI]

namespace Detect

private lemma detect
    {ι B : Type} [Fintype ι] [AddCommGroup B] [Subsingleton B]
    {M : Lab finiteKit} {D : ALab finiteKit}
    {d : ℕ} {A σ β : ℝ} (dim : Nat.card ι ≤ d)
    {p : PatchKit ι B M} (a : Backdrop p D)
    (ho : p.m.smooth = none) (h : p.Round σ)
    (thin : p.b.L ^ 2 * (2 * p.b.δ) ≤ 1)
    (loss : Price.error p.b ≤ min (β / 2) (margin d A / 16))
    (offset : Offset.error d p.l.val ≤ β / 2) (pos : 0 < β)
    (risk_le : risk p.b ≤ margin d A / 4) :
    Detected A (margin d A / 16) β (1 + d * Real.log p.l.val)
      p.m a.J σ p.R p.b.ε := by
  obtain ⟨t⟩ := (a.dealer h).place
  obtain ⟨loss, loss'⟩ := le_min_iff.mp loss
  refine ⟨_, _, t.scope, ?_, ?_⟩
  · rw [a.top_log]
    have le : (Nat.card ι : ℝ) ≤ d := by exact_mod_cast dim
    have pos : 0 ≤ Real.log p.l.val := Real.log_nonneg (by exact_mod_cast p.l.pos)
    linear_combination Real.log p.l.val * le + thin + (abs_le.mp t.count).2
  intro H w g T
  have hw := g.pos.le
  refine ⟨?_, ?_⟩
  · intro x cap
    have ht := cap.le
    apply le_trans _ (t.stake ho dim g cap)
    gcongr
    linarith
  · intro D' J' patch x cap
    obtain ⟨b, rfl⟩ := p.backdrop J' patch
    obtain ⟨s⟩ := b.arena
    obtain ⟨c⟩ := b.exists_cast (Lab.ofFinite Unit)
    obtain ⟨u⟩ := c.place
    have ht := cap.le
    constructor
    · have mi : s.Challenge u t.scope 0 := by
        intro C n j _
        rw [mul_zero]
        exact FinLaw.mutualInfo_nonneg ..
      refine (s.threat u ho g cap t.scope a.size mi).trans ?_
      gcongr
      linarith
    · intro sep
      refine (s.threat u ho g cap t.scope a.size (challenge t s u dim thin risk_le sep)).trans ?_
      linear_combination T * w * loss'

end Detect

open Detect Budget _root_.Filter

public theorem detectorAPI : DetectorAPI := by
  constructor
  intro d A
  have pos := margin_pos d A
  refine ⟨Detect.margin d A / 16, by positivity, ?_⟩
  intro β bp
  obtain ⟨n, hn⟩ := Offset.choose d (by positivity : 0 < β / 2)
  have riskSmall : Tiny risk :=
    tiny_ε.add ((tiny_δ.const_mul 3).add (tiny_δ.mul_left tame_L))
  obtain ⟨k, _, hk⟩ := exists_order
    (eventually_fits.and ((eventually_k n).and
      ((((tiny_δ.const_mul 2).mul_left (tame_pow 2)).against 1).and
        ((Price.tiny.against (min (β / 2) (Detect.margin d A / 16))).and
          (riskSmall.against (Detect.margin d A / 4)))))) 0
  refine ⟨1 + d * Real.log n.val, k, ?_⟩
  intro ι B _ _ _ M D m J σ R S L ε dim acc le patch ho scale sp width
  obtain ⟨b, ⟨fit, ok, thin, loss, risk_le⟩, rfl, rfl⟩ := hk acc
  let p : PatchKit ι B M := ⟨b, fit, m, R, S, patch.msg, le, n, ok⟩
  obtain ⟨a, e⟩ := p.backdrop J patch.mark
  rw [← e]
  exact detect dim a ho ⟨scale, sp, width⟩ thin loss hn bp risk_le

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
