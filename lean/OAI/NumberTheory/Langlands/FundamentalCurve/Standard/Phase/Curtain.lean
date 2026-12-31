module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Stair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Coast
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-!
# Uniform bounds for all slice quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower
open scoped Ac

section

variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : Arith}

variable {X : R.Bundle} {a : Slices G X} {c : Frost R}
lemma Slices.Valid.stop_domain (v : a.Valid) {e} (t : Thin e) (h : c.Stops (a.chop e)) :
    c.mem (X.domain X (a.filter e)).quot := by
  let B := (a.Y e).bip (a.Y eᶜ)
  let i : IsoA X.gen B.gen := (v.both t).iso
  have g : X.map B (a.chop e) = i.hom := Bundle.map_lift ..
  have b := g ▸ X.rat_map B (a.chop e)
  let f : Mor X.obj B.obj := a.r e ≫ₐ bip.inl
  have y : a.filter e = X.map B f ≫ₐ i.inv := by
    rw [Slices.filter,Slices.back,dite_eq_left (v.both t)]
    unfold f B
    rw [Bundle.map_seq X (a.Y e),Bundle.map_inl,Mor.seq_assoc]
  let m := f ≫ₐ (a.chop e).range.proj
  have z : X.domain X (a.filter e) = m.ker := by
    rw [y,b.inv.domain_pre,← b.im_eq_domain,← g,Bundle.im_map,Mor.ker_seq,Sb.ker_proj]
  rw [z]
  exact c.mono m.quotKerIsoRange.hom_isIso.monic (c.mono m.range.incl_monic h)

end

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]

abbrev CarrierDrum (s : Stair T) (j : T.high.H.AddMap T.low.H) :=
  Drum T.K (via j s.i.toAddMap)

variable {T} [B.R.TraceKit]

/-- Cokernel cutoff at duration t. -/
def cool (x : T.high.CompactPt) (t : ℝ) : Frost T.high.H :=
  (cold x.eval t).pull (T.high.horiz false).realize.toMap
variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

variable {s : Stair T} {j : T.high.H.AddMap T.low.H}

/-- A criterion for carriers on all inputs.
Verify the cutoff and covariance on wires only. -/
structure Curtain (d : CarrierDrum T s j) : Prop extends Drum.Even d where
  cheap X : (d.roll X).Affordable
  delay (q : LieQuotient T.K) :
    ∃ b : Nat.Primes → ℝ, (∀ p, 0 ≤ b p) ∧ Safe T q b ∧
      ∀ e, Through q e → ∀ (p : Nat.Primes) (x : T.high.CompactPt),
        x.label = p → ∀ X, d.Stops (cool x (b p)) (T.high.wire X) e
  cover : d.Valid → ∀ k e, Thin e → ∀ X,
    Flashed (s.reset k) d e ((· * k⁻¹) ⁻¹' e) (T.high.wire X)
namespace Curtain

variable {d : CarrierDrum T s j} (h : Curtain d) (r : Reach T.high.wire)
include h r

lemma valid : d.Valid := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨x⟩ : Nonempty (B.compact p).Eval := inferInstance
  apply h.toEven.valid
  rintro X e ⟨q,t⟩
  obtain ⟨_,_,_,g⟩ := h.delay q
  exact ⟨_,h.toEven.propagate r t.thin
    (g e t p _ (T.high.label_compactPt p x)) X⟩

def negative [T.high.WindowDepth] (X) : Negative s (j.bundle X) where
  toReel := (d.roll X).reel (h.valid r X) (h.cheap X)
  cover {e} t k :=
    flash_all _ h.toEven (h.valid r) r t (t.slide _) (h.cover (h.valid r) k e t) X
  depth q := by
    obtain ⟨b,k,y,g⟩ := h.delay q
    refine ⟨fun p => -b p, fun S c p hp => by simp only [y c p hp,neg_zero], ?_⟩
    intro e t p x l
    rw [EReal.coe_neg]
    apply (x.pole ((h.valid r X).rat t.thin) (k p)).mpr
    exact (h.valid r X).stop_domain t.thin
      (h.toEven.propagate r t.thin (g e t p x l) X)

end Curtain
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
