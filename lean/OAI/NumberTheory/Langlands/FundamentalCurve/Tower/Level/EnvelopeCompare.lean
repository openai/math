module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactReadings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TransverseBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic

/-!
# Integral comparisons using depths and transverse loss
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


namespace CompactPt

variable {L} (x : L.CompactPt)
variable [SlopeKit B.R] [L.CompactLaws] [Spot B.R]

theorem test_zero {A C : L.H.Bundle} {f} (hf : A.Rat C f) :
    x.test.holds A C f 0 ↔ A.StrictAt C x.point f := by
  let J := (L.horiz false).realize.toAddMap
  change 0 ≤ x.eval.depth (J.bundle A) (J.bundle C) (J.g.map f) ↔ _
  have h : x.eval.loss ((J.bundle A).domain (J.bundle C) (J.g.map f)).quot =
      x.loss (A.domain C f).quot := by
    simp_rw [Place.Eval.loss, x.eval.trace_iso (J.lossIso hf)]
    rfl
  rw [← x.eval.spot.strict_iff]
  exact ⟨fun he => ⟨hf, (x.loss_eq_zero_iff _).mp (h.symm.trans he.loss)⟩,
    fun he => ⟨J.rat hf, h.trans ((x.loss_eq_zero_iff _).mpr he.eq)⟩⟩

end CompactPt

variable {L}
variable {u v : L.H.Isogeny} {a b c d : L.CompactPt → ℝ}

theorem Pure.withRight (hu : L.Pure u) (A : L.H.Bundle) :
    L.Pure (u.withRight A) := by
  have h := L.transverse.isTorsionSize
  unfold Pure at *
  rw [h.iso (u.rightLoss A), h.tensor_right, hu, mul_zero]


theorem Pure.of_compare (hv : L.Pure v) (pos : 0 < v.rank)
    (h : u.Compare v) : L.Pure u := by
  refine le_antisymm ?_ (L.transverse.nonneg u.loss)
  rw [← mul_le_mul_iff_left₀ pos, zero_mul]
  exact (h.le L.transverse.isTorsionSize).trans_eq (by rw [hv, mul_zero])

section

variable [Spot B.R]

theorem Envelope.mono (hu : L.Envelope u a b) (ha : c ≤ a) (hb : b ≤ d) :
    L.Envelope u c d :=
  ⟨hu.pure, fun x => x.test_basic.lower_mono (hu.lower x) (ha x),
    fun x => x.test_basic.upper_mono (hu.upper x) (hb x)⟩

variable [TraceKit B.R] [TraceReading B.R]

theorem Envelope.withRight (hu : L.Envelope u a b) (hb : 0 ≤ b)
    (A : L.H.Bundle) : L.Envelope (u.withRight A) a b :=
  ⟨hu.pure.withRight A, fun x => x.test_spectator.lower (hu.lower x) _,
    fun x => x.test_spectator.upper (hb x) (hu.upper x) _⟩

theorem Envelope.of_compare (hu : L.Envelope u a b) (hv : L.Envelope v c d)
    (hd : 0 ≤ d) (ru : 0 < u.rank) (rv : 0 < v.rank)
    {w} (hw : u.Compare w) (hw' : w.Compare v) : L.Envelope w a d :=
  ⟨hv.pure.of_compare rv hw',
    fun x => x.test_basic.lower_of_compare x.test_spectator ru
      (x.test_basic.compare_of_integral hw) (hu.lower x),
    fun x => x.test_basic.upper_of_compare x.test_spectator rv
      (x.test_basic.compare_of_integral hw') (hd x) (hv.upper x)⟩

end


variable [Spot B.R] [HaveCompact] [B.Valid] [T.Valid] [TotalOnKit B.R] [SlopeKit B.R]

theorem integral_of_test {A C : L.H.Bundle} {f} (hf : A.Rat C f)
    (hx : ∀ x : L.CompactPt, x.test.holds A C f 0)
    (ht : L.transverse (A.domain C f).quot = 0) :
    A.Integral C f := by
  have := hf.domainTorsion
  have hd := (L.transverse_eq_deg_of_point _).mpr
    (fun x => ((x.test_zero hf).mp (hx x)).eq)
  have hz := L.H.deg_eq_zero.mp (hd.symm.trans ht)
  rw [← hf.domain_eq_top, ← (A.domain C f).ker_proj, hz.eq_to (A.domain C f).proj, Mor.ker_zero]

theorem Pure.compare (hu : L.Pure u)
    (h : ∀ x : L.CompactPt, x.test.Compare u v) :
    u.Compare v := by
  rw [u.compare_iff]
  have eq : u.inv ⊗ₐ v.hom =
      (u.withRight v.src).inv ≫ₐ (v.withLeft u.src).hom := by
    rw [u.withRight_inv, v.withLeft_hom, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  rw [eq]
  let p := u.withRight v.src
  let q := v.withLeft u.src
  have hf := p.inv_rat.seq q.rat
  apply integral_of_test hf (fun x => eq ▸ h x)
  have := hf.domainTorsion
  refine le_antisymm ?_ (L.transverse.nonneg _)
  have le := p.inv_rat.domain_post_le q.integral
  rw [p.domain_inv] at le
  exact (L.transverse.isTorsionSize.le_of_epic
    (X := p.loss) (Sb.quotOfLE_epic le)).trans_eq (hu.withRight _)


theorem Envelope.compare (hu : L.Envelope u a b) (hv : L.Envelope v c d)
    (h : b ≤ c) : u.Compare v :=
  hu.pure.compare fun x =>
    x.test_basic.compare_of_bounds x.test_tensor (hu.upper x) (hv.lower x) (h x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
