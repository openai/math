module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch.WatchArrow
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-! # The reading of the quotient under strict isos -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A B C : R.Bundle} {f : Mor A.gen B.gen}
variable {a : R.C → ℝ}

abbrev fee (A B : R.Bundle) (f : Mor A.gen B.gen) : R.C :=
  (A.im B f).quot

/-- A reading at which all strict maps specialize. -/
structure Valid (a : R.C → ℝ) : Prop where
  strict {A B : R.Bundle} {f} : A.Strict B f → A.StrictAt B a f
  realizable : ∃ w : Watch R, w.read = a
  spectator : Spectator a

theorem valid (p : Point R) : Valid p where
  strict h := h.strictAt p
  realizable := ⟨p.rep.watch,funext p.len_rep⟩
  spectator := p.spectator

namespace Valid

variable (h : Valid a)
include h

omit h in
private theorem iso (w : Watch R) (h : Valid w.read)
    {e} (he : A.StrictIso B e) : (w.sp A B e.hom).IsIso := by
  let d : IsoA _ _ := ⟨w.sp A B e.hom,w.sp B A e.inv,
    by rw [← w.sp_seq (h.strict he.hom) (h.strict he.inv), e.hom_inv,w.sp_aid],
    by rw [← w.sp_seq (h.strict he.inv) (h.strict he.hom), e.inv_hom,w.sp_aid]⟩
  exact d.hom_isIso

omit h in
private theorem cost (w : Watch R) (h : Valid w.read) (hf : A.Strict B f) :
    w.read (fee A B f) = len w.D (w.F B.obj) - (len w.D).rk (w.sp A B f) := by
  rw [w.rank_sp (h.strict hf), Bundle.obsRank]
  exact (sub_sub_cancel _ _).symm

theorem post (hf : A.Strict B f) {e} (he : B.StrictIso C e) :
    a (fee A C (f ≫ₐ e.hom)) = a (fee A B f) := by
  obtain ⟨w,rfl⟩ := h.realizable
  rw [cost _ h (hf.seq he.hom), cost _ h hf, w.sp_seq (h.strict hf) (h.strict he.hom),
      (len _).rk_seq_monic _ (iso w h he).monic, (len _).isIso (iso w h he)]

theorem pre (hf : A.Strict B f) {e} (he : C.StrictIso A e) :
    a (fee C B (e.hom ≫ₐ f)) = a (fee A B f) := by
  obtain ⟨w,rfl⟩ := h.realizable
  rw [cost _ h (he.hom.seq hf), cost _ h hf, w.sp_seq (h.strict he.hom) (h.strict hf),
      (len _).rk_epic_seq (iso w h he).epic]

theorem wr (hf : A.Strict B f) (V : R.Bundle) :
    a (fee (A.tensor V) (B.tensor V) (f ▷ₐ V.gen)) = a (fee A B f) * V.rank := by
  obtain ⟨w,rfl⟩ := h.realizable
  have k := h.spectator.obsRank_wr w.regular.read hf.rat V
  rw [Bundle.obsRank, Bundle.obsRank, sub_mul] at k
  have l : w.read (B.tensor V).obj = w.read B.obj * R.rk V.obj := h.spectator _ _
  rw [l] at k
  rw [V.rank_eq_rk]
  simpa using k

end Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

