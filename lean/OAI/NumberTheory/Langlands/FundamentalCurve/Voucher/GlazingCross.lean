module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.BoothCross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Glazing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized

/-! # Local compatibility on raw boxes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Cert

open CategoryTheory.Langlands

variable {k : Kit l m} {X : m.H.Bundle} (q : Cert k X)
variable {A B : Box L} {u w : ℝ} {f g : Profile G} {p : Nat.Primes}
variable {a b : ℝ} {j : ℤ}
local notation "v" => P.place p
local notation "D" => P.reduce p a b

lemma sp_glaze (hp : p ∈ t.uses) (a b w) (hf : f ≤ A.profile) :
    (P.spec p).sp a b (showpiece l X A w) (q.glaze A w f) =
      ((q.booth A w).win v a b).push
        ((P.spec p).sp a b (q.C.tensor (t.S A w)) (q.screen A w f)) := by
  have := k.tape.places.spec hp
  have e (x) :=
    (k.spec.places (port := .slot A) (w := w) le_rfl (q.core x) (P.spec p)).restrict hf a b
  apply SSQ.sp_push
  · rw [booth_lo, q.restrict _ _ hf]
    exact e _
  · rw [booth_hi, q.restrict _ _ hf]
    exact e _

variable {s : Set G}

lemma screen_bar (A : Box L) (w) (hs : MeasurableSet s) :
    q.screen A w (A.bar hs.compl) = (tLeft q.C.gen).sub (l.cell A w s) := by
  rw [screen,k.label.slot_bar_self k.tape,compl_compl]

lemma sp_bar (hp : p ∈ t.uses) (a b) (A : Box L) (w) (hs : MeasurableSet s) :
    (P.spec p).sp a b (q.C.tensor (t.S A w)) (q.screen A w (A.bar hs.compl)) =
      (v).cuff a b q.C (l.spCell p A w a b s) := by
  have := k.tape.places.spec hp
  rw [screen_bar _ _ _ hs, Place.sp_cuff]

lemma bar_disjoint (hp : p ∈ m.retained) (a b) (A : Box L) (w) (hs : MeasurableSet s) :
    (P.spec p).sp a b (showpiece l X A w) (q.glaze A w (A.bar hs.compl)) ⊓
      (P.spec p).sp a b (showpiece l X A w) (q.glaze A w (A.bar hs.compl.compl)) = ⊥ := by
  have mem := k.subset hp
  have := k.tape.places.spec mem
  have h : l.ValidAt p (m.h p) := ⟨k.tape,k.label,mem,k.localAt hp⟩
  apply SSQ.sp_push_disjoint
  · rw [← glaze_split, q.screen_bar A w hs.compl, q.screen_bar A w hs,
      ← (tLeft_exact _).sub_inf, (k.label.cell_compl _ _ hs).inf_eq_bot, AF.sub_bot,
      bot_sup_eq]
  · rw [q.sp_bar mem _ _ A w hs.compl,q.sp_bar mem _ _ A w hs,← Place.cuff_sup,
      (h.cell_compl _ _ _ _ hs).sup_eq_top, Place.cuff_top]

omit [R.Ambient] in
private lemma gap_sq {d : Place R} (e : d.Eval)
    {X Y : R.C} (r : Sq X Y) (hx : d.IsLocal X) (hy : d.IsLocal Y) (x y) :
    e.gap (r.push x) (r.push y) ≤ e.gap x y := by
  have h := hx.of_monic r.hi.incl_monic
  rw [r.push_eq x,r.push_eq y]
  exact (e.gap_push h hy ..).trans (e.gap_pull h hx ..)

lemma bar_cross (hp : p ∈ m.retained) (h : Cross p j A B a b) (w) (e : P.Eval p)
    (hs : MeasurableSet s) {s'} (hs' : MeasurableSet s')
    (he : s' = (· * (m.h p e) ^ j) ⁻¹' s) :
    e.gap
      ((q.cross p A B w a b).push ((P.spec p).sp a b (showpiece l X A w)
        (q.glaze A w (A.bar hs'.compl))))
      ((P.spec p).sp a b (showpiece l X B w) (q.glaze B w (B.bar hs.compl))) ≤ 0 := by
  subst s'
  have mem := k.subset hp
  rw [q.sp_glaze mem _ _ _ (Box.bar_le_profile _),
    q.sp_glaze mem _ _ _ (Box.bar_le_profile _), q.sp_bar mem _ _ _ _ hs', q.sp_bar mem _ _ _ _ hs]
  refine le_trans (e.gap_mono ((v).isLocal_reduce ..)
    ((q.cross_square mem h w).push_push_le _) le_rfl) ?_
  refine le_trans (gap_sq e _ ((v).isLocal_reduce ..) ((v).isLocal_reduce ..) ..) ?_
  rw [← Place.cuff_push, e.gap_cuff, e.gap_eq ((v).isLocal_reduce ..),
    (k.localAt hp).cross w e h hs, sub_self, mul_zero]

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
