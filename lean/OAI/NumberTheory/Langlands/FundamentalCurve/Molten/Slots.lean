module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Range
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Prefix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Contact on slots and the tape
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Arith _root_.MeasureTheory Set Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes}
variable (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses) (e : P.Eval p)
variable {j : ℤ} {A B C : Box L} {w d : ℝ} (r : Range p j A B C w d)
variable {f g : Profile G}

theorem contact_gap (l : t.Label G) (e : P.Eval p) (w d) (f g : Profile G) :
    contact l e w d f g =
      e.gap ⊤ (l.spKernel p w (-d) 0 f ⊔ l.spKernel p w (-d) 0 g) := by
  rw [Place.Eval.gap, top_inf_eq,
    ← e.subrank_apply ((P.place p).isLocal_reduce ..) ⊤, e.subrank_top]
  rfl

theorem continuous_contact (l : t.Label G) (p : Nat.Primes) (w d) (f g : Profile G) :
    Continuous (fun e : P.Eval p => contact l e w d f g) :=
  (Place.Eval.continuous_len ..).sub (Place.Eval.continuous_len ..)

theorem contact_comm (l : t.Label G) (e : P.Eval p) (w d) (f g : Profile G) :
    contact l e w d f g = contact l e w d g f :=
  e.overlap_comm ..

theorem contact_nonneg : 0 ≤ contact l e w d f g := by
  rw [contact_gap]
  exact e.gap_nonneg ((P.place p).isLocal_reduce ..) ..

variable {a b : ℝ}

include ht hp in
private theorem placement [TangentAPI] (hab : b-a = d) :
    contact l e w d f g = e.gap ⊤ (l.spKernel p w a b f ⊔ l.spKernel p w a b g) := by
  have := ht.places.spec hp
  have gap (x y) (C : R.Bundle) (X Y : C.Cut) :
      e.gap ⊤ ((P.spec p).sp x y C X ⊔ (P.spec p).sp x y C Y) =
        let m := width x y
        m * e.winGap (P.spec p) C m ⊤ Y - m * e.winGap (P.spec p) C m X Y := by
    have h := (P.place p).isLocal_reduce x y C.obj
    dsimp only
    have top : (P.spec p).sp x y C ⊤ = ⊤ := ht.places.sp_top hp ..
    rw [← e.winGap_duration, ← e.winGap_duration, top,
      e.gap_eq h, e.gap_eq h, e.gap_eq h, top_sup_eq, top_sup_eq, sub_sub_sub_cancel_right]
  rw [contact_gap, gap, gap]
  simp [width, hab]

variable [LengthComplete R.G]

include ht hl hp

theorem contact_zero (hw : 0 ≤ w) (d) (g : Profile G) :
    contact l e w d 0 g = 0 := by
  rw [contact_gap, Tape.Label.spKernel, (hl.kernel_laws ht hw).zero,
    ht.places.sp_top hp, top_sup_eq]
  exact e.gap_of_le le_rfl

private theorem fit (hw : 0 ≤ w) (broad : A.age * logPrime p ≤ w)
    (hf : f ≤ A.profile) :
    l.spKernel p w a b f =
      (t.evR p A w a b).pull (l.spSlotK p A w a b f) := by
  rw [Tape.Label.spKernel, hl.kernel_fit ht hw hf]
  exact ht.places.sp_pull hp _ (ht.evR_epic hp broad _ _) _

include r

variable [TangentAPI]

theorem contact_panel (hf : f ≤ A.profile) (hg : g ≤ B.profile) (hab : b-a = d) :
    contact l e w d f g =
      e.gap ⊤ (l.spSlotK p C w a b f ⊔
        (t.cross p C B w a b).pull (l.spSlotK p B w a b g)) := by
  have shift := (ht.cross_comparison hp (r.cross_of hab)).ev r.width.le
  have ep := ht.evR_epic hp r.broad.le a b
  rw [placement ht hp e hab, fit ht hl hp r.width.le r.broad.le
      (hf.trans (Box.profile_mono r.sub)),
    fit ht hl hp r.width.le r.broadRight.le hg, ← shift, Mor.seq_pull,
    ← ep.pull_sup, ← e.gap_gc ((P.place p).isLocal_reduce ..) ((P.place p).isLocal_reduce ..),
    Mor.push_top, ep.range]

theorem slot_contact (hf : f ≤ A.profile) (hg : g ≤ B.profile) (hab : b-a = d) :
    slotContact l e A B C w a b f g = contact l e w d f g := by
  have eq : l.spSlotK p C w a b f =
      (t.resR p C A w a b).pull (l.spSlotK p A w a b f) := by
    rw [Tape.Label.spSlotK, hl.slot_res_fit ht w r.sub hf]
    exact ht.places.sp_pull hp _ (ht.resR_epic hp r.sub _ _ _) _
  rw [slotContact, contact_panel ht hl hp e r hf hg hab, eq]

theorem contact_pos (hg : g ≤ B.profile) (mass : 0 < g.mass)
    (touch : e.tanGap (P.spec p) (t.T w) (l.kernel w f) (l.kernel w g) = 0) :
    0 < contact l e w d f g := by
  refine lt_of_le_of_ne (contact_nonneg e) fun h => ?_
  rw [contact_gap] at h
  have := ht.places.spec hp
  have ep := ht.evG_epic hp r.broadRight.le
  rw [tangent_gap_of_cover e _ (t.T w) _ _ r.duration h.symm,
    hl.kernel_fit ht r.width.le hg, ← Mor.gap_gc, Mor.push_top, ep.range,
    gap, top_inf_eq, (hl.slot_laws ht B w).rank_fit hg] at touch
  exact (mul_pos ht.mult_pos mass).ne' touch

private theorem contact_wider (hf : f ≤ A.profile) (hg : g ≤ B.profile)
    {v} (hv : w ≤ v) :
    contact l e w d f g = contact l e v d f g := by
  obtain ⟨q,hq,hne⟩ := ht.exists_other p
  have ep D := (ht.radSR_iso hp hq hne D hv (-d) 0).epic
  have move := (ht.cross_comparison hp r.cross).rad hq hv
  have hold (D : Box L) (k : Profile G) :
      l.spSlotK p D w (-d) 0 k =
        (t.radSR p q D w v (-d) 0).pull (l.spSlotK p D v (-d) 0 k) := by
    rw [Tape.Label.spSlotK, ← hl.slot_rad_pull ht hq D hv k]
    exact ht.places.sp_pull hp _ (ep D) _
  have shift : 0 - -d = d := by simp
  rw [contact_panel ht hl hp e r hf hg shift,
    contact_panel ht hl hp e (r.wider hv) hf hg shift,
    hold C f, hold B g, ← Mor.seq_pull, ← move, Mor.seq_pull,
    ← (ep C).pull_sup, ← e.gap_gc ((P.place p).isLocal_reduce ..) ((P.place p).isLocal_reduce ..),
    Mor.push_top, (ep C).range]

theorem contact_stable {μ : Measure (TimeGroup G)}
    (pay : ∀ {C w d}, Range p j A B C w d → Expected l p μ A B w d)
    (hf : f ≤ A.profile) (hg : g ≤ B.profile) {d'} (h : d ≤ d') :
    ∀ᶠ v in atTop, contact l e v d' f g = contact l e w d f g := by
  have := ht.places.spec hp
  filter_upwards [eventually_ge_atTop w, r.longer h] with v hv ⟨D,r'⟩
  have ae : (fun y => contact l y w d f g) =ᵐ[P.law p] (fun y => contact l y v d' f g) := by
    apply (integral_eq_iff_of_ae_le ((pay r).integrable hf hg).1
      ((pay r').integrable hf hg).1 ?_).mp
    · rw [(pay r).mean hf hg, (pay r').mean hf hg]
    · apply Eventually.of_forall
      intro y
      dsimp only
      rw [contact_wider ht hl hp y r hf hg hv, contact_gap, contact_gap]
      exact suffix_shorter _ _ _ _ _ (neg_le_neg h) (neg_nonpos.mpr r.duration.le)
  exact congrFun (Measure.eq_of_ae_eq ae.symm (continuous_contact ..) (continuous_contact ..)) e

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
