module

public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Dialect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic

/-!
# Tone-level saturation and relettering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Var Arith
open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

variable [U.CI] {N : Ac.{0}} [Tensor N]
variable [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver
variable (t : Transceiver D π H) {X Y : Clear U R}

theorem segment {a : Port D X} {d : Port D Y} {q : Sq X Y}
    (ha : a.Valid) (hd : d.Valid) (h : a.c = d.c) (s : a.Sat d q) :
    (t.form a).Segment (t.form d) ((amber_exact U R).sq q) := by
  obtain ⟨l,r,n⟩ := s
  constructor
  all_goals
    erw [← t.plus a d ha hd h, t.degree _ (t.law.plus ha hd h),
      AF.Exact.sq_rel, amber_bip]
    simp only [IsoA.refl_hom, Mor.aid_push]
  · exact n
  · erw [AF.Exact.sq_hi, t.degree a ha, l]
  · erw [AF.Exact.sq_lo, t.degree a ha, t.degree d hd, r]

theorem form_eq {a d : Port D X} (ha : a.Valid) (hd : d.Valid) (h : a.c = d.c)
    (s : a.Alike d) : t.form a = t.form d := by
  have k := t.segment ha hd h s
  erw [AF.Exact.sq_refl] at k
  exact (Form.segment_refl _).unique k

/-- Form of idle. -/
abbrev hush (X : Clear U R) := t.form (.idle D X)

theorem hush_bip (X Y : Clear U R) : t.hush (bip X Y) = (t.hush X).bip (t.hush Y) := by
  unfold hush
  rw [← t.plus _ _ (t.law.idle X) (t.law.idle Y) rfl]
  exact (t.form_eq (t.law.plus (t.law.idle X) (t.law.idle Y) rfl) (t.law.idle _)
    rfl (t.idle.idle_plus X Y)).symm

theorem hush_tensor (X Y : Clear U R) :
    t.hush (X ⊗ₒ Y) = (t.hush X).tensor (t.hush Y) := by
  unfold hush
  rw [← t.tensor _ _ (t.law.idle _) (t.law.idle _)]
  exact (t.form_eq (t.law.tensor (t.law.idle X) (t.law.idle Y)) (t.law.idle _)
    (funext fun _ => add_zero 0) (t.idle.idle_tensor X Y)).symm

theorem hush_d (K : Sb X) : (t.hush X).d ((amber U R).sub K) = 0 :=
  (t.degree _ (t.law.idle X) _).trans (t.idle.idle_zero _ _ ⟨_,rfl⟩)

theorem hush_top (X : Clear U R) : (t.hush X).d ⊤ = 0 := by
  simpa using (t.hush_d (⊤ : Sb X))

theorem hush_segment (q : Sq X Y) :
    (t.hush X).Segment (t.hush Y) ((amber_exact U R).sq q) := by
  constructor <;>
    erw [← t.hush_bip X Y, AF.Exact.sq_rel, amber_bip, IsoA.refl_hom, Mor.aid_push, t.hush_d]
  · simp
  · erw [AF.Exact.sq_hi, t.hush_d]
  · erw [AF.Exact.sq_lo, t.hush_d, t.hush_top, add_zero]

theorem hush_reframe (e : IsoA X Y) :
    (t.hush X).reframe ((amber U R).iso e) = t.hush Y := by
  have k := t.hush_segment (.epi _ e.hom_epic)
  rw [AF.Exact.sq_epi] at k
  exact (Form.segment_iso _).mp k

theorem moving_tensor {a : Port D X} {d : Port D Y} {z r'}
    (ha : a.Valid) (hd : d.Valid) (p : Pace U z r') :
    t.form ((a.tensor d).move z) =
      (t.form (a.move z)).tensor (t.form (d.move z)) := by
  rw [← t.tensor _ _ (t.law.move ha p) (t.law.move hd p)]
  exact t.form_eq (t.law.move (t.law.tensor ha hd) p)
    (t.law.tensor (t.law.move ha p) (t.law.move hd p)) (funext fun _ => mul_add ..)
    (t.law.move_tensor ha hd p)

theorem moving_plus {a : Port D X} {d : Port D Y} {z r'}
    (ha : a.Valid) (hd : d.Valid) (e : a.c = d.c) (p : Pace U z r') :
    t.form ((a.plus d).move z) =
      (t.form (a.move z)).bip (t.form (d.move z)) := by
  have e' : (a.move z).c = (d.move z).c := by simp [Port.move,e]
  rw [← t.plus _ _ (t.law.move ha p) (t.law.move hd p) e']
  exact t.form_eq (t.law.move (t.law.plus ha hd e) p)
    (t.law.plus (t.law.move ha p) (t.law.move hd p) e') rfl (t.law.move_plus ha hd e p)

theorem moving_idle (X : Clear U R) {z r'} (p : Pace U z r') :
    t.form ((Port.idle D X).move z) = t.hush X :=
  t.form_eq (t.law.move (t.law.idle X) p) (t.law.idle X)
    (funext fun _ => mul_zero _) (t.law.move_idle X p)

theorem moving_price {a : Port D X} {z r'} (ha : a.Valid) (p : Pace U z r') (K : Sb X) :
    (t.form (a.move z)).d ((amber U R).sub K) = ↑r' * a.d ((amber U R).sub K) := by
  rw [t.degree _ (t.law.move ha p)]
  exact t.law.move_d ha p _ _ (t.law.fixed _ ⟨_,rfl⟩)

theorem moving_segment {a : Port D X} {d : Port D Y} {q : Sq X Y}
    (ha : a.Valid) (hd : d.Valid) (h : a.c = d.c) (s : a.Sat d q)
    {z r'} (p : Pace U z r') :
    (t.form (a.move z)).Segment (t.form (d.move z)) ((amber_exact U R).sq q) := by
  obtain ⟨l,r,n⟩ := s
  have pos : (0 : EReal) ≤ r' := by exact_mod_cast p.pos.le
  constructor
  all_goals erw [← t.moving_plus ha hd h p, AF.Exact.sq_rel, amber_bip, IsoA.refl_hom,
    Mor.aid_push, t.moving_price (t.law.plus ha hd h) p]
  · exact (EReal.mul_ne_bot ..).mpr ⟨.inl (by simp), .inr n, .inl (by simp), .inl pos⟩
  · erw [AF.Exact.sq_hi, t.moving_price ha p, l]
  · have k := t.moving_price hd p ⊤
    rw [AF.sub_top] at k
    erw [AF.Exact.sq_lo, t.moving_price ha p, k, r,
      EReal.left_distrib_of_nonneg_of_ne_top pos (by simp)]

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
