module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Spread.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Freeze

/-! Echoes return to tray at aperture; thereby authorise palette pricing. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} {s : Study l I}
    {t : Deck s} {R : Record t}

namespace Spread
variable {r : Treaty R} (q : Spread r)

open Buffet

structure Tiny (u : ℝ) : Prop where
  pos : 0 < u
  awaits : R.Awaits q.v u
  short : r.tap * (q.b.D * (t.D.A.depth * u)) ≤ 1

lemma tiny : ∀ᶠ u in 𝓝[>] (0:ℝ), q.Tiny u := by
  have small : ∀ᶠ u in 𝓝 (0:ℝ), r.tap * (q.b.D * (t.D.A.depth * u)) ≤ 1 :=
    (((tendsto_id.const_mul _).const_mul _).const_mul _).eventually
      (ge_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, R.awaits q.v, small.filter_mono nhdsWithin_le_nhds]
    with u p a b using ⟨p,a,b⟩

abbrev chant {Y : t.D.Rig} (u) (e : R.X.Arrow Y) :=
  q.b.Chant r.pantry q.T q.c.m (r.labels q.tray) u e

abbrev frozen (ρ) {i} (x : Actor s i) :=
  Drift.Tray.Freeze (q := s.q i) (h := (legal s).neutral false)
    q.tray s.blot.w (q.b.room ρ) x

def Spot (ρ H) (z : r.plate) {i} (x : Actor s i) (lo hi : ℝ) :=
  ∃ w δ, landed s q.tray x w δ ∧ ρ / Rates.cap q.v.s ≤ δ ∧
    q.claimAt ρ H z (Staff.plates s (x.window w)) lo hi


namespace Valid
variable {q} (v : q.Valid)
    {i} {x : Actor s i} {u} (small : q.Tiny u)
    {Y : t.D.Rig} {e : R.X.Arrow Y} {P} (ch : q.chant u e P)
    {y : Y.Fingers} {a} (couple : R.Couplet e x y a)
include v

private lemma freeze {w ρ} (pos : 0 < ρ)
    (land : landed s q.tray x w (r.tap * (q.b.D * ρ))) : q.frozen ρ x := by
  obtain ⟨unit,j,lab,near⟩ := land
  refine ⟨j,w,unit,lab,Tags.String.LinkBox.mono near (fun n => ?_)⟩
  rw [Buffet.room, v.γ, Pi.smul_apply, smul_eq_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (v.treaty.speed _) (mul_nonneg v.good.depth.le pos.le)

variable [HaveLocale]
include small ch couple

private lemma landed_at {d} (hit : P.occurs y d) :
    ∃ w, landed s q.tray x w (r.tap * (q.b.stretch d * (t.D.A.depth*u))) := by
  obtain ⟨h,echo,f⟩ := ch.heard
  obtain ⟨low,high⟩ := v.good.stretch d
  have tap := v.treaty.tap
  have pos := t.D.A.positive
  have deep := mul_pos pos small.pos
  have reach := mul_pos (zero_lt_one.trans_le low) deep
  apply couple.landed v.ready echo (mul_pos tap reach).le
  · apply le_trans _ small.short; gcongr
  · apply lt_of_mul_lt_mul_left _ v.ready.works.boost.le
    calc
      _ = (R.r.boost * (R.r.slope * (R.r.length * r.tap))) *
          (q.b.stretch d * (t.D.A.depth*u)) := by ring
      _ < _ := mul_lt_mul_of_pos_right v.treaty.hears reach
      _ ≤ _ := by
        rw [one_mul, mul_left_comm _ t.D.A.depth, mul_left_comm R.r.boost t.D.A.depth]
        exact mul_le_mul_of_nonneg_left (f y d hit) pos.le

lemma cold (hit : P.occurs y none) : q.frozen (t.D.A.depth*u) x := by
  obtain ⟨w,h⟩ := landed_at v small ch couple hit
  exact freeze v (mul_pos t.D.A.positive small.pos) h

lemma hot {d} (hit : P.occurs y d) (H) (z : r.plate) :
    let ρ := t.D.A.depth*u
    let fee := t.D.A.depth * P.share y (some z)
    ∃ hi, q.Spot ρ H z x (fee - ρ/q.v.B) hi ∧
      (d = some z → max hi 0 ≤ fee + ρ/q.v.B) := by
  intro ρ fee
  have pos := mul_pos t.D.A.positive small.pos
  obtain ⟨w,land⟩ := landed_at v small ch couple hit
  obtain ⟨n,slip⟩ := ch.reads hit z
  obtain ⟨hi,bill,fair⟩ := v.bill small.pos slip (couple.honors small.awaits w) H
  exact ⟨hi,⟨w,_,land,by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul v.coins.aperture (le_mul_of_one_le_left pos.le (v.stretch d).1)
      pos.le v.treaty.tap.le,bill⟩,fair⟩

end Valid
end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
