module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Setmenu

/-! Slip ⇒ both pie prices, including accuracy on own plate. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} {s : Study l I}
    {t : Deck s} {R : Record t}

namespace Spread
variable {r : Treaty R} (q : Spread r)

abbrev claimAt (ρ H : ℝ) (z : r.plate) (W : (dyes s).Plates l) (lo hi : ℝ) :=
  q.v.Claim ρ H lo hi (Garland.Read R.chart t.iter R.K q.v (q.checks z).rack ρ W)

lemma Valid.rich {q : Spread r} (v : q.Valid) : 1 ≤ q.v.B := v.cash ▸ v.coins.rich

lemma Valid.stretch {q : Spread r} (v : q.Valid) (d : r.slot) :
    q.b.stretch d ∈ Set.Icc 1 q.v.B := v.cash ▸ v.good.stretch d

open Buffet

variable (z : r.plate) (d : r.slot) (x : R.X.Fingers) (n : R.w.Node) {u : ℝ}

private def tip (u) := (q.checks z).levy (q.b.stretch d) (R.w.F.idx n) * u

private def amt (u) := (q.checks z).offer (q.b.stretch d) u x (R.w.F.idx n)

private lemma amt_eq (hu : 0 < u) :
    u * q.amt z d x n u =
    q.b.dose q.T z.2 * (tariff r.pantry q.c.m x n + q.tip z d n u) := by
  rw [amt, Record.Check.offer, mul_left_comm, mul_add, tip]
  rw [mul_comm _ u]
  congr 2
  rw [Bean.blend, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ =>
    (mul_left_comm ..).trans (congrArg _ (mul_div_cancel₀ _ hu.ne'))

private lemma tip_same (same : R.w.F.idx n = z.2.idx) : q.tip z d n u = 0 := by
  rw [tip, same, show z.2.idx = (q.checks z).i from rfl,
    (q.checks z).levy_same, zero_mul]

variable {q z d x n} (v : q.Valid) (hu : 0 < u) {sh : ℝ}
    (slip : q.b.Slip r.pantry q.T q.c.m z d x n u sh)
include v hu slip

private lemma earn : sh ≤ max 0 (u * q.amt z d x n u) := by
  rw [q.amt_eq z d x n hu]
  have ds := (v.checks z).pos.le
  have reach : 0 ≤ q.b.stretch d := zero_le_one.trans (v.stretch d).1
  refine (slip.earn (q.tip z d n u) (q.tip_same z d n) ?_).trans ?_
  · intro lt
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((v.checks z).levy_bump reach lt) hu.le
  · rw [mul_max_of_nonneg _ _ ds, mul_zero]

private lemma fair (same : d = some z) :
    sh = u * q.amt z d x n u ∧ 0 ≤ sh := by
  obtain ⟨i,e⟩ := slip.fair same
  rw [e, amt_eq _ _ _ _ _ hu, q.tip_same z d n i, add_zero]
  exact ⟨rfl, mul_nonneg (v.checks z).pos.le (Finset.sum_nonneg fun b _ =>
    mul_nonneg (v.fit.1.mix.pos b).le (v.ready.law.values ..))⟩

lemma Valid.bill {W} (h : R.Honors q.v u x W) (H : ℝ) :
    let ρ := t.D.A.depth*u
    let fee := t.D.A.depth*sh
    ∃ hi, q.claimAt ρ H z W (fee - ρ/q.v.B) hi ∧
      (d = some z → max hi 0 ≤ fee + ρ/q.v.B) := by
  intro ρ fee
  have pos := t.D.A.positive
  have err : 0 ≤ ρ / q.v.B :=
    div_nonneg (mul_nonneg pos.le hu.le) (zero_le_one.trans v.rich)
  let m := q.amt z d x n u
  have read (b : Bool) (same : b → d = some z) :
      (q.checks z).read q.v u W b m :=
    (v.checks z).pay v.ready (v.enough z) hu (v.stretch d) h n
      ((mul_assoc ..).le.trans slip.near) slip.small b
      (fun hb => ⟨by rw [same hb]; rfl, (slip.fair (same hb)).1⟩)
  have low : fee - ρ/q.v.B ≤ 0 ∨ ∃ m',
      (q.checks z).read q.v u W false m' ∧ fee - ρ/q.v.B ≤ ρ*m' - ρ/q.v.B := by
    rcases le_max_iff.mp (earn v hu slip) with s|s
    · exact .inl (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos pos.le s).trans err))
    · exact .inr ⟨m, read false (by simp),
        sub_le_sub_right ((mul_le_mul_of_nonneg_left s pos.le).trans (mul_assoc ..).ge) _⟩
  by_cases same : d = some z
  · obtain ⟨fm,nn⟩ := fair v hu slip same
    have e : ρ*m = fee := (mul_assoc ..).trans (congrArg _ fm.symm)
    exact ⟨_, ⟨low, Or.inr ⟨m,read true (fun _ => same),le_rfl⟩⟩, fun _ => by
      rw [e]; exact max_le le_rfl (add_nonneg (mul_nonneg pos.le nn) err)⟩
  · exact ⟨H, ⟨low, Or.inl le_rfl⟩, fun hs => (same hs).elim⟩

end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
