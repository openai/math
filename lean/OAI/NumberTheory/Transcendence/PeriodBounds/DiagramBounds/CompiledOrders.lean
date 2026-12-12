module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.StaticCompilation
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.RecoveryOrigins

/- torch provenance full-trace only. -/

/-! Invoices from the static compiler. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open Seating SeedCompilation OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {B : Type} [Fintype B] {I : B → Type} [∀ b, Finite (I b)] {N : ℕ}

def Secured (v : Invoice I N) (S : Stage) (r : SeedCompilation.Room) : Prop :=
  ∀ {k : ℝ} {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y] [Alphabet Y]
    {m : SampleProduct I R Y} {p : Plan R N}, Ready k m p →
      Ordered S r k m p (v.order k m p)

lemma invoice {S : Stage} {r : SeedCompilation.Room} (h : CanOrder I N S r) :
    ∃ v : Invoice I N, v.Signed ∧ Secured v S r := by
  have ord (k : ℝ) {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y] [Alphabet Y]
      (m : SampleProduct I R Y) (p : Plan R N) :
      ∃ d, Ready k m p → Ordered S r k m p d := by
    by_cases w : Ready k m p
    · obtain ⟨d, hd⟩ := h k w.one m w.fits p w.plan w.reset
      exact ⟨_, fun _ => hd⟩
    · exact ⟨⟨Unit, .tile _ 0, .one, .known _ (.tile _ 0)⟩, fun hw => (w hw).elim⟩
  choose d hd using ord
  refine ⟨⟨r.recipe, r.budget, d⟩, ?_, fun w => hd _ _ _ w⟩
  intro k R Y _ _ m p w
  exact ⟨(hd k m p w).recipe, (hd k m p w).width⟩

structure Issued (v : Invoice I N) (T J A ε : ℝ) (s : Stage) (r : SeedCompilation.Room) : Prop where
  sign : v.Signed
  secure : Secured v s r
  hT : s.T = T
  hJ : s.J = J
  prec : s.ε = ε/16
  t_pos : 0 < (r.t : ℝ)
  t_le : (r.t : ℝ) ≤ 1/2
  covers : s.factor * (Fintype.card (B × Fin N) * (r.t * A)) ≤ ε/16

lemma Issued.torches {v : Invoice I N} {T J A ε s r}
    (h : Issued v T J A ε s r) : v.Taste J T := by
  exact ⟨s, r.t, r.base, h.hJ, h.hT, ⟨h.t_pos,h.t_le⟩, fun ready => (h.secure ready).traced⟩

open ResidueTerms Filter

variable (I N)

omit [Digit] [OperatorBounds] [Stabilize] in
private lemma small (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) ≤ 1/2 ∧ D * (t : ℝ) ≤ ε := by
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min (by positivity : (0:ℝ) < 1/2)
    (div_pos he (by positivity : 0 < |D| + 1)))
  have le := (lt_min_iff.mp hx').1.le
  refine ⟨⟨x,hx.le,le.trans (by norm_num)⟩, hx, le, ?_⟩
  calc D * x ≤ (|D| + 1) * x :=
         mul_le_mul_of_nonneg_right ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)) hx.le
       _ ≤ ε := (lt_div_iff₀' (by positivity)).mp (lt_min_iff.mp hx').2 |>.le

theorem issue [Arena.Facts] [Claims] {T ε : ℝ} (hT : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ J in atTop, ∀ A, ∃ (v : Invoice I N), ∃ s r, Issued v T J A ε s r := by
  have he' : 0 < ε/16 := by positivity
  obtain ⟨a, w⟩ := open_day I N hT he'
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with J hj hp
  intro A
  obtain ⟨s, ws, wj, wt, w⟩ := w J hj hp
  obtain ⟨t, ht, ht', hc⟩ := small (s.factor * (Fintype.card (B × Fin N) * A)) he'
  obtain ⟨r, wr, ord⟩ := w t
  obtain ⟨v, sign, sec⟩ := invoice ord
  refine ⟨v, s, r, sign, sec, wt, wj, ws, wr.symm ▸ ht, wr.symm ▸ ht', ?_⟩
  rwa [wr, mul_comm (t : ℝ), ← mul_assoc _ A, ← mul_assoc]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
