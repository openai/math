module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Signing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support also for signed tests
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

variable {ι : Type} [Fintype ι] {Ω : ι → Type}
variable {p : FinLaw (∀ i, Ω i)} {δ : ℝ}

variable {S : Static} {W : Screen S} {A B : Alphabet}

variable {t : Meter A W Ω} {Y : (∀ i, Ω i) → W.Flag A}
variable {fee : Fee W} {v : ℝ}

variable {M : ℝ} {obj : ∀ {B}, Port A B → W.Flag B → ℝ}
variable {w : ∀ i, Ω i}

theorem expect_abs {X : Type*} (q : FinLaw X) {f g : X → ℝ}
    (h : ∀ x, |f x| ≤ g x) : |q.expect f| ≤ q.expect g := by
  rw [abs_le, ← q.expect_neg]
  exact ⟨q.expect_mono fun x _ => (abs_le.mp (h x)).1,
    q.expect_mono fun x _ => (abs_le.mp (h x)).2⟩

theorem Signing.scaled_pen (s : Signing) (fee : Fee W) (hv : 0 < v) (hm : 0 < M)
    {N : ℝ} (hn : 0 < N) (Z : W.Flag B) (hz : Z.InRange 0 1) :
    ↑(2*M/v : ℝ) * fee.pay (sign N Z) =
      ↑(4*M*N : ℝ) * pen fee v Z + ↑(4*M*N * (-(fee.total/v)/2) : ℝ) := by
  rw [s.pay fee hn Z hz, EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr (by positivity)) (EReal.coe_ne_top _)]
  unfold pen
  simp only [← mul_assoc, ← EReal.coe_mul]
  ring_nf

namespace Experiment

variable (s : Signing) (e : Experiment p δ t Y fee v)
variable (g : Won p δ t Y fee v w)
include s e g

theorem gap (hm : 0 < M) (hf : Fair p δ M t Y obj)
    (f : Port A B) (Z : W.Flag B) (hz : Z.InRange 0 1)
    {N : ℝ} (hn : 0 < N) :
    |(obj f (sign N Z) - (W.run f (sign M (Y w))).pair (sign N Z)) / (4*M*N)
      - (t.expect p f Z - (W.run f (Y w)).pair Z)| ≤ 20 * δ := by
  have h := (expect_abs p (fun u => s.mean_lip e.rank (Y u) (Y w))).trans g.close
  rw [p.expect_sub, p.expect_const] at h
  have hδ : δ^4 ≤ δ := pow_le_of_le_one e.lot.pos.le e.lot.lt.le (by decide)
  rw [sub_div, s.run f hm, s.pair hm hn, s.mean_run, e.rank]
  rw [abs_le] at h ⊢
  obtain ⟨l,r⟩ := abs_le.mp (hf f Z hz hn)
  constructor <;> linarith

theorem support (hm : 0 < M) (hf : Fair p δ M t Y obj) :
    Surface.Plan.Support δ M (2*M/v) fee obj (sign M (Y w)) := by
  constructor
  · intro B f Z N hn hz'
    obtain ⟨Z,hz,rfl⟩ := (s.range hn Z).mp hz'
    have a := (abs_le.mp (gap s e g hm hf f Z hz hn)).2
    have hv : fee.total/v ≤ δ := ((div_le_iff₀ e.pos).mpr e.total).trans
      (pow_le_of_le_one e.lot.pos.le e.lot.lt.le (by decide))
    have h := (div_le_iff₀ (show 0 < 4*M*N by positivity)).mp
      (show (_ : ℝ) ≤
          t.expect p f Z - (W.run f (Y w)).pair Z - 18 * δ + (-(fee.total/v)/2)
          + 250 * δ from ((sub_le_iff_le_add).mp a).trans (by linarith [e.lot.pos]))
    rw [s.scaled_pen fee e.pos hm hn Z hz]
    refine le_trans ?_ (add_le_add (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (g.test f Z hz) (EReal.coe_nonneg.mpr (by positivity)))
      le_rfl)) le_rfl)
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [h]
  · have a := (abs_le.mp (gap s e g hm hf (.refl A) (Y w) (e.range w) hm)).1
    simp only [Rack.run_refl] at a
    have hv := div_nonneg fee.total_nonneg e.pos.le
    have h := (le_div_iff₀ (show 0 < 4*M*M by positivity)).mp
      (le_trans
        (a := t.expect p (.refl A) (Y w) - (Y w).pair (Y w) + 115 * δ
          + (-(fee.total/v)/2) - 250 * δ)
        (by linarith [e.lot.pos]) (le_sub_iff_add_le.mp a))
    rw [s.scaled_pen fee e.pos hm hm _ (e.range w)]
    refine le_trans (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left g.self (EReal.coe_nonneg.mpr (by positivity))) le_rfl)) ?_
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [h]

omit g in
theorem likely (hm : 0 < M) (hf : Fair p δ M t Y obj) :
    Likely p δ fun w => Surface.Plan.Support δ M (2*M/v) fee obj (sign M (Y w)) :=
  (e.success s.lip).mono fun _ g => support s e g hm hf

end Experiment
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
