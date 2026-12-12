module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Budget
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseGauge
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalControl

/-! # Pricing a disk via decoders
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane
open scoped OAI.NumberTheory.Transcendence.Schanuel
open scoped Alphabet
local notation "μ" => circleMeasure

variable {A : Arena} [Fold A] {X S Q : Type} [Alphabet X] [Alphabet Q]
variable {k : ℝ} {m : Meter A} {toll : ℝ → ℝ} (L : m.Laws k toll)

/-- Pointwise decoder with entropy overhead. -/
def Spots (k : ℝ) (j : X → S) (z : X → ℂ) (c : ℝ) : Prop :=
  ∃ y : X → ℂ, (∀ i, dist (z i) (y i) ≤ Real.exp (-k)) ∧ (unif X).CE y j ≤ c

namespace Meter.Laws
include L

variable {d : ℝ} {t : Therm}

lemma spot (hk : 1 ≤ k) (hd : 1 ≤ d) (l : -d ≤ t.l) (u : t.u ≤ d)
    {j : X → S} {z : X → ℂ} {c : ℝ} (s : Spots k j z c)
    {w : Q → ℂ} (sw : EvenList w) (bw : ∀ i, ‖w i‖ ≤ d) :
    m.fee t.u (reread A t.l t.u j) (tone z w) ≤
      toll d + ((2 * (moment z + 1) + d^2) + (t.width^2 + c)) := by
  obtain ⟨y,e,ce⟩ := s
  nth_rw 1 [← sub_add_cancel z y]
  refine (L.toneAdd ..).trans (add_le_add
    (L.tiny hd t.le l u _ sw bw (fun i => by simpa [dist_eq_norm] using e i)) ?_)
  refine (L.bill (t := t) (Lit.of (.refl j)) _ y (.trans .fst
    (fun _ _ h => by ext q; simp [tone,h]))).trans (add_le_add ?_ ?_)
  · apply (gauge_tone ..).trans
    calc
      _ ≤ moment y + moment w := by
        rw [Real.sqrt_le_iff]
        constructor
        · exact add_nonneg (moment_nonneg _) (moment_nonneg _)
        nlinarith [sq_nonneg (moment y), sq_nonneg (moment w)]
      _ ≤ _ := add_le_add (by
        unfold moment
        rw [← Law.avg_const (unif X) (1:ℝ), ← Law.avg_add, ← Law.avg_const_mul]
        apply Law.avg_mono
        intro i _
        have h : ‖y i‖ ≤ ‖z i‖ + 1 := by
          have : Real.exp (-k) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith [le_abs_self (‖y i‖ - ‖z i‖), abs_norm_sub_norm_le (y i) (z i),
            e i, dist_eq_norm (y i) (z i), dist_comm (z i) (y i)]
        nlinarith [norm_nonneg (y i), sq_nonneg (‖z i‖ - 1)]) (moment_le bw)
  · nlinarith [Real.sq_sqrt ((unif X).CE_nonneg y j),
      sq_nonneg (t.width - √((unif X).CE y j))]

lemma tell [ThetaGates.Edge.{1}] [Fintype X] (hk : 1 ≤ k) (hd : 1 ≤ d)
    (l : -d ≤ t.l) (u : t.u ≤ d)
    {j : Circle → X → S} (hs : Simple (fun ζ => reread A t.l t.u (j ζ)))
    {f : ℂ → X → ℂ} {a : Circle → X → ℂ}
    (tr : ThetaGates.Trace f a) (hol : DifferentiableOn ℂ f (Metric.ball 0 1))
    {M C : ℝ} {c : Circle → ℝ} (mc : Budget (fun ζ => moment (a ζ)) M)
    (spots : ∀ ζ, Spots k (j ζ) (a ζ) (c ζ)) (extra : Budget c C)
    {w : Q → ℂ} (sw : EvenList w) (bw : ∀ i, ‖w i‖ ≤ d) :
    m.fee t.u (ThetaGates.center (fun ζ => reread A t.l t.u (j ζ))) (tone (f 0) w) ≤
      toll d + ((2 * (M + 1) + d^2) + (t.width^2 + C)) := by
  obtain ⟨i,g⟩ := ThetaGates.Edge.solvers.gauge hs tr hol
    (fun b z => m.fee t.u b (tone z w)) (fun _ _ => L.nonneg ..)
    (L := 2) (by
      intro x y z
      rw [abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add'.mpr (L.lip _ _ _ _),
        by rw [dist_comm]; exact sub_le_iff_le_add'.mpr (L.lip _ _ _ _)⟩)
    (by rintro _ ⟨ζ,rfl⟩; exact L.cont_reread t.le _ sw)
    (by
      intro v hv p hp
      rw [fill_zero]
      refine L.hol (S := S) t.le _ (fun ζ => ?_) _
        (fun x z hz => (ContinuousLinearMap.proj x).analyticAt _ |>.comp (hp z hz)) sw
      obtain ⟨_,⟨r,rfl⟩,_,⟨s,rfl⟩,w,e⟩ := hv ζ
      exact ⟨_,_,_,e⟩)
  refine g.trans (Budget.le ?_ i)
  exact ((Budget.const _).add ((((mc.add (.const _)).mul
    (by norm_num)).add (.const _)).add ((Budget.const _).add extra))).mono
      (fun ζ => L.spot hk hd l u (spots ζ) sw bw)

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
