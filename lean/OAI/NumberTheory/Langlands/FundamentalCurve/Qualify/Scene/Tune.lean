module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Grade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sync
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Tick

/-!
# Local grade estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v) (Z : Gate L) {A : R.N}
variable [TangentAPI] [GermAPI]

def stripe (a b : Profile G) (e : Expr D A) :=
  e ⊓ tick D A a ⊔ tick D A b

omit [TangentAPI] in
theorem here_stripe (z) (a b : Profile G) (e : Expr D A) :
    s.here Z z (stripe a b e) =
      grCut (v.γ.mark _ (depth Z z) (delay b z))
        (v.γ.mark _ (depth Z z) (delay a z)) (s.here Z z e) := by
  unfold delay
  rw [← s.tick_here, ← s.tick_here]
  rfl

variable {Z} {a b : Profile G} {Y : NC A}

def soundtrack (v : Sight P D) (Y : NC A) (z : TimeGroup G) (n : ℝ) :=
  turn D A (z * v.θ⁻¹ * tauBack n) Y

theorem grade_volume (h : Member D A Y) (X) (ab : a ≤ b) (fit : b ≤ Z.1.profile)
    {ε : ℝ} (point : ∀ z, let d := delay (b-a) z
      0 < d →
      dist (v.γ.bar _ d (soundtrack v Y z)) (v.γ.bar (R.ofN A) d (fun _ => X)) ≤ d * ε) :
    s.δ Z (stripe a b (.leaf (.jet Y h))) (stripe a b (.leaf (.fixed X))) ≤
      t.mult * (b - a).mass * ε := by
  rw [δ_eq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ s.mult.le
  rw [Profile.mass, ← integral_mul_const]
  apply integral_mono (s.integrable ..) ((b-a).integrable.mul_const _)
  intro z
  have hz := (scale_pos z).le
  have eq : delay b z - delay a z = delay (b-a) z := by
    unfold delay
    rw [Profile.sub_apply, max_eq_left (sub_nonneg.mpr (ab z)), sub_mul]
  have ha : 0 ≤ delay a z := mul_nonneg (a.nonneg z) hz
  have ab' : delay a z ≤ delay b z := mul_le_mul_of_nonneg_right (ab z) hz
  have fit' : delay b z ≤ depth Z z := mul_le_mul_of_nonneg_right (fit z) hz
  simp only [noise, s.here_stripe, div_le_iff₀ (scale_pos z)]
  refine (grade_dist (R.ofN A) v.good (soundtrack v Y z) (fun _ => X)
    ha ab' fit').trans_le ?_
  rw [eq, mul_right_comm _ ε]
  have hn : 0 ≤ delay (b-a) z := mul_nonneg ((b-a).nonneg z) hz
  rcases hn.lt_or_eq with hh|hh
  · exact point z hh
  change _ ≤ delay (b-a) z * ε
  rw [← hh, zero_mul]
  exact dist_le_zero.mpr ((v.γ.subsingleton_cut _ le_rfl).allEq _ _)

theorem tune (sync : Sync D v.γ v.θ) (h : Member D A Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c > 0, ∀ {Z : Gate L} {a b : Profile G}, a ≤ b → b ≤ Z.1.profile →
      (∀ z, ((b - a) : Profile G) z ≤ c) →
      ∀ X, (∀ z, ((b - a) : Profile G) z ≠ 0 → dist (turn D A z Y) X ≤ ε/2) →
        s.δ Z (stripe a b (.leaf (.jet Y h))) (stripe a b (.leaf (.fixed X))) ≤
          t.mult * (b - a).mass * ε := by
  obtain ⟨c,hc,k⟩ := sync.sync _ _ h _ (half_pos he)
  refine ⟨c,hc, ?_⟩
  intro Z a b ab fit size X near
  refine s.grade_volume h X ab fit ?_
  intro z d hd
  rw [← add_halves ε, mul_add]
  apply (dist_triangle _ (v.γ.bar _ d (fun _ => turn D A z Y)) _).trans
  apply add_le_add
  · rw [dist_comm]
    exact k z d hd (mul_le_mul_of_nonneg_right (size z) (scale_pos z).le)
  · apply (v.good.dist_bar_le ..).trans
    rw [ReturnGerm.lim_const, max_eq_left hd.le]
    exact mul_le_mul_of_nonneg_left (near z (left_ne_zero_of_mul hd.ne')) hd.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
