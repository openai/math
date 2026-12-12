module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Metric Filter CongruenceSubgroup Function.Periodic Topology
open scoped UpperHalfPlane MatrixGroups

structure CuspRadiusFacts : Prop where
  pos (w : ℕ) (H : ℝ) : 0 < cuspRadius w H
  dec : ∀ {w : ℕ}, 0 < w → StrictAnti (cuspRadius w)
  high {w : ℕ} (hw : 0 < w) (τ : ℍ) (H : ℝ) :
    qParam w τ ∈ ball 0 (cuspRadius w H) ↔ H < τ.im
  atLeast {w : ℕ} (hw : 0 < w) (τ : ℍ) (H : ℝ) :
    qParam w τ ∈ closedBall 0 (cuspRadius w H) ↔ H ≤ τ.im
  image {w : ℕ} (hw : 0 < w) {H : ℝ} (h : 0 ≤ H) :
    (fun τ : ℍ => qParam w τ) '' {τ | H < τ.im} = ball 0 (cuspRadius w H) \ {0}
  imageClosed {w : ℕ} (hw : 0 < w) {H : ℝ} (h : 0 < H) :
    (fun τ : ℍ => qParam w τ) '' {τ | H ≤ τ.im} = closedBall 0 (cuspRadius w H) \ {0}

variable {R : LevelThreeModel} {r : Roof R.p}

/-- `γ` represents the cusp `x`. -/
def Heads (r : Roof R.p) (γ : SL(2, ℤ)) (x : r.cap.X) : Prop :=
  Tendsto (fun τ : ℍ => r.cap.ι (r.q (γ • τ))) (comap UpperHalfPlane.im atTop) (𝓝 x)

def LevelThreeCuspData.tip (s : LevelThreeCuspData R r) (i : s.I) := s.c i 0

def LevelThreeCuspData.tail (s : LevelThreeCuspData R r) (i : s.I) (H : ℝ) : Set r.T :=
  (fun τ : ℍ => r.q (s.β i • τ)) '' {τ | H < τ.im}

/-- For identity Roof on base curve. -/
structure Ground (R : LevelThreeModel) : Prop where
  upstairs : Reg R.p
  below : Reg (id : R.Y → _)
  finite : Finite (deck (id : R.Y → _))
  surj : Function.Surjective (1 : deck R.p →* deck (id : R.Y → _))

def Ground.roof (g : Ground R) (c : Cap R.Y) : Roof R.p where
  T := R.Y
  q := R.p
  b := id
  q_hol := R.fleet.hol
  q_reg := g.upstairs
  b_hol := contMDiff_id
  b_reg := g.below
  b_finite x := finite_singleton x
  comm _ := rfl
  cap := c
  ψ := 1
  q_equiv γ x := deck_act γ x
  ψ_surj := g.surj
  deck_finite := g.finite

structure CuspCoverage (s : LevelThreeCuspData R r) : Prop where
  tips : BijOn s.tip univ (range r.cap.ι)ᶜ
  heads (i : s.I) : Heads r (s.β i) (s.tip i)
  hits (γ : SL(2, ℤ)) : ∃! i : s.I, Heads r γ (s.tip i)
  shift (i : s.I) (γ : SL(2, ℤ)) : Heads r γ (s.tip i) →
    ∃ n : ℤ, (∀ τ : ℍ, r.q (γ • τ) = r.q (s.β i • ((ModularGroup.T ^ n) • τ))) ∧
      (∀ H, (fun τ : ℍ => r.q (γ • τ)) '' {τ | H < τ.im} = s.tail i H)
  choose (β : s.I → SL(2, ℤ)) (h : ∀ i, Heads r (β i) (s.tip i)) :
    ∃ (t : LevelThreeCuspData R r) (j : s.I ≃ t.I),
      ∀ i, t.β (j i) = β i ∧ t.tip (j i) = s.tip i ∧ t.w (j i) = s.w i
  disjoint (H : ℝ) : Pairwise (fun i j => Disjoint (s.tail i H) (s.tail j H)) ↔ 1 ≤ H
  period (i : s.I) (τ υ : ℍ) (h : 1 < τ.im) (h' : 1 < υ.im) :
    r.q (s.β i • τ) = r.q (s.β i • υ) ↔
      ∃ k : ℤ, (τ : ℂ) = (υ : ℂ) + (k : ℂ) * (s.w i : ℂ)
  normalized :
    (∑ i, (s.w i : ℝ)) / Nat.card (deck r.b) = ((Gamma 3).index : ℝ) / 2

class CuspKernelLaws : Prop where
  triad : Triad
  qReach : CuspRadiusFacts
  ground (R : LevelThreeModel) : Ground R
  base (R : LevelThreeModel) (c : Cap R.Y) :
    let r := (ground R).roof c
    R.kernel r = ⊤ ∧ Nat.card (deck r.b) = 1
  extent (R : LevelThreeModel) (r : Roof R.p) :
    (R.kernel r).Normal ∧ (R.kernel r).FiniteIndex
  exactKernel (R : LevelThreeModel) (A : Subgroup Γ(3)) [A.Normal] [A.FiniteIndex] :
    ∃ r : Roof R.p, R.kernel r = A
  intersection (R : LevelThreeModel) (A : Subgroup Γ(3)) [A.Normal] [A.FiniteIndex] (N : ℕ)
      (h : 0 < N) :
    ∃ r : Roof R.p, ∀ γ, γ ∈ R.kernel r ↔ γ ∈ A ∧ γ.val ∈ Γ(N)
  view {R : LevelThreeModel} {r : Roof R.p} (s : LevelThreeCuspData R r) : CuspCoverage s

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
