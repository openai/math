module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.State

/-!
# Root rescaling of macroscopic quantities

Support for the Schanuel thermal argument.
In `Growth` one usually evaluates squared distances and other lengths on a chosen scale.
Here we add a convenience for working with distances themselves: evaluate on
the scale obtained by taking square roots of the weights. One must remember that
trimming is not multiplicative; identities between evaluations need care.
In particular, squaring the root-scale value needn't in general give the
original-scale value on the square. But the real cut is still readable.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence.Schanuel
open Filter
open scoped Topology

variable {ι : Type*}

variable (s : Scale ι) {f : ι → ℝ} {a b r : ℝ}

/-- Scale for evaluating distances when evaluating squared distances at `s`. -/
abbrev root : Scale ι :=
  { s with weight := fun i => √(s.weight i), nonneg := fun _ => Real.sqrt_nonneg _ }

theorem root_eval_eq_of_sq (hf : ∀ᶠ i in s.U, 0 ≤ f i)
    (h : s.eval (fun i => (f i)^2) = algebraMap ℝ _ r) :
    s.root.eval f = algebraMap ℝ _ (√r) := by
  apply s.root.eval_tendsto_iff.mpr
  refine (s.eval_tendsto_iff.mp h).sqrt.congr' (hf.mono fun i hi => ?_)
  dsimp
  rw [Real.sqrt_mul (s.nonneg _), Real.sqrt_sq hi]

theorem eval_sq_eq_of_root (h : s.root.eval f = algebraMap ℝ _ r) :
    s.eval (fun i => (f i)^2) = algebraMap ℝ _ (r^2) := by
  apply s.eval_tendsto_iff.mpr
  refine ((s.root.eval_tendsto_iff.mp h).pow 2).congr' (Eventually.of_forall fun i => ?_)
  change (√(s.weight i) * f i)^2 = s.weight i * (f i)^2
  rw [mul_pow, Real.sq_sqrt (s.nonneg _)]

theorem root_eval_eq_iff (hf : ∀ᶠ i in s.U, 0 ≤ f i) (hr : 0 ≤ r) :
    s.root.eval f = algebraMap ℝ _ r ↔
      s.eval (fun i => (f i)^2) = algebraMap ℝ _ (r^2) :=
  ⟨s.eval_sq_eq_of_root, fun h => by simpa only [Real.sqrt_sq hr] using s.root_eval_eq_of_sq hf h⟩

theorem root_eval_eq_zero_iff (hf : ∀ᶠ i in s.U, 0 ≤ f i) :
    s.root.eval f = 0 ↔ s.eval (fun i => (f i)^2) = 0 := by
  simpa only [zero_pow (by decide : 2 ≠ 0), map_zero] using s.root_eval_eq_iff hf (le_refl 0)

theorem read_range (ha : algebraMap ℝ _ a ≤ s.eval f)
    (hb : s.eval f ≤ algebraMap ℝ _ b) :
    ∃ r ∈ Set.Icc a b, s.eval f = algebraMap ℝ _ r := by
  have h : s.eval f = algebraMap ℝ _ (s.eval f).toReal := trim_bounded ha hb
  exact ⟨_, ⟨(algebraMap_strictMono _).le_iff_le.mp (ha.trans_eq h),
    (algebraMap_strictMono _).le_iff_le.mp (h.ge.trans hb)⟩, h⟩

theorem read_nonneg (h0 : 0 ≤ s.eval f) (hb : s.eval f ≤ algebraMap ℝ _ b) :
    ∃ r ∈ Set.Icc 0 b, s.eval f = algebraMap ℝ _ r :=
  s.read_range (by rwa [map_zero]) hb

theorem root_eval_le_iff (hf : ∀ᶠ i in s.U, 0 ≤ f i) (hr : 0 ≤ r) :
    s.root.eval f ≤ algebraMap ℝ _ r ↔
      s.eval (fun i => (f i)^2) ≤ algebraMap ℝ _ (r^2) := by
  constructor
  · intro h
    obtain ⟨x, ⟨hx, hxr⟩, hxe⟩ := s.root.read_nonneg (s.root.eval_nonneg hf) h
    rw [s.eval_sq_eq_of_root hxe]
    exact (algebraMap_strictMono _).monotone (pow_le_pow_left₀ hx hxr 2)
  · intro h
    have h0 := s.eval_nonneg (Eventually.of_forall fun i => sq_nonneg (f i))
    obtain ⟨x, ⟨_, hxr⟩, hxe⟩ := s.read_nonneg h0 h
    rw [s.root_eval_eq_of_sq hf hxe]
    exact (algebraMap_strictMono _).monotone (Real.sqrt_le_iff.mpr ⟨hr, hxr⟩)

end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Topology

variable {ι : Type*}

namespace StateFamily

variable {B : ScaledFamily ι} {X : ι → Type} (x y z : StateFamily B X)

/-- Macroscopic distance (at the square root scale). -/
def distRoot : RealGerm B.U := B.root.eval fun i => dist (x i) (y i)

lemma distRoot_nonneg : 0 ≤ x.distRoot y :=
  B.root.eval_nonneg (Eventually.of_forall fun _ => dist_nonneg)

lemma distRoot_comm : x.distRoot y = y.distRoot x :=
  B.root.eval_congr (Eventually.of_forall fun _ => dist_comm ..)

@[simp]
lemma distRoot_self : x.distRoot x = 0 := by
  simp [distRoot]

lemma distRoot_triangle : x.distRoot z ≤ x.distRoot y + y.distRoot z := by
  rw [distRoot, distRoot, distRoot, ← Scale.eval_add]
  exact B.root.eval_mono (Eventually.of_forall fun _ => dist_triangle ..)

lemma distRoot_eq_zero_iff :
    x.distRoot y = 0 ↔ x.sq y = 0 :=
  B.root_eval_eq_zero_iff (Eventually.of_forall fun _ => dist_nonneg)

lemma distRoot_le_iff {r : ℝ} (hr : 0 ≤ r) :
    x.distRoot y ≤ algebraMap ℝ _ r ↔ x.sq y ≤ algebraMap ℝ _ (r^2) :=
  B.root_eval_le_iff (Eventually.of_forall fun _ => dist_nonneg) hr

lemma distRoot_eq_iff {r : ℝ} (hr : 0 ≤ r) :
    x.distRoot y = algebraMap ℝ _ r ↔ x.sq y = algebraMap ℝ _ (r^2) :=
  B.root_eval_eq_iff (Eventually.of_forall fun _ => dist_nonneg) hr

end StateFamily

end OAI.NumberTheory.Transcendence.Schanuel.Growth
