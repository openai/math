module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Local
import OAI.NumberTheory.Langlands.Tensor.Price.Translation

/-! Smoothing over a finite stencil on the flat. Uniform
in microscopic scale and target price. -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical BigOperators


variable {X Y K : Type} [Field K] [NormedAddCommGroup X]

/-- A coarse copy of a finite ball, including price estimates for
placements of finitely many tests with support in the ball. -/
structure Coarse [MetricSpace Y] (H : Price X K) (p : Price Y K)
    (f : X → Y) (R U : ℝ) (tests : Finset (Test X K)) : Prop where
  gap (x y) : ‖x‖ ≤ R → ‖y‖ ≤ R → |dist (f x) (f y) - dist x y| ≤ 3+2*U
  upper {T D C} : T ∈ tests → Foot T D C → ∀ v : X → X,
    (∀ w ∈ D, ‖v w‖ ≤ R) →
    value (p.along (f ∘ v)) T ≤ value (H.along v) T + (1+C*(1+U))

variable {H : Price X K} [MetricSpace Y] {p : Price Y K}
  {f : X → Y} {R U : ℝ} {tests : Finset (Test X K)}

theorem Coarse.mono (h : Coarse H p f R U tests)
    {S more} (hs : S ≤ R) (sub : more ⊆ tests) : Coarse H p f S U more where
  gap x y a b := h.gap x y (a.trans hs) (b.trans hs)
  upper a b v c := h.upper (sub a) b v (fun x hx => (c x hx).trans hs)

/-- Move the whole picture a bounded amount. -/
theorem Coarse.move (h : Coarse H p f R 0 tests)
    (law : p.MetricLaw .trivial)
    {g : X → Y} (near : ∀ x, dist (g x) (f x) ≤ U) :
    Coarse H p g R U tests where
  gap x y hx hy := by
    have a := abs_le.mp (h.gap x y hx hy)
    rw [abs_le]
    constructor
    · linarith [dist_triangle4 (f x) (g x) (g y) (f y), dist_comm (f x) (g x),
        near x, near y]
    · linarith [dist_triangle4 (g x) (f x) (f y) (g y), dist_comm (f y) (g y),
        near x, near y]
  upper ht foot v hv := by
    have hu : 0 ≤ U := dist_nonneg.trans (near 0)
    apply (foot law.toLaw (f ∘ v) _ hu (fun x _ => by rw [law.gap_eq, dist_comm]; exact near _)).trans
    linarith [h.upper ht foot v hv]

/-- A finite list of centers in X. -/
structure Sample (X : Type) where
  Ω : Type
  [finite : Fintype Ω]
  [inh : Nonempty Ω]
  z : Ω → X

attribute [instance] Sample.finite Sample.inh

/-- Smooth via averaging with these offsets. -/
def Sample.smooth [Nonempty Y] (s : Sample X) (f : X → Y) (x : X) : Y :=
  bary (fun i => f (x + s.z i))

variable [NormedSpace ℝ X]

/-- Good smoothing stencil for a given list of tests and tolerances. -/
def Stencil (H : Price X K) (tests : Finset (Test X K))
    (U δ A : ℝ) (J : ℕ) (s : Sample X) : Prop :=
  (∀ i, ‖s.z i‖ ≤ A) ∧
    ∀ {Y : Type} [MetricSpace Y] [CAT0 Y] [Nonempty Y] [CompleteSpace Y]
      {p : Price Y K}, p.MetricLaw .trivial →
      ∀ {f R}, Coarse H p f R U tests →
      ∀ x, ‖x‖ + A ≤ R →
      dist (s.smooth f x) (f x) ≤ A ∧
      ∀ T ∈ tests, J * value (p.along (fun w => s.smooth f (x + micro J w))) T ≤
        value H T + δ

/-- Choose a uniform nonnegative upper bound on a finite set. -/
theorem cap {α : Type} (D : Finset α) (F : α → ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ w ∈ D, F w ≤ M := by
  obtain ⟨M,h⟩ := (D.finite_toSet.image F).bddAbove
  exact ⟨max M 0, le_max_right .., fun w hw => (h ⟨w,hw,rfl⟩).trans (le_max_left ..)⟩

theorem divide (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ B/k ≤ δ := by
  obtain ⟨k,h⟩ := exists_nat_gt (max (B/δ) 0)
  obtain ⟨h,hk⟩ := max_lt_iff.mp h
  exact ⟨k,by exact_mod_cast hk, (div_le_iff₀' hk).mpr ((div_lt_iff₀ hd).mp h).le⟩

variable [PlacementAPI]

theorem similarity (hh : H.MetricLaw .trivial) (hom : H.Homogeneous)
    (x : X) {k : ℝ} (hk : 0 < k) :
    H.along (fun w => x + k • w) = H.scale k := by
  have hf : H.FlatGap .trivial := by
    constructor
    · intro z x y
      rw [hh.gap_eq, hh.gap_eq, dist_add_left]
    · intro a x y
      rw [hh.gap_eq, hh.gap_eq, dist_smul₀, Real.norm_eq_abs]
  have plus : H.along (x + ·) = H := by
    refine Price.ext (fun A t => ?_)
    rw [Price.along_eval]; exact hh.eval_shift rfl hf x A t
  change H.along ((x+·) ∘ (k • ·)) = _
  rw [← Price.along_along,plus,hom k hk]

theorem stencil (hh : H.MetricLaw .trivial) (hom : H.Homogeneous)
    (tests : Finset (Test X K)) (hu : 0 ≤ U) {δ : ℝ} (hd : 0 < δ) :
    ∃ A, 0 ≤ A ∧ ∀ J : ℕ, 0 < J → ∃ s, Stencil H tests U δ A J s := by
  obtain ⟨D,C,_,feet⟩ := uniform_foot tests
  obtain ⟨M,hm,norm⟩ := cap D (‖·‖)
  let E := 1+C*(1+U)
  obtain ⟨k,hk,he⟩ := divide E (half_pos hd)
  have : NeZero k := ⟨hk.ne'⟩
  let B := k*M+3+2*U
  have hb0 : 0 ≤ k*M := by positivity
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨L,hl,hloss⟩ := divide (2*C*B) (half_pos hd)
  have : NeZero L := ⟨hl.ne'⟩
  let A := B + radius D L
  have ha : 0 ≤ A := add_nonneg hb (radius_nonneg ..)
  refine ⟨A, ha, ?_⟩
  intro J hj
  have : NeZero J := ⟨hj.ne'⟩
  obtain ⟨W⟩ := exists_wheel D hl hj
  refine ⟨⟨W.Ω,W.z⟩, fun i => (W.norm i).trans (le_add_of_nonneg_left hb), ?_⟩
  intro Y _ _ _ _ p law f R coarse x hx
  have in_ball {z} (hz : ‖z‖ ≤ radius D L) : ‖x+z‖+k*M ≤ R := by
    unfold A B at hx
    linarith only [hz,hx,hu,norm_add_le x z]
  have in_more {z} (hz : ‖z‖ ≤ radius D L)
      {w} (hw : w ∈ D) {y : X} (hy : ‖y‖ ≤ k*‖w‖) :
      ‖y‖ ≤ k*M ∧ ‖x+z+y‖ ≤ R := by
    have h := hy.trans (mul_le_mul_of_nonneg_left (norm w hw) (by positivity))
    exact ⟨h,(norm_add_le _ _).trans ((add_le_add le_rfl h).trans (in_ball hz))⟩
  constructor
  · apply bary_near
    intro i
    have g := (abs_le.mp (coarse.gap (x + W.z i) x
      ((le_add_of_nonneg_right hb0).trans (in_ball (W.norm i)))
      ((le_add_of_nonneg_right ha).trans hx))).2
    rw [dist_self_add_left] at g
    change dist (f (x + W.z i)) (f x) ≤ k*M+3+2*U+radius D L
    linarith only [g,hb0,W.norm i]
  intro T ht
  refine le_trans (smooth_local law W f x (feet T ht) (k := k)
    (H := value H T) (E := E) hb ?_ ?_) ?_
  · intro w hw z hz y hy
    obtain ⟨h₁,h₂⟩ := in_more hz hw hy
    have g := (abs_le.mp (coarse.gap _ _ h₂
      ((le_add_of_nonneg_right hb0).trans (in_ball hz)))).2
    rw [dist_self_add_left] at g
    unfold B
    linarith only [g,h₁]
  · intro z hz
    have : 0 < (k:ℝ) := by positivity
    rw [← value_scale hh.toLaw this, ← similarity hh hom (x+z) this]
    apply coarse.upper ht (feet T ht)
    intro w hw
    exact (in_more hz hw (by rw [norm_smul,Real.norm_of_nonneg this.le])).2
  · linarith only [he,hloss]

end OAI.NumberTheory.Langlands.Tensor.HeightProof
