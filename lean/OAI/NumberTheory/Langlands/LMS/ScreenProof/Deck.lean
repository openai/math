module

public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.LMS.SyncAPI
public import OAI.NumberTheory.Langlands.LMS.Stage
public import OAI.NumberTheory.Langlands.LMS.Test.TestScale
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.LMS.TestGeometry

/-!
# Multi-head ray quotes and synchronization

For each concrete system use one copy of the system at infinity, with its
solar map. Single out a "star" concrete head (also denoted gen) to test
the budget.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open Langlands

open Langlands.EN _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {A : Row C}

section
variable {S : LMS C} (T : S.TitsSystem)

lemma faithful (x y : T.space A) :
    Tendsto (fun t => dist (T.solar (dilate t x)) (T.solar (dilate t y)) / t)
      atTop (𝓝 (dist x y)) := by
  simp_rw [T.eval]
  rw [← T.iso.dist_eq x y]
  exact Tits.tendsto_ratio _ _ 0 0

lemma to_sky {f : ℝ → S A} (z : f 0 = 0) (ray : IsGeoRay f) :
    ∃ x : T.space A, ∀ t, 0 ≤ t → T.solar (dilate t x) = f t := by
  obtain ⟨x, hx⟩ := T.iso.surjective (titsEnd f)
  exact ⟨x, fun t ht => by rw [T.eval, hx, ← z, ray.titsEnd_ray ht]⟩

variable [JTheory.{0}]

lemma dir (x : T.space A) : T.solar.dir x = T.iso x := by
  rw [← dist_eq_zero]
  refine tendsto_nhds_unique (Tits.tendsto_ratio _ _ 0 0) ?_
  simp [T.solar.laws.dir_ray, T.eval]

lemma unscale (x : T.space A) (m : Test A) :
    Tendsto (fun t => T.solar.J x ((m.scale t).eval S) / t)
      atTop (𝓝 (pairing x (m.eval T.space))) := by
  let y := m.eval T.space
  have h := (Tits.tendsto_pairing (T.iso x) (T.iso y) 0).neg
  rw [neg_neg, T.iso.isometry.pairing (T.iso_zero A)] at h
  refine h.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  dsimp only
  rw [T.solar.laws.J_eq, dir, ← T.eval]
  unfold y
  rw [m.dilate_eval _ ht, Test.path, T.solar.map_test, neg_div]

end

variable {I : Type} {n : I → ℝ} {L : RefSite I → LMS C}

abbrev Fleet (L : RefSite I → LMS C) := (p : RefSite I) → (L p).TitsSystem

namespace Fleet
variable (T : Fleet L)

abbrev Token (A : Row C) := (p : RefSite I) → (T p).space A

def excess (x : T.Token A) (m : Test A) (i : I) :=
  (T (.loc i)).solar.J (x (.loc i)) (m.eval (L (.loc i))) -
    pairing (x .gen) (m.eval (T .gen).space)

/-- The part not involving systems of tokens. -/
structure Budget (n : I → ℝ) (x : T.Token A) (c : ℝ) : Prop where
  upper (m : Test A) (s : Finset I) : ∑ i ∈ s, n i * T.excess x m i ≤ c
  lower (m : Test A) (i) : -c ≤ n i * T.excess x m i

variable {T}

lemma Budget.align [JTheory.{0}] {x : T.Token A} {c} (h : T.Budget n x c) (m : Test A)
    (i : I) (hi : 0 < n i) :
    pairing (x .gen) (m.eval (T .gen).space) =
      pairing (x (.loc i)) (m.eval (T (.loc i)).space) := by
  classical
  have zero (r : ℝ) : Tendsto (fun t => r / n i / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lim : Tendsto (fun t => T.excess x (m.scale t) i / t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (zero (-c)) (zero c) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact div_le_div_of_nonneg_right ((div_le_iff₀' hi).mpr (h.lower _ _)) ht
    · filter_upwards [eventually_ge_atTop 0] with t ht
      apply div_le_div_of_nonneg_right _ ht
      rw [le_div_iff₀' hi]
      simpa using h.upper (m.scale t) {i}
  symm
  rw [← sub_eq_zero]
  refine tendsto_nhds_unique ((unscale (T (.loc i)) _ m).sub_const _) ?_
  refine lim.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have test := m.dilate_eval (T .gen).space ht.le
  rw [Test.path] at test
  dsimp only
  rw [excess, sub_div, ← test, pairing_dilate_right _ _ ht.le, mul_div_cancel_left₀ _ ht.ne']

structure Deck (T : Fleet L) (n : I → ℝ) where
  cap {A : Row C} : T.Token A → ℝ → Prop
  pure : (L .gen).Pure
  pos (i) : 0 < n i
  split {A : Row C} (m : Test A) : cap (fun p => m.eval (T p).space) 0
  mul {A B : Row C} {x : T.Token A} {y : T.Token B} {c d} (hx : cap x c) (hy : cap y d) :
    cap (fun p => (T p).space.mul (x p) (y p)) (c + d)
  budget {A : Row C} {x : T.Token A} {c} (hx : cap x c) : T.Budget n x c
  det {A : Row C} {x : T.Token A} {c} (hx : cap x c) (p) :
    (T p).space.Centered (shift (x p) (-rk (x p)))

end Fleet

/-- Upstream synchronization consequence needed here.
Stars span a sub-cone that embeds isometrically into each sky.
This needs the extension step even for an empty family of local heads. -/
class SyncHull : Prop where
  get {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
    {L : RefSite I → LMS C} {T : Fleet L} (q : T.Deck n) :
    ∃ (G : LMS C), G.Cone ∧ ∃ e : ∀ p, G.Embedding (T p).space,
      ∀ {A : Row C} {x : T.Token A} {c}, q.cap x c → ∃ z : G A, ∀ p, e p z = x p

structure Engine (n : I → ℝ) (L : RefSite I → LMS C) where
  G : LMS C
  r (p) : G.Solar (L p)
  ht : Height G n (fun i => L (.loc i)) (fun i => r (.loc i))
  cone : G.Cone
  pure : G.Pure
  neutral : ht.Neutral
  pos (i) : 0 < n i
  star {A : Row C} (x y : G A) :
    Tendsto (fun t => dist (r .gen (dilate t x)) (r .gen (dilate t y)) / t)
      atTop (𝓝 (dist x y))

attribute [instance] Engine.cone Engine.pure

namespace Engine
variable (E : Engine n L)

abbrev stage : Stage C n :=
  ⟨E.G, _, _, E.ht, E.cone, E.pure, E.neutral, E.pos⟩

lemma ext {x y : E.G A}
    (h : ∀ t, 0 ≤ t → E.r .gen (dilate t x) = E.r .gen (dilate t y)) :
    x = y := by
  refine dist_eq_zero.mp (tendsto_nhds_unique (E.star x y) (tendsto_const_nhds.congr' ?_))
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h t ht, dist_self, zero_div]

end Engine
end OAI.NumberTheory.Langlands.LMS.ScreenProof
