module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Frob
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tube.Projection
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Labelling deep points by branches

In any fixed model the coordinate of a depth-`h` point lies within
`O(p⁻ʰ)` of a preferred root (its label), hence agreeing with
any nearest-root rule for sufficiently deep points. Branch indicators
are approximable functions above some fixed depth; use polynomial
interpolation followed by powering.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Polynomial

variable {p : ℕ} [Fact p.Prime]

namespace Model

variable (m : Model p)

lemma exists_label (y : Tube p) :
    ∃ a : m.roots, ∃ v, y.Fits m v ∧ Nearest m.roots v a := by
  obtain ⟨v, hv⟩ := y.exists_fits m
  obtain ⟨a, ha⟩ := exists_nearest m.nonempty v
  exact ⟨⟨a, ha.1⟩, v, hv, ha⟩

/-- A branch label, canonical on deep points. -/
def label (y : Tube p) : m.roots :=
  (m.exists_label y).choose

lemma label_bound :
    ∃ A ≥ (1 : ℝ), ∀ (y : Tube p) v, y.Fits m v →
      dist v (m.label y : Cp p) ≤ A * radius p y.h := by
  obtain ⟨C, hC, hb⟩ := nearest_bound m.nonempty
  refine ⟨max C 1, le_max_right .., fun y v hv => ?_⟩
  obtain ⟨w, hw, hn⟩ := (m.exists_label y).choose_spec
  apply chain ((hv.dist_le hw).trans
    (le_mul_of_one_le_left (radius_pos ..).le (le_max_right ..)))
  exact (hb _ _ hn).trans (mul_le_mul (le_max_left ..) hw.deep
    (prodDist_nonneg ..) (le_max_of_le_left hC.le))

lemma label_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℕ in atTop, ∀ y : Tube p, c ≤ y.h → ∀ v, y.Fits m v →
      dist v (m.label y : Cp p) < ε := by
  obtain ⟨A, _, h⟩ := m.label_bound
  obtain ⟨k, hk⟩ := eventually_atTop.1 (radius_small p A hε)
  exact eventually_atTop.2 ⟨k, fun c hc y hy v hv =>
    (h y v hv).trans_lt (hk _ (hc.trans hy))⟩

/-- The labels can be read off from any representative. -/
def Separated (c : ℕ) : Prop :=
  ∀ y : Tube p, c ≤ y.h → ∀ v, y.Fits m v →
    ∀ a, Nearest m.roots v a → (m.label y : Cp p) = a

lemma eventually_separated : ∀ᶠ c : ℕ in atTop, m.Separated c := by
  obtain ⟨ε, hε, he⟩ := separated m.roots
  filter_upwards [m.label_close hε] with c hc
  intro y hy v hv a ha
  have hd := hc y hy v hv
  have hmem := (m.label y).property
  exact he _ hmem _ ha.1
    ((dist_triangle_max _ v _).trans_lt (max_lt ((dist_comm ..).trans_lt hd)
      ((ha.2 _ hmem).trans_lt hd)))

variable {m} in
lemma Separated.cross {c} (hs : m.Separated c) {h} (hh : 1 < h) (hc : c ≤ h)
    (g : inertia p) :
    (m.label (Tube.cross hh g) : Cp p) = (g : Gp p) • m.pi :=
  hs (Tube.cross hh g) hc _ (Tube.cross_fits _ _ _) _
    (nearest_self (m.smul_mem g.property))

lemma exists_inertia (a : m.roots) :
    ∃ g : inertia p, (g : Gp p) • m.pi = (a : Cp p) := by
  obtain ⟨g, hg, e⟩ := (m.mem _).mp a.property
  exact ⟨⟨g, hg⟩, e⟩

/-- A chosen lift to inertia for each root. -/
def sigma (a : m.roots) : inertia p :=
  (m.exists_inertia a).choose

lemma sigma_pi (a : m.roots) : (m.sigma a : Gp p) • m.pi = (a : Cp p) :=
  (m.exists_inertia a).choose_spec

private lemma poly_close (P : (Cp p)[X]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℕ in atTop, ∀ y : Tube p, c ≤ y.h → ∀ v, y.Fits m v →
      dist (P.eval v) (P.eval (m.label y : Cp p)) ≤ ε := by
  have per (a : m.roots) :
      ∀ᶠ c : ℕ in atTop, ∀ y : Tube p, c ≤ y.h → ∀ v, y.Fits m v → m.label y = a →
        dist (P.eval v) (P.eval a) ≤ ε := by
    obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp P.continuous (a : Cp p) _ hε
    filter_upwards [m.label_close hδ] with c hc
    rintro y hy v hv rfl
    exact (hd _ (hc y hy v hv)).le
  filter_upwards [eventually_all.mpr per] with c hc
  exact fun y hy v hv => hc _ y hy v hv rfl

open scoped Classical

/-- Approximability of all branch selectors. -/
def Good (c : ℕ) : Prop :=
  ∀ a, Approx c (fun y => if m.label y = a then 1 else 0)

lemma eventually_good : ∀ᶠ c : ℕ in atTop, m.Good c := by
  unfold Good
  apply eventually_all.mpr
  intro a
  let ind (x : Cp p) : Cp p := if x = a then 1 else 0
  let P := Lagrange.interpolate m.roots id ind
  have e (b : m.roots) :
      P.eval (b : Cp p) = if b = a then 1 else 0 := by
    have h : P.eval (b : Cp p) = ind b :=
      Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) b.property
    simpa only [ind, Subtype.val_inj] using h
  filter_upwards [m.poly_close P (radius_pos p 1)] with c hc
  apply approx_by_frob (by intro y; split <;> simp)
  intro k
  filter_upwards [eventually_ge_atTop m] with n ⟨Q, hQ⟩
  refine ⟨P.comp (Q.map (base p).subtype), fun y hy v hv => ?_⟩
  have hm : y.Rep m.opi (ev v Q) :=
    (show oev n.opi Q = m.opi from Subtype.ext hQ) ▸ hv.eval Q
  refine ⟨P.eval (m.label y : Cp p), ?_, ?_, ?_⟩
  · rw [e]; split <;> simp
  · rw [e]
    have hp := pow_ne_zero k (Fact.out : p.Prime).ne_zero
    split
    · exact (one_pow _).symm
    · exact (zero_pow hp).symm
  · rw [eval_comp, eval_map_subtype, dist_comm]
    exact hc y hy _ hm

variable {m}

lemma Good.approx {c} (h : m.Good c) (f : m.roots → Tube p → Cp p)
    (hf : ∀ a, Approx c (f a)) :
    Approx c (fun y => f (m.label y) y) := by
  have e : (fun y => f (m.label y) y) =
      fun y => ∑ a, (if m.label y = a then (1 : Cp p) else 0) * f a y := by
    funext y
    simp
  rw [e]
  exact approx_sum _ (fun a y => _ * f a y) (fun a => (h a).mul (hf a))

end Model

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
