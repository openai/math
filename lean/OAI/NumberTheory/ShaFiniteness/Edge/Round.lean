module

public import OAI.NumberTheory.ShaFiniteness.Edge.Tiny
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Base

/-!
# Rounding for thermal packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real Filter Topology

universe u
variable (p : Param)

@[money_unfold] def δ : ℝ := 1 / p.P ^ 3000

lemma δ_pos : 0 < δ p := by money

lemma hasGrid :
    ∃ g : Levels, g.lo = -(2*p.P) ∧ g.hi = 2*p.P ∧ g.mesh ≤ δ p / 2 :=
  Levels.exists_fine (by money) (by money)

def grid := (hasGrid p).choose

variable {X : Type u} [Flags X]

/-- Round on a fine mesh after clipping, then center. -/
def mesh (x : X) : X :=
  shift ((grid p).round x) (-len ((grid p).round x))

lemma mesh_len (hn : rate X = 1) (x : X) : len (mesh p x) = 0 := by
  simp [mesh, len_shift, hn]

lemma mesh_simple (x : X) : Simple (mesh p x) :=
  ((grid p).supports_round x).simple.shift _

lemma mesh_cut (x : X) (P : Obj X → Prop) (ht : P ⊤) (hb : P ⊥)
    (hx : ∀ t, P (cut x t)) (t) : P (cut (mesh p x) t) := by
  rw [mesh, cut_shift]
  exact ((grid p).supports_round x).cases_cut ht hb (fun i => by rw [Levels.cut_round]; apply hx) _

lemma grid_spec :
    (grid p).lo = -(2*p.P) ∧ (grid p).hi = 2*p.P ∧ (grid p).mesh ≤ δ p / 2 :=
  (hasGrid p).choose_spec

lemma mesh_cap (hn : rate X = 1) (x : X) : InCap (-(p.P^2)) (p.P^2) (mesh p x) := by
  have h := ((grid p).supports_round x).cap
  rw [(grid_spec p).1, (grid_spec p).2.1] at h
  have l := len_mono h.1
  have r := len_mono h.2
  rw [len_anchor, hn] at l r
  have : 4*p.P ≤ p.P^2 := by money
  refine (h.shift _).mono ?_ ?_ <;> linarith

private lemma clip_point {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (max (min t a) (-a) - t)^2 ≤ 2 * exp (-a) * (exp t + exp (-t)) := by
  have h (s) (hs : a ≤ s) : (s-a)^2 ≤ 2 * exp (-a) * exp s := by
    have k := pow_div_factorial_le_exp _ (sub_nonneg.mpr hs) 2
    norm_num [Nat.factorial] at k
    rw [mul_assoc, ←exp_add, neg_add_eq_sub]
    linarith
  rw [mul_add]
  rcases le_total a t with ht|ht
  · rw [min_eq_right ht, max_eq_left (by linarith), show (a-t)^2 = (t-a)^2 by ring]
    exact (h t ht).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left ht]
  rcases le_total (-a) t with h'|h'
  · rw [max_eq_left h', sub_self]
    rw [zero_pow (by decide)]
    positivity
  · rw [max_eq_right h', show -a-t = -t-a by ring]
    exact (h (-t) (by linarith)).trans (le_add_of_nonneg_left (by positivity))

variable [FlagTheory.{u}] {p} {x : X}

structure Regular (p : Param) (x : X) : Prop where
  norm : rate X = 1
  center : len x = 0
  upper : Bnd 0 x 1 p.P
  lower : Bnd x 0 1 p.P

lemma Regular.clip_dist (h : Regular p x) :
    dist x (clip x (-(2*p.P)) (2*p.P)) ≤ δ p / 2 := by
  apply le_of_sq_le_sq _ (by money)
  rw [dist_sq_clip]
  have plus : Bill (displ 0 x) (fun t => exp t) (exp p.P) := by
    simpa [Moment] using h.upper.moment
  have minus : Bill (displ 0 x) (fun t => exp (-t)) (exp p.P) := by
    simpa [Moment] using h.lower.reverse
  refine (((plus.add minus).scale (by positivity)).mono (by fun_prop)
    (fun _ => sq_nonneg _) (clip_point (by money))).bound.trans ?_
  rw [← two_mul, mul_mul_mul_comm, ← exp_add, show -(2*p.P)+p.P = -p.P by ring]
  money

lemma Regular.dist_mesh (h : Regular p x) : dist x (mesh p x) ≤ δ p := by
  rw [dist_comm]
  have dc : dist (mesh p x) x ≤ dist ((grid p).round x) x := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [mesh, dist_sq_shift, h.norm, h.center]
    nlinarith
  have k := (grid p).dist_round_clip x
  rw [(grid_spec p).1, (grid_spec p).2.1, h.norm, sqrt_one, one_mul] at k
  exact dc.trans ((dist_triangle_right ..).trans ((add_le_add
    (k.trans (grid_spec p).2.2) h.clip_dist).trans_eq (add_halves _)))

lemma Regular.cost_mesh (h : Regular p x) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w →
      Bnd (dil w x) (dil w (mesh p x)) (δ p) (δ p * w^2) ∧
      Bnd (dil w (mesh p x)) (dil w x) (δ p) (δ p * w^2) := by
  have l : len x = len (mesh p x) := h.center.trans (mesh_len p h.norm x).symm
  have cap := mesh_cap p h.norm x
  have f := h.lower.trans (Bnd.of_le h.norm one_pos cap.2)
  have g : 0 ≤ shift (mesh p x) (p.P^2) := by
    refine le_trans ?_ (shift_le_shift cap.1 (le_refl (p.P^2)))
    rw [anchor, shift_shift, neg_add_cancel, shift_zero]
  have g' := (Bnd.of_le h.norm one_pos g).trans h.upper
  filter_upwards [f.eventually g' h.norm l (δ_pos p) h.dist_mesh,
    g'.eventually f h.norm l.symm (δ_pos p) ((dist_comm ..).trans_le h.dist_mesh)]
    with w h₁ h₂ hw using ⟨h₁ hw, h₂ hw⟩

end OAI.NumberTheory.ShaFiniteness.Edge
