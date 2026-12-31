module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Thermal
public import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Projection
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Midpoint diffusion with a source

The recurrence used for smoothing thermal shifts. We give a discrete maximum
principle (avoiding an explicit random walk).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

section

variable {X Y : Type*} [MetricSpace X] [CAT0 X] [MetricSpace Y] [CAT0 Y]

/-- Neighbor midpoint in the order + then −. -/
def neighbors (w : ℤ → X) (i : ℤ) :=
  interp (w (i+1)) (w (i-1)) (1/2)

/-- Diffusion recurrence, for the finite-range sequences we use. -/
structure Diffused (α : ℝ) (z w : ℤ → X) : Prop where
  pos : 0 < α
  le : α ≤ 1
  eq (i) : w i = interp (neighbors w i) (z i) α
  fin : (Set.range w).Finite

variable {α : ℝ} {z w z' w' : ℤ → X}

lemma diffused_const (h : 0 < α) (k : α ≤ 1) (x : X) :
    Diffused α (fun _ => x) (fun _ => x) :=
  ⟨h,k,fun _ => by simp [neighbors],by simp⟩

namespace Diffused

open Langlands

omit [CAT0 X] [CAT0 Y] in
lemma map_interp (h : Diffused α z w)
    (f : X → Y) (hf : ∀ x y t, f (interp x y t) = interp (f x) (f y) t) :
    Diffused α (fun i => f (z i)) (fun i => f (w i)) where
  pos := h.pos
  le := h.le
  eq i := by
    simp only [neighbors, ← hf]
    exact congrArg f (h.eq i)
  fin := by simpa [← Set.range_comp] using! h.fin.image f

lemma max_principle (h : 0 < α) (k : α ≤ 1) (u : ℤ → ℝ)
    (bdd : BddAbove (Set.range u))
    (ineq : ∀ i, u i ≤ (1-α)*(u (i+1) + u (i-1))/2) :
    ∀ i, u i ≤ 0 := by
  have hi (i) := le_ciSup bdd i
  have := sub_nonneg.mpr k
  have hle : ⨆ i, u i ≤ (1-α) * ⨆ i, u i := by
    refine ciSup_le fun i => ?_
    linear_combination ineq i + (1-α)*(hi (i+1) + hi (i-1))/2
  intro i
  refine (hi i).trans ((mul_le_mul_iff_right₀ h).mp ?_)
  linear_combination hle

lemma dist_rec (h : Diffused α z w) (k : Diffused α z' w') (i : ℤ) :
    dist (w i) (w' i) ≤
      (1-α)*(dist (w (i+1)) (w' (i+1)) + dist (w (i-1)) (w' (i-1)))/2 +
      α * dist (z i) (z' i) := by

  rw [h.eq i, k.eq i, neighbors, neighbors]
  refine (dist_interp_interp_le _ _ _ _ h.pos.le h.le).trans ?_
  have := sub_nonneg.mpr h.le
  linear_combination (1-α) * dist_interp_interp_le (w (i+1)) (w (i-1)) (w' (i+1))
    (w' (i-1)) (t := 1/2) (by norm_num) (by norm_num)

/-- Comparison by a quadratic barrier. -/
lemma barrier (h : Diffused α z w) (k : Diffused α z' w')
    (a b : ℝ) (hb : 0 ≤ b) (le : ∀ i, dist (z i) (z' i) ≤ a + b * α * i^2) (i : ℤ) :
    dist (w i) (w' i) ≤ a + b * α * i^2 + b := by
  have := h.pos
  refine sub_nonpos.mp (max_principle h.pos h.le
    (fun i => dist (w i) (w' i) - (a + b * α * i^2 + b)) ?_ ?_ i)
  · obtain ⟨d, hd⟩ := ((h.fin.prod k.fin).image (fun p => dist p.1 p.2 - (a+b))).bddAbove
    refine ⟨d, ?_⟩
    rintro _ ⟨j,rfl⟩
    have dj : dist (w j) (w' j) - (a+b) ≤ d :=
      hd ⟨(_, _), ⟨⟨j,rfl⟩,⟨j,rfl⟩⟩,rfl⟩
    linear_combination dj + b * α * sq_nonneg (j : ℝ)
  · intro j
    push_cast
    linear_combination h.dist_rec k j + α * le j + b * sq_nonneg α

lemma dist_le (h : Diffused α z w) (k : Diffused α z' w') {r : ℝ}
    (le : ∀ i, dist (z i) (z' i) ≤ r) (i : ℤ) :
    dist (w i) (w' i) ≤ r := by
  simpa using h.barrier k r 0 le_rfl (by simpa) i

lemma unique (h : Diffused α z w) (k : Diffused α z' w') (e : ∀ i, z i = z' i) (i) :
    w i = w' i :=
  dist_le_zero.mp (h.dist_le k (fun i => by simp [e]) i)

/-- Closed convex hull. -/
lemma mem [CompleteSpace X] (h : Diffused α z w) {S : Set X}
    (hs : GeoConvex S) (hc : IsClosed S) (hz : ∀ i, z i ∈ S) (i) :
    w i ∈ S := by
  let v i := geoProj S (w i)
  have hp (i) : IsGeoProj S (w i) (v i) :=
    hs.isGeoProj hc.isComplete ⟨_,hz i⟩ _
  have hk := sub_nonneg.mpr h.le
  suffices dist (w i) (v i) ≤ 0 from dist_le_zero.mp this ▸ (hp i).mem
  refine max_principle h.pos h.le (fun i => dist (w i) (v i))
    (by simpa only [← Set.range_comp] using!
      (h.fin.image (fun x => dist x (geoProj S x))).bddAbove) ?_ i

  intro j
  have hv : neighbors v j ∈ S :=
    hs.interp_mem (hp _).mem (hp _).mem _
  refine ((hp j).min (hs.interp_mem hv (hz j) α)).trans ?_
  rw [h.eq j, neighbors, neighbors]
  refine (dist_interp_interp_le _ _ _ _ h.pos.le h.le).trans ?_
  rw [dist_self]
  linear_combination (1-α) * dist_interp_interp_le (w (j+1)) (w (j-1)) (v (j+1))
    (v (j-1)) (t := 1/2) (by norm_num) (by norm_num)

lemma map (h : Diffused α z w) {f : X → Y} (hf : Isometry f) :
    Diffused α (fun i => f (z i)) (fun i => f (w i)) :=
  h.map_interp f hf.interp

omit [CAT0 X] in
lemma shift (h : Diffused α z w) (a : ℤ) :
    Diffused α (fun i => z (i+a)) (fun i => w (i+a)) where
  pos := h.pos
  le := h.le
  eq i := by
    rw [h.eq, neighbors, neighbors, show i+a+1=i+1+a by omega, show i+a-1=i-1+a by omega]
  fin := h.fin.subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)

end Diffused

end

lemma Diffused.map₂ {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {z w : ℤ → X} {z' w' : ℤ → Y} {α : ℝ}
    (h : Diffused α z w) (k : Diffused α z' w')
    (f : X → Y → Z)
    (hf : ∀ a b c d t, f (interp a c t) (interp b d t) = interp (f a b) (f c d) t) :
    Diffused α (fun i => f (z i) (z' i)) (fun i => f (w i) (w' i)) where
  pos := h.pos
  le := h.le
  eq i := by rw [h.eq, k.eq, neighbors, neighbors, neighbors, hf, hf]
  fin := ((h.fin.prod k.fin).image (Function.uncurry f)).subset
    (by rintro _ ⟨i,rfl⟩; exact ⟨(w i,w' i),⟨⟨i,rfl⟩,⟨i,rfl⟩⟩,rfl⟩)

variable {H : Geo finiteKit} {A : Lab finiteKit} {α : ℝ}

lemma blend_eq (e : Gate A A) (h : 0 < α) (k : α ≤ 1) (x : State H A) :
    blend e α x =
      interp (interp (push e (blend e α x)) (push e.symm (blend e α x)) (1/2)) x α := by
  let f y := interp (interp (push e y) (push e.symm y) (1/2)) x α
  have g := sub_nonneg.mpr k

  have hf : ContractingWith ⟨1-α,g⟩ f := by
    refine ⟨show 1-α < 1 by linarith, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    refine (dist_interp_interp_le _ _ _ _ h.le k).trans ?_
    rw [dist_self, mul_zero, add_zero]
    refine mul_le_mul_of_nonneg_left
      ((dist_interp_interp_le _ _ _ _ (by norm_num) (by norm_num)).trans ?_) g
    rw [dist_push, dist_push]
    linarith
  exact Classical.epsilon_spec (p := fun y => y = f y) ⟨_,hf.fixedPoint_isFixedPt.symm⟩

lemma diffused_blend (h : 0 < α) (k : α ≤ 1) (x : State H A)
    (e : ℤ → Gate A A) (step : ∀ i, (e 1).trans (e i) = e (i+1)) :
    Diffused α (fun i => push (e i) x)
      (fun i => push (e i) (blend (e 1) α x)) where
  pos := h
  le := k
  eq i := by
    have hs := step (i-1)
    rw [sub_add_cancel] at hs
    have hm : (e 1).symm.trans (e i) = e (i-1) := by
      rw [← hs]
      ext l : 1
      rw [Gate.trans_apply, Gate.trans_apply, Gate.apply_symm_apply]
    conv_lhs => rw [blend_eq _ h k, push_interp, push_interp,
      ← push_trans, ← push_trans, step, hm]
    rfl
  fin := by
    have : Finite (Gate A A) := Finite.of_injective (fun g => (g : A → A))
      (fun _ _ H => Gate.ext (congrFun H))
    exact (Set.finite_range (fun g : Gate A A => push g (blend (e 1) α x))).subset
      (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
