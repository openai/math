module

public import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.WidthDensity

/-!
# Tangent-width identification

Following *Euclidean geometry in the asymptotic spectrum of tensors*
(OpenAI, Nov 24 2026), theorem on mean width of a shared label.
-/

open scoped Pointwise
open Finset

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- Properties of tangent width. -/
public structure Homogeneous (D : Finset E → ℝ) : Prop where
  le {s t : Finset E} : s.Nonempty → t.Nonempty →
    (∀ u, suppFun s u ≤ suppFun t u) → D s ≤ D t
  pair (x y : E) : D {x,y} = dist x y
  triple (x y z : E) : D {x,y,z} ≤ meanWidth {x,y,z}
  union {s t u : Finset E} : u.Nonempty → u ⊆ s → u ⊆ t →
    D (s ∪ t) + D u ≤ D s + D t
  scale {s : Finset E} : s.Nonempty → ∀ {r : ℝ}, 0 < r → D (s.image (r • ·)) = r * D s
  add {s t : Finset E} : s.Nonempty → t.Nonempty → D (s + t) ≤ D s + D t

namespace Homogeneous

variable {D : Finset E → ℝ} (h : Homogeneous D)
variable {s t : Finset E}

include h

private lemma mono (hs : s.Nonempty) (hst : s ⊆ t) : D s ≤ D t :=
  h.le hs (hs.mono hst) (suppFun_mono hs hst)

private lemma single (x : E) : D {x} = 0 := by simpa using h.pair x x

private lemma shift (hs : s.Nonempty) (x : E) : D (s + {x}) = D s := by
  apply le_antisymm
  · simpa [h.single] using h.add hs (singleton_nonempty x)
  · have l := h.add (hs.add (singleton_nonempty x)) (singleton_nonempty (-x))
    rwa [h.single, add_zero, add_assoc, singleton_add_singleton, add_neg_cancel,
      singleton_zero, add_zero] at l

private lemma step (hs : s.Nonempty) (x y : E) :
    D (s + {0,x+y}) + D s ≤ D (s + {0,x}) + D (s + {0,y}) := by
  let t := ({x} : Finset E) + {0,y}
  have xt : x ∈ t := by
    simpa using add_mem_add (mem_singleton_self x) (mem_insert_self (0 : E) {y})
  have l : D (s + {0,x+y}) ≤ D ((s + {0,x}) ∪ (s + t)) := by
    apply h.mono (hs.add (insert_nonempty ..))
    rw [← Finset.add_union]
    apply Finset.add_subset_add_left
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_union_left _ (mem_insert_self ..), mem_union_right _
      (add_mem_add (mem_singleton_self _) (by simp))⟩
  have r : D (s + t) = D (s + {0,y}) := by
    unfold t
    rw [add_comm ({x} : Finset E), ← add_assoc, h.shift (hs.add (insert_nonempty ..))]
  have m := h.union (s := s + {0,x}) (t := s + t) (hs.add (singleton_nonempty x))
    (Finset.add_subset_add_left (by simp))
    (Finset.add_subset_add_left (singleton_subset_iff.mpr xt))
  rw [r, h.shift hs] at m
  exact (add_le_add_left l _).trans m

/-- Segment extrusion is exact: submodularity allows paying at most n
times the single extrusion cost for extrusion by n times the segment;
now use the diameter lower bound. -/
private lemma segment (hs : s.Nonempty) (x : E) :
    D (s + {0,x}) = D s + ‖x‖ := by
  apply le_antisymm
  · simpa only [h.pair, dist_zero_left] using h.add hs (insert_nonempty (0:E) {x})
  let b := D (s + {0,x}) - D s
  have upper (n : ℕ) : D (s + {0,(n:ℝ) • x}) ≤ D s + n * b := by
    induction n with
    | zero => simp [singleton_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul]
      unfold b at *
      linarith only [ih, h.step hs ((n:ℝ) • x) x]
  obtain ⟨y,hy⟩ := hs
  have lower (n : ℕ) : n * ‖x‖ ≤ D (s + {0,(n:ℝ) • x}) := by
    have ne := insert_nonempty (0:E) {(n:ℝ) • x}
    have l := h.mono ((singleton_nonempty y).add ne)
      (Finset.add_subset_add (singleton_subset_iff.mpr hy) (Subset.refl _))
    rwa [add_comm, h.shift ne, h.pair, dist_zero_left, norm_smul, Real.norm_natCast] at l
  by_contra! hh
  have hb : 0 < ‖x‖ - b := by unfold b; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (D s / (‖x‖ - b))
  rw [div_lt_iff₀ hb] at hn
  linarith only [lower n, upper n, hn]

private lemma triangle (hs : s.Nonempty) (x y z : E) :
    D (s + {x,y,z}) = D s + meanWidth {x,y,z} := by
  let t : Finset E := {x,y,z}
  have ht : t.Nonempty := insert_nonempty ..
  have ht' : D (-t) ≤ meanWidth t := by
    rw [← meanWidth_neg t]
    unfold t
    rw [neg_insert, neg_insert, neg_singleton]
    exact h.triple ..
  apply le_antisymm
  · exact (h.add hs ht).trans (add_le_add_right (h.triple ..) _)
  have e : D (s + ({0,x-y} + {0,y-z} + {0,z-x})) ≤ D ((s + t) + -t) := by
    have a := insert_nonempty (0:E) {x-y}
    have b := insert_nonempty (0:E) {y-z}
    have c := insert_nonempty (0:E) {z-x}
    refine h.le (hs.add ((a.add b).add c)) ((hs.add ht).add ht.neg) fun u => ?_
    rw [suppFun_add hs ((a.add b).add c), suppFun_add (a.add b) c, suppFun_add a b,
      suppFun_add (hs.add ht) ht.neg, suppFun_add hs ht, ← suppFun_triple, add_assoc]
  have a := hs.add (insert_nonempty (0:E) {x-y})
  have b := a.add (insert_nonempty (0:E) {y-z})
  rw [← add_assoc, ← add_assoc, h.segment b, h.segment a, h.segment hs] at e
  unfold t at *
  rw [meanWidth_triple, dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht' ⊢
  linarith only [e,ht',h.add (hs.add ht) ht.neg]

omit h

private def Exact (D : Finset E → ℝ) (t : Finset E) : Prop :=
  t.Nonempty ∧ ∀ s : Finset E, s.Nonempty → D (s + t) = D s + meanWidth t

private lemma Exact.add (hs : Exact D s) (ht : Exact D t) : Exact D (s + t) :=
  ⟨hs.1.add ht.1, fun u hu => by
    rw [← add_assoc, ht.2 _ (hu.add hs.1), hs.2 _ hu, meanWidth_add hs.1 ht.1, add_assoc]⟩

private lemma exact_zero : Exact D {0} :=
  ⟨singleton_nonempty _, fun _ _ => by rw [meanWidth_singleton, singleton_zero, add_zero, add_zero]⟩

/-- Signed Minkowski sums of exact extrusions yield a vector
subspace in the support function space. -/
private def space (D : Finset E → ℝ) : Submodule ℝ C(Sphere E, ℝ) where
  carrier := {f | ∀ r : ℝ, ∃ s t, Exact D s ∧ Exact D t ∧ r • f = supC s - supC t}
  add_mem' := by
    intro f g hf hg r
    obtain ⟨s,t,hs,ht,hf⟩ := hf r
    obtain ⟨u,v,hu,hv,hg⟩ := hg r
    refine ⟨_, _, hs.add hu, ht.add hv, ?_⟩
    rw [smul_add, hf, hg, supC_add hs.1 hu.1, supC_add ht.1 hv.1, sub_add_sub_comm]
  smul_mem' := by
    intro a f h r
    rw [smul_smul]
    exact h _
  zero_mem' := fun _ => ⟨_, _, exact_zero, exact_zero, by rw [smul_zero, sub_self]⟩

include h

private lemma space_triangle (x y z : E) : supC {x,y,z} ∈ space D := by
  let t : Finset E := {x,y,z}
  have ex (r : ℝ) : Exact D (t.image (r • ·)) := by
    unfold t
    rw [image_insert, image_insert, image_singleton]
    exact ⟨insert_nonempty .., fun _ hs => h.triangle hs ..⟩
  have zc : supC ({0} : Finset E) = 0 := ContinuousMap.ext fun u => by
    change suppFun {0} (u : E) = 0
    simp
  intro r
  rcases le_total 0 r with hr|hr
  · exact ⟨_, _, ex r, exact_zero, by rw [zc, sub_zero, supC_smul t hr]⟩
  · exact ⟨_, _, exact_zero, ex (-r), by
      rw [zc, zero_sub, supC_smul t (neg_nonneg.mpr hr), neg_smul, neg_neg]⟩

private lemma exact_value (ht : Exact D t) : D t = meanWidth t := by
  have e := ht.2 _ (singleton_nonempty 0)
  rwa [h.single, zero_add, singleton_zero, zero_add] at e

private lemma compare (hs : s.Nonempty) (ht : t.Nonempty) {b : Finset E} (hb : b.Nonempty)
    (le : supC s ≤ supC t + supC b) :
    D s ≤ D t + D b ∧ meanWidth s ≤ meanWidth t + meanWidth b := by
  rw [← supC_add ht hb, sup_le_iff] at le
  exact ⟨(h.le hs (ht.add hb) le).trans (h.add ht hb),
    (meanWidth_le le).trans_eq (meanWidth_add ht hb)⟩

open Filter Topology in
public theorem eq (hs : s.Nonempty) : D s = meanWidth s := by
  obtain ⟨b,hb,hb'⟩ := exists_ball (E := E)
  have approx (ε : ℝ) (he : 0 < ε) :
      |D s - meanWidth s| ≤ ε * (D b + meanWidth b) := by
    obtain ⟨g,hg,ha⟩ := approx_triangle _ h.space_triangle (supC s) he
    obtain ⟨t,v,ht,hv,hg⟩ := hg 1
    rw [one_smul] at hg
    subst g
    let c := b.image (ε • ·)
    have hc : c.Nonempty := hb.image _
    have bound (u : Sphere E) :
        |supC (s+v) u - supC t u| ≤ supC c u := by
      rw [supC_add hs hv.1, ContinuousMap.add_apply, ← sub_sub_eq_add_sub]
      refine (ha u).trans ?_
      rw [supC_smul b he.le, ContinuousMap.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_right he.le (hb' u)
    have l := h.compare (hs.add hv.1) ht.1 hc
      (fun u => sub_le_iff_le_add'.mp (abs_le.mp (bound u)).2)
    have r := h.compare ht.1 (hs.add hv.1) hc (fun u =>
      sub_le_iff_le_add'.mp (abs_le.mp ((abs_sub_comm _ _).trans_le (bound u))).2)
    rw [h.exact_value ht, hv.2 _ hs, meanWidth_add hs hv.1] at l r
    unfold c at l r
    rw [h.scale hb he, meanWidth_image_smul b he.le] at l r
    rw [abs_le]
    constructor <;> linarith only [l.1,l.2,r.1,r.2]
  have it : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have le := ge_of_tendsto (b := |D s - meanWidth s|)
    (it.mul_const (D b + meanWidth b))
    (eventually_nhdsWithin_of_forall approx)
  simpa [sub_eq_zero] using le

end Homogeneous
end OAI.NumberTheory.Langlands.Tensor.Width
