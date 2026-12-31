module

public import OAI.NumberTheory.Langlands.LAG.Polar
public import OAI.NumberTheory.Langlands.LAG.CompactAPI
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Compact forms for star-stable affine subgroups

Instead of connected reductive Lie theory, we use a star-stable coordinate
embedding and polar paths (see also Detector). Conjugacy control is the
polar argument as in the manuscript; density via powers; conjugating other
compact subgroups in uses midpoint minimization of squared Frobenius norms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Set Topology
open Matrix hiding mul_inv_rev
variable {ι : Type} [Fintype ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Squared Frobenius norm. -/
private def energy (x : Mat) : ℝ := (trace (star x * x)).re

@[fun_prop] private lemma energy_continuous : Continuous (energy (ι := ι)) := by
  unfold energy
  fun_prop

private lemma energy_eq (x : Mat) : energy x = ∑ j, ∑ i, ‖x i j‖ ^ 2 := by
  simp [energy, trace, mul_apply, Complex.sq_norm, Complex.normSq_apply]

private lemma energy_nonneg (x : Mat) : 0 ≤ energy x := by
  rw [energy_eq]; positivity

private lemma energy_bound (x : Mat) (i j) : ‖x i j‖ ^ 2 ≤ energy x := by
  rw [energy_eq]
  refine (Finset.single_le_sum (f := fun i => ‖x i j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
  exact Finset.single_le_sum (f := fun j => ∑ i, ‖x i j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ j)

private lemma energy_zero (x : Mat) (h : energy x ≤ 0) : x = 0 := by
  ext i j : 2
  change x i j = 0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ((energy_bound x i j).trans h)
    (sq_nonneg _)))

private lemma energy_star (x : Mat) : energy (star x) = energy x := by
  rw [energy, star_star, trace_mul_comm]
  rfl

private lemma energy_proper (c : ℝ) : IsCompact {x : Mat | energy x ≤ c} := by
  let d := univ.pi (fun _ : ι => univ.pi fun _ : ι => Metric.closedBall (0 : ℂ) √c)
  have hd : IsCompact (d : Set Mat) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hd.of_isClosed_subset (isClosed_le energy_continuous continuous_const)
    (fun x hx i _ j _ => ?_)
  exact mem_closedBall_zero_iff.mpr
    (Real.le_sqrt_of_sq_le ((energy_bound x i j).trans hx))

variable [DecidableEq ι]

private lemma energy_mid {a h : Mat} (ha : star a = a) (hh : star h * h = a ^ 4) (x : Mat) :
    2 * energy (a * x) + energy (x - a ^ 2 * x) = energy x + energy (h * x) := by
  have e : star (h * x) * (h * x) = star x * a ^ 4 * x := by
    rw [star_mul, ← mul_assoc, mul_assoc _ _ h, hh]
  unfold energy
  rw [e]
  simp only [star_sub, star_mul, ha, sub_mul, mul_sub, trace_sub,
    Complex.sub_re, show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq, mul_assoc]
  ring

private def load (x : Matˣ) : ℝ := energy x.val + energy (x⁻¹).val

private lemma load_continuous : Continuous (load (ι := ι)) := by
  unfold load
  fun_prop

private lemma load_proper (c : ℝ) : IsCompact {x : Matˣ | load x ≤ c} := by
  let d : Set Mat := {x | energy x ≤ c}
  have hd := (energy_proper (ι := ι) c).prod
    ((energy_proper (ι := ι) c).image MulOpposite.continuous_op)
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage hd).of_isClosed_subset
    (isClosed_le load_continuous continuous_const) ?_
  intro x hx
  have h : energy x.val + energy (x⁻¹).val ≤ c := hx
  exact ⟨(le_add_of_nonneg_right (energy_nonneg _)).trans h,
    (show MulOpposite.op (x⁻¹).val ∈ MulOpposite.op '' d from
      ⟨_, (le_add_of_nonneg_left (energy_nonneg _)).trans h, rfl⟩)⟩

private def eCost (x : Matˣ) := energy x.val

private lemma eCost_mid {a h : Matˣ} (ha : star a = a) (hh : star h * h = a ^ 4)
    (x : Matˣ) :
    2 * eCost (a * x) + energy (x.val - (a ^ 2 * x).val) =
      eCost x + eCost (h * x) := by
  have ha' : star a.val = a.val := congrArg Units.val ha
  have hh' : star h.val * h.val = a.val ^ 4 :=
    (congrArg Units.val hh).trans (Units.val_pow_eq_pow_val ..)
  simpa only [eCost, Units.val_mul, Units.val_pow_eq_pow_val] using energy_mid ha' hh' x.val

private lemma load_pair (x : Matˣ) :
    load x = eCost x + eCost (star x⁻¹) :=
  congrArg (_ + ·) (energy_star (x⁻¹).val).symm

private lemma load_mid {a h : Matˣ} (ha : star a = a) (hh : star h * h = a ^ 4)
    (x : Matˣ) (he : load x + load (h * x) ≤ 2 * load (a * x)) :
    star h * h = 1 := by
  have h1 := eCost_mid ha hh x
  have ha' : star (star a⁻¹) = star a⁻¹ := by rw [star_star, star_inv, ha]
  have hh' : star (star h⁻¹) * star h⁻¹ = (star a⁻¹)^4 := by
    rw [star_star, star_inv, star_inv, ha, inv_pow, ← hh, mul_inv_rev]

  have h2 : 2 * eCost (star a⁻¹ * star x⁻¹) ≤ eCost (star x⁻¹) + eCost (star h⁻¹ * star x⁻¹) :=
    (le_add_of_nonneg_right (energy_nonneg _)).trans_eq
      (eCost_mid ha' hh' (star x⁻¹))
  simp only [load_pair, mul_inv_rev, star_mul] at he
  have err : energy (x.val - (a ^ 2 * x).val) ≤ 0 := by linarith
  have e : x = a ^ 2 * x := Units.ext (sub_eq_zero.mp (energy_zero _ err))
  have e' : a ^ 2 = 1 := mul_right_cancel (e.symm.trans (one_mul _).symm)
  rw [hh, show 4 = 2*2 from rfl, pow_mul, e', one_pow]

private lemma load_unitary {x : Matˣ} (h : star x * x = 1) : load x = load (1 : Matˣ) := by
  have k : x⁻¹ = star x := mul_right_cancel ((inv_mul_cancel x).trans h.symm)
  have m : star x.val * x.val = 1 := congrArg Units.val h
  rw [load, k, show (star x).val = star x.val from rfl, energy_star]
  simp [load, energy, m]

variable {G : Type} [Group G] (f : G →* (Matrix ι ι ℂ)ˣ)

/-- Unitary part in a matrix representation. -/
def unitaryPart : Subgroup G where
  carrier := {x | star (f x) * f x = 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change star (f _) * _ = 1
    rw [map_mul, star_mul, mul_assoc, ← mul_assoc _ (f x) _, hx, one_mul]
    exact hy
  inv_mem' {x} hx := by
    have k : (f x)⁻¹ = star (f x) := mul_right_cancel ((inv_mul_cancel _).trans (Eq.symm hx))
    change star (f _) * _ = 1
    rw [map_inv, k, star_star, ← k, mul_inv_cancel]

section Stability
variable {f} (zf : ZClosed ℂ (range f)) (sf : ∀ x : G, star (f x) ∈ range f)
include zf sf

private lemma polar_lift (x : G) :
    ∃ a u : G, star (f a) = f a ∧ (f a) ^ 4 = star (f x) * f x ∧
      u ∈ unitaryPart f ∧
      f u ∈ zClosure ℂ (range fun n : ℕ => (star (f x) * f x) ^ n) ∧
      f a ∈ zClosure ℂ (range fun n : ℕ => (f u) ^ n) := by
  obtain ⟨a, u, ha, e, hu, hzu, hza⟩ := polar_arc (f x)

  have lift {v b} (hv : v ∈ f.range)
      (hb : b ∈ zClosure ℂ (range fun n : ℕ => v ^ n)) : b ∈ range f :=
    zClosure_minimal (by rintro _ ⟨n,rfl⟩; exact f.range.pow_mem hv n) zf hb
  obtain ⟨u, rfl⟩ := lift (f.range.mul_mem (sf x) ⟨_,rfl⟩) hzu
  obtain ⟨a, rfl⟩ := lift ⟨_,rfl⟩ hza
  exact ⟨a, u, ha, e, hu, hzu, hza⟩

private lemma polar_parts (g : G) :
    ∃ a : G,
      g * (a ^ 2)⁻¹ ∈ unitaryPart f ∧
      f a ∈ zClosure ℂ (f '' unitaryPart f) ∧
      ∀ x ∈ unitaryPart f, g * x * g⁻¹ ∈ unitaryPart f → f a * f x = f x * f a := by
  obtain ⟨a, u, ha, e, hu, hzu, hza⟩ := polar_lift zf sf g
  refine ⟨a, ?_, ?_, ?_⟩
  · change star (f _) * _ = 1
    rw [map_mul, map_inv, map_pow, star_mul, star_inv, star_pow, ha, mul_assoc,
      ← mul_assoc _ (f g), ← e, show 4 = 2 + 2 from rfl, pow_add, mul_inv_cancel_right,
      inv_mul_cancel]
  · refine zClosure_mono ?_ hza
    rintro _ ⟨n,rfl⟩
    exact ⟨u ^ n, (unitaryPart f).pow_mem hu n, map_pow ..⟩
  · intro x hx hy

    let y := g * x * g⁻¹
    have t : f g * f x = f y * f g := by
      simp only [y, map_mul, map_inv, inv_mul_cancel_right]
    have t' := congrArg star t
    rw [star_mul, star_mul] at t'
    have h : Commute (star (f g) * f g) (f x) := by
      change star (f x) * f x = 1 at hx
      change star (f y) * f y = 1 at hy
      show _ * f x = f x * _
      apply mul_left_cancel (a := star (f x))
      rw [← mul_assoc _ (f x), hx, one_mul, mul_assoc _ (f g), t,
        ← mul_assoc, t', mul_assoc, ← mul_assoc _ (f y), hy, one_mul]
    have lift {v b} (hv : Commute v (f x))
        (hb : b ∈ zClosure ℂ (range fun n : ℕ => v ^ n)) : Commute b (f x) := by
      have closed : ZClosed ℂ {c | c * f x = f x * c} :=
        zClosed_eq (by fun_prop) (by fun_prop)
      refine zClosure_minimal ?_ closed hb
      rintro _ ⟨n,rfl⟩
      exact hv.pow_left n
    exact lift (lift h hzu) hza

/-- Minimize the maximum loading on a coset. If the maximizing value cannot be
improved at the polar midpoint, a group element is unitary in those coordinates. -/
private lemma polar_minimum [TopologicalSpace G] (hf : IsClosedEmbedding f)
    (L : Subgroup G) (hL : IsCompact (L : Set G)) :
    ∃ g, ∀ x ∈ L, g * x * g⁻¹ ∈ unitaryPart f := by
  let val (g u : G) := load (f g * f u)
  let F (g : G) := sSup (val g '' L)
  have c := hf.continuous
  have cont : Continuous F :=
    hL.continuous_sSup (load_continuous.comp ((c.comp continuous_fst).mul (c.comp continuous_snd)))
  have cp (g) : IsCompact (val g '' L) :=
    hL.image (load_continuous.comp (continuous_const.mul c))
  have le (g x) (hx : x ∈ L) : val g x ≤ F g :=
    le_csSup (cp g).bddAbove ⟨x,hx,rfl⟩
  have low (g) : load (f g) ≤ F g := by simpa [val] using le g 1 L.one_mem
  obtain ⟨g, -, hg⟩ := (hf.isCompact_preimage (load_proper (F 1))).exists_isMinOn
    ⟨1, low 1⟩ cont.continuousOn
  have hmin (z) : F g ≤ F z := by
    rcases le_total (F z) (F 1) with h|h
    · exact hg ((low z).trans h)
    · exact (hg (low 1)).trans h

  refine ⟨g, fun x hx => ?_⟩
  let r := g * x * g⁻¹
  obtain ⟨a, _, ha, e, -⟩ := polar_lift zf sf r
  obtain ⟨u, hu, max⟩ := (cp (a*g)).sSup_mem (Nonempty.image _ ⟨1,L.one_mem⟩)

  change star (f r) * f r = 1
  apply load_mid ha e.symm (f g * f u)
  have eL : f r * (f g * f u) = f g * f (x * u) := by
    rw [← mul_assoc, ← map_mul, show r * g = g * x by exact inv_mul_cancel_right ..,
      map_mul, map_mul, mul_assoc]
  rw [eL, ← mul_assoc, ← map_mul f a]
  change val g u + val g (x * u) ≤ 2 * val (a*g) u
  rw [max, two_mul]
  exact add_le_add ((le g _ hu).trans (hmin _)) ((le g _ (L.mul_mem hx hu)).trans (hmin _))

end Stability

theorem CoordEmbedding.compactForm
    [TopologicalSpace G] [Coord ℂ G] [RegularGroup ℂ G] [Affine ℂ G]
    [CompatibleTopology ℂ G] {f : G →* (Matrix ι ι ℂ)ˣ}
    (hf : CoordEmbedding ℂ f) (hs : ∀ g : G, star (f g) ∈ range f) :
    CompactForm (unitaryPart f) where
  isCompact := by
    have c := hf.isClosedEmbedding.continuous
    have closed : IsClosed (unitaryPart f : Set G) :=
      isClosed_eq (c.star.mul c) continuous_const
    have cp := (hf.isClosedEmbedding.isCompact_preimage (load_proper (load (ι := ι) 1)))
    refine cp.of_isClosed_subset
      closed (fun x hx => ?_)
    exact (load_unitary hx).le
  zDense := by
    rw [zDense_iff_forall_mem]
    intro g
    obtain ⟨a, hg, ha, -⟩ := polar_parts hf.zClosed_range hs g
    let Z := zClosureGroup ℂ (unitaryPart f)
    have h : a ∈ Z := by
      change _ ∈ zClosure ℂ _
      rw [hf.zClosure_eq]
      exact ha

    have v : _ ∈ Z := le_zClosureGroup hg
    exact (inv_mul_cancel_right g (a^2)) ▸ Z.mul_mem v (Z.pow_mem h 2)
  conjugates := polar_minimum hf.zClosed_range hs hf.isClosedEmbedding _
  controls g := by
    obtain ⟨a, hg, -, hc⟩ := polar_parts hf.zClosed_range hs g
    refine ⟨_, hg, fun x hx hy => ?_⟩
    have h : Commute a x :=
      hf.injective (by rw [map_mul, map_mul]; exact hc x hx hy)
    rw [mul_assoc g _ x, (h.pow_left 2).inv_left.eq, ← mul_assoc, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_right]

end OAI.NumberTheory.Langlands.LAG
