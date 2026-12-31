module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Outline

/-!
# Narrow cones
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open Crystal Filter Set
open scoped Topology
set_option autoImplicit false

variable {ι : Type*} [Fintype ι]
  {K : Set (ι → ℝ)} {z : ι → ℝ} {g h : ℝ}

lemma foot {z : ι → ℝ} (pos : ∀ i, 0 < z i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m < z i :=
  (((eventually_all (ι := ι)).mpr
    (fun i => eventually_mem_set.mpr (Iio_mem_nhds (pos i)) |>.filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ _ from nhdsWithin_le_nhds))).and self_mem_nhdsWithin).exists.imp
      (fun _ a => And.symm a)

def narrow (K : Set (ι → ℝ)) (r : ℝ) :=
  {z ∈ K | ∃ m > 0, (∀ i, m < z i) ∧ ∀ i, z i < r*m}

lemma get_narrow (k : GoodCone K) (hz : z ∈ K) : ∃ r > 0, z ∈ narrow K r := by
  obtain ⟨m, mp, hm⟩ := foot (k.pos hz)
  obtain ⟨r, rp, hr⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_all.mpr fun i => eventually_gt_atTop (z i/m))).exists
  exact ⟨r, rp, hz, m, mp, hm, fun i => (div_lt_iff₀ mp).mp (hr i)⟩

lemma narrow_cone (k : GoodCone K) (r : ℝ) : GoodCone (narrow K r) where
  pos hz := k.pos hz.1
  isOpen := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz, m, mp, a, b⟩
    filter_upwards [k.isOpen.mem_nhds hz, eventually_all.mpr (fun i =>
      ((continuous_apply i).tendsto z).eventually
        (eventually_mem_set.mpr (Ioo_mem_nhds (a i) (b i))))] with y hy e
    exact ⟨hy, m, mp, fun i => (e i).1, fun i => (e i).2⟩
  convex := by
    rintro x ⟨hx, m, mp, u, v⟩ y ⟨hy, n, np, d, f⟩ a b ha hb e
    have lt {w x y z : ℝ} (p : w < x) (q : y < z) : a*w+b*y < a*x+b*z := by
      rcases ha.eq_or_lt with rfl|p'
      · simpa [show b = 1 by linarith] using q
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left p p')
        (mul_le_mul_of_nonneg_left q.le hb)
    exact ⟨k.convex hx hy ha hb e, a*m+b*n, by simpa using lt mp np,
      fun i => lt (u i) (d i), fun i => (lt (v i) (f i)).trans_eq (by ring)⟩
  smul_mem := by
    rintro a z ha ⟨hz, m, mp, u, v⟩
    exact ⟨k.smul_mem ha hz, a*m, mul_pos ha mp,
      fun i => mul_lt_mul_of_pos_left (u i) ha,
      fun i => (mul_lt_mul_of_pos_left (v i) ha).trans_eq (mul_left_comm ..)⟩

lemma tiny_rise (k : GoodCone K) (hz : z ∈ K) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), CanRise K z η := by
  classical
  have follow (f : ℝ → ι → ℝ) (e : f 0 = z) (h : Continuous f) :
      ∀ᶠ η in 𝓝[>] (0 : ℝ), f η ∈ K :=
    h.continuousAt.continuousWithinAt.eventually
      (eventually_mem_set.mpr (k.isOpen.mem_nhds (e.symm ▸ hz)))
  have one (i) := follow (fun η => rise z η i) (by simp [rise])
    (by
      refine continuous_const.add (continuous_pi ?_)
      intro j
      by_cases h : j = i <;> simp [h] <;> fun_prop)
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr one,
    follow (dip z) (by unfold dip; ext; simp) (by unfold dip; fun_prop),
    follow (fun η => z + fun _ => η) (by ext; simp) (by fun_prop)] with η e a b c
  exact ⟨e, hz, a, b, c⟩

omit [Fintype ι] in
lemma narrow_add_one {r : ℝ} (plus : ∀ z ∈ K, z + 1 ∈ K) :
    ∀ z ∈ narrow K r, z + 1 ∈ narrow K r := by
  rintro z ⟨hz, m, mp, u, v⟩
  exact ⟨plus _ hz, _, add_pos mp one_pos, fun i => add_lt_add_left (u i) 1, fun i => by
    rw [mul_add, mul_one]
    exact add_lt_add (v i) ((lt_mul_iff_one_lt_left mp).mp ((u i).trans (v i)))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
