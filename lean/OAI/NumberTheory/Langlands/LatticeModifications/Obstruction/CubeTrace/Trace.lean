module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace.TraceCube
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace.TraceLocal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrated trace estimate on lattice profiled energies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace

open Finset MeasureTheory
open scoped BigOperators

variable {ι L : Type*}

def value (r : L → ℝ) (f : (ι → ℝ) → L → ℝ) (x : ι → ℝ) (t : ℝ) :=
  ⨆ u, f x u - t * r u

def deficit (r : L → ℝ) (f : (ι → ℝ) → L → ℝ) (x : ι → ℝ) (t : ℝ) (u : L) :=
  value r f x t - (f x u - t * r u)

variable [Fintype ι] [DecidableEq ι] [Lattice L]

/-- Inputs for the trace bound. Raw units; rank range bounded by R.
Gradient budget in terms of rank differences plus deficits allows
gradients not bounded for subquotients of rank zero. -/
structure Good (r : L → ℝ) (f : (ι → ℝ) → L → ℝ)
    (z : ι → L → ℝ) (A δ R T : ℝ) : Prop where
  A_pos : 0 < A
  δ_pos : 0 < δ
  R_pos : 0 < R
  T_nn : 0 ≤ T
  r_mono : Monotone r
  r_bot : ∀ u, 0 ≤ r u
  r_top : ∀ u, r u ≤ R
  r_mod : ∀ u v, r (u ⊓ v) + r (u ⊔ v) = r u + r v
  f_bdd : ∀ x, InCube x → BddAbove (Set.range (f x))
  f_sup : ∀ x, InCube x → ∀ u v, f x u + f x v ≤ f x (u ⊓ v) + f x (u ⊔ v)
  shift : ∀ x, InCube x → ∀ i h, InCube (hop x i h) →
    ∀ u, f (hop x i h) u = f x u + h * z i u
  z_mod : ∀ i u v, z i (u ⊓ v) + z i (u ⊔ v) = z i u + z i v
  gradient : ∀ x, InCube x → ∀ t, |t| ≤ T + 1 → ∀ u v, u ≤ v →
    let d := deficit r f x t
    let b := A * (r v - r u + d u + d v)
    (∑ i, |z i v - z i u|) ≤ b ∧ ∀ i, |z i v - z i u| ≤ δ * b

namespace Good

variable [Nonempty L] {r : L → ℝ} {f : (ι → ℝ) → L → ℝ}
  {z : ι → L → ℝ} {A δ R T : ℝ} (g : Good r f z A δ R T)
  {x : ι → ℝ}

include g

lemma ok (hx : InCube x) (t : ℝ) : Deficit (deficit r f x t) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c,hc⟩ := g.f_bdd x hx
    have hb : BddAbove (Set.range fun u => f x u - t * r u) := by
      refine ⟨c + |t| * R, ?_⟩
      rintro _ ⟨u,rfl⟩
      dsimp only
      rw [sub_eq_add_neg, ← neg_mul]
      exact add_le_add (hc (Set.mem_range_self u)) (mul_le_mul (neg_le_abs t) (g.r_top u)
        (g.r_bot u) (abs_nonneg _))
    exact fun u => sub_nonneg.mpr (le_ciSup hb u)
  · intro ε hε
    by_contra! h
    have hbad : value r f x t ≤ value r f x t - ε := by
      refine ciSup_le (fun u => ?_)
      unfold deficit at h
      linarith only [h u]
    linarith only [hbad,hε]
  · intro u v
    unfold deficit
    linarith only [g.f_sup x hx u v, congrArg (t * ·) (g.r_mod u v)]

lemma diff (hx : InCube x) (s t : ℝ) :
    value r f x t - value r f x s ≤ |s - t| * R := by
  refine sub_le_iff_le_add.mpr (ciSup_le fun u => ?_)
  have he := (g.ok hx s).nonneg u
  unfold deficit at he
  linarith only [he, mul_le_mul (le_abs_self (s-t)) (g.r_top u) (g.r_bot u) (abs_nonneg _)]

lemma continuous (hx : InCube x) : Continuous (value r f x) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨R, g.R_pos.le⟩) ?_).continuous
  intro s t
  rw [Real.dist_eq, Real.dist_eq, mul_comm, abs_sub_comm (value r f x s)]
  refine abs_sub_le_iff.mpr ⟨g.diff hx s t, ?_⟩
  rw [abs_sub_comm s]
  exact g.diff hx t s


private lemma strip (hx : InCube x) (t s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/2) :
    Strip (deficit r f x t) (deficit r f x (t+s)) (deficit r f x (t-s)) r s
      (value r f x (t+s) - value r f x t) (value r f x (t-s) - value r f x t) :=
  ⟨g.ok hx _, g.ok hx _, g.ok hx _,
    fun _ => by unfold deficit; ring,
    fun _ => by unfold deficit; ring, g.r_mono, hs, hs'⟩

private lemma rays (hx : InCube x) {t s h : ℝ} (ht : |t| ≤ T)
    (hs : s = |h| * δ * A) (hs' : |s| ≤ 1/2)
    {S : Finset ι} (hm : ∀ i ∈ S, InCube (hop x i h)) :
    Rays (deficit r f x t) (deficit r f x (t+s)) (deficit r f x (t-s)) r s (|h| * A)
      (fun i u => h * z i u) S (fun i => value r f (hop x i h) t - value r f x t) := by
  have bound (t₀) (ht₀ : |t₀| ≤ T + 1) (i u v) (hu : u ≤ v) :
      |h * z i v - h * z i u| ≤
        s * (r v - r u + deficit r f x t₀ u + deficit r f x t₀ v) := by
    rw [← mul_sub, abs_mul, hs, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((g.gradient x hx t₀ ht₀ u v hu).2 i) (abs_nonneg _)
  have ht' : |t| ≤ T + 1 := by linarith
  refine ⟨?_, bound _ ((abs_add_le t s).trans (by linarith)),
    bound _ ((abs_sub t s).trans (by linarith)), bound _ ht', ?_, ?_⟩
  · intro i hi
    convert g.ok (hm i hi) t using 1
    ext u
    unfold deficit
    rw [g.shift x hx i h (hm i hi)]
    ring
  · intro i u v
    rw [← mul_add, ← mul_add, g.z_mod]
  · intro u v hu
    simp_rw [← mul_sub, abs_mul]
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((g.gradient x hx t ht' u v hu).1) (abs_nonneg _)

private lemma local_bound (hx : InCube x) {t s h : ℝ} (ht : |t| ≤ T)
    (hh : 0 < h) (hs : s = h * δ * A) (hs' : s ≤ 1/2) (hs'' : 64 * 4 ^ Fintype.card ι * s ≤ 1)
    {S : Finset ι} (hp : ∀ i ∈ S, InCube (hop x i h)) (hm : ∀ i ∈ S, InCube (hop x i (-h))) :
    let V := value r f
    s * ∑ i ∈ S, ((V (hop x i h) t - V x t) + (V (hop x i (-h)) t - V x t)) ≤
      4 * (h * A) * ((V x (t+2*s) - V x t) + (V x (t-2*s) - V x t)) := by
  have h0 : 0 < s := hs ▸ mul_pos (mul_pos hh g.δ_pos) g.A_pos
  have ha : |s| ≤ 1/2 := by rwa [abs_of_pos h0]
  have hy := g.rays hx ht (by rw [abs_of_pos hh]; exact hs) ha hp
  have hn := g.rays hx ht (by rw [abs_neg, abs_of_pos hh]; exact hs) ha hm
  rw [abs_of_pos hh] at hy
  simp only [abs_neg, abs_of_pos hh, neg_mul] at hn
  dsimp only
  refine (g.strip hx t s h0 hs').trace_le ?_ hs'' (mul_pos hh g.A_pos).le hy hn
  intro u v
  have hu := (g.ok hx (t+2*s)).nonneg u
  have hv := (g.ok hx (t-2*s)).nonneg v
  unfold deficit at hu hv ⊢
  linarith only [hu,hv]

omit g in
private lemma integ_dd {V : ℝ → ℝ} (hc : Continuous V)
    (hl : ∀ s t, V t - V s ≤ |s - t| * R)
    {a b h : ℝ} (hh : 0 ≤ h) :
    ∫ t in a..b, ((V (t+h) - V t) + (V (t-h) - V t)) ≤ 2 * h^2 * R := by
  let D := fun t => V (t+h) - V t
  have hc' : Continuous D := (hc.comp' (continuous_id'.add continuous_const)).sub hc
  have I (u v) : IntervalIntegrable D volume u v := hc'.intervalIntegrable u v
  have bd (u : ℝ) : |∫ t in u-h..u, D t| ≤ h * R * h := by
    have hx (t : ℝ) : ‖D t‖ ≤ h * R := by
      have hp := hl t (t+h)
      have hn := hl (t+h) t
      rw [abs_sub_comm t, add_sub_cancel_left, abs_of_nonneg hh] at hp
      rw [add_sub_cancel_left, abs_of_nonneg hh] at hn
      rw [Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨hp,hn⟩
    simpa [abs_of_nonneg hh] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := u-h) (b := u) (fun t _ => hx t)
  have e (t) : (V (t+h) - V t) + (V (t-h) - V t) = D t - D (t-h) := by
    unfold D; rw [sub_add_cancel]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (I _ _)
      ((show Continuous (fun t => D (t-h)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right]
  linarith only [intervalIntegral.integral_add_adjacent_intervals (I (a-h) a) (I a b),
    intervalIntegral.integral_add_adjacent_intervals (I (a-h) (b-h)) (I (b-h) b),
    (abs_le.mp (bd a)).1, (abs_le.mp (bd b)).2]


private lemma lap {s h : ℝ}
    (hh : 0 < h) (hs : s = h * δ * A) (hs' : s ≤ 1/2) (hs'' : 64 * 4 ^ Fintype.card ι * s ≤ 1) :
    LapBound (fun x => ∫ t in -T..T, value r f x t) h (32 * δ * A^2 * R * h^2) := by
  intro x hx S hS
  have h0 : 0 < s := hs ▸ mul_pos (mul_pos hh g.δ_pos) g.A_pos
  let V := value r f
  let D (i) (w : ℝ) := fun t => V (hop x i w) t - V x t
  let DD (i) := fun t => D i h t + D i (-h) t
  let W (t) := (V x (t+2*s) - V x t) + (V x (t-2*s) - V x t)
  have int (y) (hy : InCube y) : IntervalIntegrable (V y) volume (-T) T :=
    (g.continuous hy).intervalIntegrable ..
  have iD (i w) (hy : InCube (hop x i w)) : IntervalIntegrable (D i w) volume (-T) T :=
    (int _ hy).sub (int x hx)
  have iDD (i) (hi : i ∈ S) : IntervalIntegrable (DD i) volume (-T) T :=
    (iD _ _ (hS i hi).1).add (iD _ _ (hS i hi).2)
  have iW : IntervalIntegrable W volume (-T) T := by
    have : Continuous (V x) := g.continuous hx
    exact (show Continuous W by unfold W; fun_prop).intervalIntegrable ..
  have I := intervalIntegral.integral_mono_on
    (f := fun t => s * ∑ i ∈ S, DD i t)
    (g := fun t => 4 * (h*A) * W t)
    (show -T ≤ T by linarith only [g.T_nn])
    (by simpa only [Finset.sum_apply] using (IntervalIntegrable.sum _ iDD).const_mul s)
    (iW.const_mul _)
    (fun t ht => g.local_bound hx (abs_le.mpr ht) hh hs hs' hs''
      (fun _ hi => (hS _ hi).1) (fun _ hi => (hS _ hi).2))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum iDD] at I
  apply (mul_le_mul_iff_right₀ h0).mp
  apply le_trans (le_of_eq (congrArg _ (sum_congr rfl (fun i hi => ?_)))) (I.trans ?_)
  · have hW : (∫ t in -T..T, W t) ≤ 2 * (2*s)^2 * R :=
      integ_dd (g.continuous hx) (g.diff hx) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left hW
      (by have := g.A_pos; positivity))
    rw [hs]
    exact le_of_eq (by ring)
  · unfold DD
    rw [intervalIntegral.integral_add (iD _ _ (hS _ hi).1) (iD _ _ (hS _ hi).2)]
    unfold D
    rw [intervalIntegral.integral_sub (int _ (hS _ hi).1) (int _ hx),
      intervalIntegral.integral_sub (int _ (hS _ hi).2) (int _ hx)]


/-- Mean profit integral at corners is controlled by center.
No completeness or continuity needed on the lattice. -/
theorem trace_bound :
    (𝔼 ξ : ι → Bool, (∫ t in -T..T, value r f (corner ξ) t)) ≤
      (∫ t in -T..T, value r f 0 t) +
      64 * δ * A^2 * R * Real.log (1 + Fintype.card ι) := by
  have ha := g.A_pos
  have hd := g.δ_pos
  have hr := g.R_pos
  let q : ℝ := 64 * 4 ^ Fintype.card ι
  have hq : 2 ≤ q := by
    unfold q
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := Fintype.card ι)]
  obtain ⟨n,hn⟩ := exists_nat_gt (q * δ * A)
  have : 0 < q := by linarith
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  let s := 1 / (n:ℝ) * δ * A
  have h0 : 0 < s := by unfold s; positivity
  have hm : s * n = δ * A := by
    unfold s
    calc _ = (1 / (n:ℝ) * n) * δ * A := by ring
         _ = _ := by rw [div_mul_cancel₀ _ hn'.ne', one_mul]
  have hs : q * s ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hn').mp
    rw [mul_assoc, hm, ← mul_assoc, one_mul]
    exact hn.le
  have hs' : s ≤ 1/2 := by linarith only [mul_le_mul_of_nonneg_right hq h0.le, hs]
  rw [show 64 * δ * A^2 * R = 2 * (32 * δ * A^2 * R) by ring]
  exact LapBound.corner_le (n := n) (by exact_mod_cast hn') (by positivity)
    (g.lap (by positivity) rfl hs' hs)

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace
