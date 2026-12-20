module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Pool
public import OAI.NumberTheory.RankCircuits.XL.Gal.Trace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

open scoped Matrix

lemma adjugate_eq {A : Type*} [CommRing A] (x : Mat A) :
    x.adjugate = x.trace • 1 - x := by
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

namespace MatRed

variable {X : Mat (QL p)} {A : Mat (ZMod p)}

lemma adjugate (h : MatRed X A) : MatRed X.adjugate A.adjugate := by
  rw [adjugate_eq, adjugate_eq]
  exact (MatRed.smul h.trace .one).sub h

protected lemma inv (h : MatRed X A) (hne : A.det ≠ 0) : MatRed X⁻¹ A⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact MatRed.smul (h.det.inv hne) h.adjugate

lemma det_one (h : MatRed X 1) : Reduces X.det 1 := by
  simpa only [Matrix.det_one] using h.det

lemma inv_one (h : MatRed X 1) : MatRed X⁻¹ 1 := by
  simpa using h.inv (by simp)

end MatRed

namespace MatIn

variable {R : Subalgebra ℤ_[p] (ι → QL p)} {X Y : ι → Mat (QL p)}

protected lemma sub (h : MatIn R X) (k : MatIn R Y) : MatIn R (fun i => X i - Y i) :=
  fun i j => R.sub_mem (h i j) (k i j)

protected lemma smul {x} (hx : x ∈ R) (h : MatIn R X) : MatIn R (fun i => x i • X i) :=
  fun i j => R.mul_mem hx (h i j)

lemma det (h : MatIn R X) : (fun i => (X i).det) ∈ R := by
  simp only [Matrix.det_fin_two]
  exact R.sub_mem (R.mul_mem (h 0 0) (h 1 1)) (R.mul_mem (h 0 1) (h 1 0))

lemma adjugate (h : MatIn R X) : MatIn R (fun i => (X i).adjugate) := by
  simp only [adjugate_eq]
  exact (MatIn.smul h.trace .one).sub h

protected lemma inv [Finite ι] (h : MatIn R X) (hn : ∀ i, ‖(X i).det‖ = 1) :
    MatIn R (fun i => (X i)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact .smul (inv_mem_sample h.det hn) h.adjugate

protected lemma sum {J : Type*} {s : Finset J} {x : J → ι → Mat (QL p)}
    (h : ∀ k ∈ s, MatIn R (x k)) : MatIn R (fun i => ∑ k ∈ s, x k i) := by
  intro i j
  convert R.sum_mem (fun k hk => h k hk i j) using 1
  funext a
  simp only [Matrix.sum_apply, Finset.sum_apply]

end MatIn

/-- Probe: one entry of the matrix for a group element. -/
structure Spot (G : Type) where
  g : G
  i : Fin 2
  j : Fin 2

def Spot.atMat {G A : Type} (s : Spot G) (D : G → Mat A) : A := D s.g s.i s.j

def Spot.see (s : Spot G) : (G → Mat (ZMod p)) →ₗ[ZMod p] ZMod p where
  toFun := s.atMat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Polish

open IsUltrametricDist

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Input: probes with right inverse to infinitesimal motion, and targets. -/
structure Kit (r : Resid χ) (J : Type) [DecidableEq J] where
  spot : J → Spot G
  target : J → ℤ_[p]
  residue (j) : PadicInt.toZMod (target j) = (spot j).atMat r.rho
  coeff : J → Mat (ZMod p)
  cut (i j) : (spot i).atMat (r.motion (coeff j)) = if j = i then 1 else 0

namespace Kit

variable (k : Kit r J)

def base (j : J) : Mat (QL p) :=
  (ink p).mapMatrix (matLift (k.coeff j))

omit [Fintype J] in
lemma base_red (j) : MatRed (k.base j) (k.coeff j) := by
  simpa only [base, matLift_red] using MatRed.ink_map (matLift (k.coeff j))

def spin (u : J → QL p) : Mat (QL p) :=
  1 + ∑ j, u j • k.base j

def changeRho (V : Lifting r) (u : J → QL p) (g : G) : Mat (QL p) :=
  k.spin u * V.rho g * (k.spin u)⁻¹

def step (V : Lifting r) (u : J → QL p) (j : J) : QL p :=
  u j + (ink p (k.target j) - (k.spot j).atMat (k.changeRho V u))

variable {u v : J → QL p}

lemma spin_red (hu : ∀ j, Reduces (u j) 0) : MatRed (k.spin u) 1 := by
  suffices h : MatRed (∑ j, u j • k.base j) 0 by
    simpa only [spin, add_zero] using MatRed.one.add h
  intro i j
  rw [Matrix.sum_apply]
  have each (a) : MatRed (u a • k.base a) 0 := by
    simpa only [zero_smul] using MatRed.smul (hu a) (k.base_red a)
  simpa using Reduces.sum (s := Finset.univ) (fun a _ => each a i j)

lemma spin_unit (hu : ∀ j, Reduces (u j) 0) : IsUnit (k.spin u).det :=
  isUnit_iff_ne_zero.mpr ((k.spin_red hu).det_one.ne one_ne_zero)

variable (V : Lifting r)

lemma change_red (hu : ∀ j, Reduces (u j) 0) (g) :
    MatRed (k.changeRho V u g) (r.rho g) := by
  have h := k.spin_red hu
  simpa only [changeRho, one_mul, mul_one] using (h.mul (V.reduction g)).mul h.inv_one

lemma step_red (hu : ∀ j, Reduces (u j) 0) (j) : Reduces (k.step V u j) 0 := by
  have hs : Reduces ((k.spot j).atMat (k.changeRho V u)) ((k.spot j).atMat r.rho) :=
    k.change_red V hu _ _ _
  simpa only [step, k.residue, sub_self, add_zero] using
    (hu j).add ((ink_reduces (k.target j)).sub hs)

/-- Exact divided differences of the step map use these coefficients. -/
def coefM (u v : J → QL p) (g : G) (j : J) : Mat (QL p) :=
  (k.base j * V.rho g - k.changeRho V u g * k.base j) * (k.spin v)⁻¹

lemma coef_red (hu : ∀ j, Reduces (u j) 0) (hv : ∀ j, Reduces (v j) 0) (g) (j) :
    MatRed (k.coefM V u v g j) (r.motion (k.coeff j) g) := by
  rw [Resid.motion_apply, ← mul_one (_ - _)]
  have h := k.base_red j
  exact ((h.mul (V.reduction g)).sub ((k.change_red V hu g).mul h)).mul
    (k.spin_red hv).inv_one

lemma slide (hu : ∀ j, Reduces (u j) 0) (g) :
    k.changeRho V u g * k.spin u = k.spin u * V.rho g := by
  rw [changeRho, mul_assoc, Matrix.nonsing_inv_mul _ (k.spin_unit hu), mul_one]

lemma change_diff (hu : ∀ j, Reduces (u j) 0) (hv : ∀ j, Reduces (v j) 0) (g) :
    k.changeRho V u g - k.changeRho V v g =
      ∑ j, (u j - v j) • k.coefM V u v g j := by
  let d := k.spin u - k.spin v
  have hd : d = ∑ j, (u j - v j) • k.base j := by
    simp only [d, spin, add_sub_add_left_eq_sub, sub_smul, Finset.sum_sub_distrib]
  calc
    _ = (d * V.rho g - k.changeRho V u g * d) * (k.spin v)⁻¹ := by
      dsimp only [d]
      rw [sub_mul (k.spin u), mul_sub, slide _ _ hu,
        sub_sub_sub_cancel_left, sub_mul, mul_assoc,
        Matrix.mul_nonsing_inv _ (k.spin_unit hv), mul_one]
      rfl
    _ = _ := by
      rw [hd, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
      rfl

lemma step_close (hu : ∀ j, Reduces (u j) 0) (hv : ∀ j, Reduces (v j) 0)
    {s : ℝ} (hs : 0 < s) (h : ∀ j, ‖u j - v j‖ ≤ s) (i) :
    ‖k.step V u i - k.step V v i‖ < s := by
  let t := k.spot i
  let c (j) := k.coefM V u v t.g j t.i t.j
  have small (j) : ‖(if j = i then 1 else 0) - c j‖ < 1 := by
    have rj : Reduces (c j) (if j = i then 1 else 0) := by
      rw [← k.cut i j]
      exact k.coef_red V hu hv t.g j t.i t.j
    refine Reduces.close ?_ rj
    split
    · exact .one
    · exact .zero
  have diff :
      t.atMat (k.changeRho V u) - t.atMat (k.changeRho V v) =
        ∑ j, (u j - v j) * c j := by
    change (k.changeRho V u t.g - k.changeRho V v t.g) t.i t.j = _
    rw [change_diff _ _ hu hv, Matrix.sum_apply]
    rfl
  have e : k.step V u i - k.step V v i =
      ∑ j, (u j - v j) * ((if j = i then 1 else 0) - c j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← diff]
    have hit : (∑ j, (u j - v j) * (if j = i then 1 else 0)) = u i - v i := by simp
    rw [hit, step, step]
    dsimp only [t]
    abel
  rw [e]
  obtain ⟨j, _, le⟩ := exists_norm_finsetSum_le_of_nonempty ⟨i,Finset.mem_univ i⟩
    (fun j => (u j - v j) * ((if j = i then 1 else 0) - c j))
  refine le.trans_lt ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_right hs (small j))

private lemma fixed {X : Type*} [MetricSpace X] (s : Set X)
    (hc : IsCompact s) (hn : s.Nonempty)
    (f : X → X) (hm : Set.MapsTo f s s)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃ x ∈ s, x = f x := by
  have hl : LipschitzOnWith 1 f s := by
    refine .of_dist_le_mul fun x hx y hy => ?_
    rw [NNReal.coe_one, one_mul]
    by_cases he : x = y
    · simp [he]
    exact (h x hx y hy he).le
  have cd : ContinuousOn (fun x => dist x (f x)) s :=
    continuous_dist.comp_continuousOn (continuous_id.continuousOn.prodMk hl.continuousOn)
  obtain ⟨x, hx, he⟩ := hc.exists_isMinOn hn cd
  exact ⟨x, hx, of_not_not fun ne => (h _ hx _ (hm hx) ne).not_ge (he (hm hx))⟩

def Solution (u : J → QL p) : Prop := (∀ j, Reduces (u j) 0) ∧ u = k.step V u

lemma unique (hu : k.Solution V u) (hv : k.Solution V v) : u = v := by
  by_contra ne
  have pos := dist_pos.mpr ne
  apply lt_irrefl (dist u v)
  nth_rw 1 [hu.2, hv.2]
  rw [dist_pi_lt_iff pos]
  intro i
  rw [dist_eq_norm]
  exact k.step_close V hu.1 hv.1 pos (fun j => by rw [← dist_eq_norm]; exact dist_le_pi_dist ..) i

lemma exact_target (hu : k.Solution V u) (i) :
    (k.spot i).atMat (k.changeRho V u) = ink p (k.target i) := by
  have h := congrFun hu.2 i
  rw [step, eq_comm, add_eq_left, sub_eq_zero] at h
  exact h.symm

lemma spin_in {R : Subalgebra ℤ_[p] (ι → QL p)}
    (s : ι → J → QL p) (hs : ∀ j, (fun i => s i j) ∈ R) :
    MatIn R (fun i => k.spin (s i)) := by
  unfold spin
  exact MatIn.one.add (MatIn.sum fun j _ => MatIn.smul (hs j) (MatIn.ink_map _ _))

lemma step_in [Finite ι] (z : ι → Lifting r) (s : ι → J → QL p)
    (hs : ∀ j, (fun i => s i j) ∈ pool z)
    (hr : ∀ i j, Reduces (s i j) 0) (j) :
    (fun i => k.step (z i) (s i) j) ∈ pool z := by
  have h := k.spin_in s hs
  have hb := h.inv (fun i => ((k.spin_red (hr i)).det_one).norm_eq one_ne_zero)
  have hc := (h.mul (pool_in z (k.spot j).g)).mul hb
  exact (pool z).add_mem (hs j) ((pool z).sub_mem (sample_ink _ _) (hc (k.spot j).i (k.spot j).j))

variable [ContinuousMul G] [CompactSpace G] [BaireSpace G]

lemma sample_solution [Finite ι] (z : ι → Lifting r) :
    ∃ s : ι → J → QL p, (∀ i, k.Solution (z i) (s i)) ∧
      ∀ j, (fun i => s i j) ∈ pool z := by
  cases nonempty_fintype ι
  let P : Set (ι → QL p) := {x | x ∈ pool z ∧ ∀ i, Reduces (x i) 0}
  have hc : IsCompact P := by
    have he : P = (pool z : Set (ι → QL p)) ∩ Metric.ball 0 1 :=
      Set.ext fun _ => and_congr_right fun _ => by
        simp only [reduces_zero, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    rw [he]
    exact (pool_compact z).inter_right (isClosed_ball _ _)
  let S : Set (J → ι → QL p) := {x | ∀ j, x j ∈ P}
  have hs : IsCompact S := isCompact_pi_infinite fun _ => hc
  have hn : S.Nonempty := ⟨0, fun _ => ⟨(pool z).zero_mem, fun _ => .zero⟩⟩
  let f (x : J → ι → QL p) j i := k.step (z i) (fun a => x a i) j
  have hm : Set.MapsTo f S S := fun x hx j =>
    ⟨k.step_in z (fun i a => x a i) (fun a => (hx a).1) (fun i a => (hx a).2 i) j,
      fun i => k.step_red (z i) (u := fun a => x a i) (fun a => (hx a).2 i) j⟩
  have close : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist (f x) (f y) < dist x y := by
    intro x hx y hy ne
    have pos := dist_pos.mpr ne
    refine (dist_pi_lt_iff pos).mpr fun j => (dist_pi_lt_iff pos).mpr fun i => ?_
    rw [dist_eq_norm]
    refine k.step_close (z i) (fun a => (hx a).2 i) (fun a => (hy a).2 i) pos (fun a => ?_) j
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist (x a) (y a) i).trans (dist_le_pi_dist ..)
  obtain ⟨x, hx, e⟩ := fixed S hs hn f hm close
  exact ⟨fun i j => x j i, fun i =>
    ⟨fun j => (hx j).2 i, funext fun j => congrFun (congrFun e j) i⟩,
    fun j => (hx j).1⟩

lemma solution : ∃ u, k.Solution V u := by
  obtain ⟨s, hs, _⟩ := k.sample_solution (fun _ : Unit => V)
  exact ⟨_, hs ()⟩

lemma gauge :
    ∃ b : Gauge r, ∀ V j, (k.spot j).atMat (b.slice V).rho = ink p (k.target j) := by
  choose u hu using k.solution
  refine ⟨{ spin := fun V => k.spin (u V)
            back := fun V => (k.spin (u V))⁻¹
            spin_back := fun V => Matrix.mul_nonsing_inv _ (k.spin_unit (hu V).1)
            back_spin := fun V => Matrix.nonsing_inv_mul _ (k.spin_unit (hu V).1)
            spin_reduction := fun V => k.spin_red (hu V).1
            back_reduction := fun V => (k.spin_red (hu V).1).inv_one
            generate := ?_ }, fun V => k.exact_target V (hu V)⟩
  intro ι _ R z hz
  obtain ⟨s, hs, he⟩ := k.sample_solution z
  have eq : s = fun i => u (z i) := funext fun i => k.unique _ (hs i) (hu _)
  rw [eq] at he
  have h := k.spin_in (fun i => u (z i)) (fun j => pool_le.mpr hz (he j))
  exact ⟨h, h.inv (fun i => ((k.spin_red (hu _).1).det_one).norm_eq one_ne_zero)⟩

end Kit
end Polish


/-- Fix a gauge by entry constraints. If infinitesimal changes of basis hit all the
chosen entries independently, prescribe any values with the correct residues. -/
theorem gauge_selector [ContinuousMul G] [CompactSpace G] [BaireSpace G]
    (r : Resid χ) {J : Type} [Finite J] (s : J → Spot G) (t : J → ℤ_[p])
    (ht : ∀ j, PadicInt.toZMod (t j) = (s j).atMat r.rho)
    (h : Function.Surjective fun x j => (s j).atMat (r.motion x)) :
    ∃ b : Gauge r, ∀ V j, (s j).atMat (b.slice V).rho = ink p (t j) := by
  classical
  cases nonempty_fintype J
  choose c hc using fun j => h (fun i => if j = i then 1 else 0)
  exact Polish.Kit.gauge ⟨s, t, ht, c, fun i j => congrFun (hc j) i⟩

end OAI.NumberTheory.RankCircuits.XL.Gal
