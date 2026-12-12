module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric

/-!
# More tests passing through stabilization; retraction to a complete source

Besides equality on two gates, inequalities between one gate
and a join of three gates (including shifts) survive stabilization
provided they were valid with all spectators.

We also develop a useful canonical approximation device: the CAT projection
to the pure locus (for complete source). This is a simple way of getting
continuous families of approximations, with strip, volume, and other
constraints obeyed *exactly*.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable

open ShiftedLattice CAT
universe u v

variable {R : Type u} [GateSystem R] [Coherent R]
variable (X : R → Type v) [Wires X]
variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
variable [∀ A, Space (X A)] [∀ A, Priced (X A)] [LatticeAction X] [Stabilize.{u,v}]

variable {X} {A B : R}

theorem shift_run_le_sup3
    (d e f g : A ⇝ B) (s t u v : ℝ)
    (h : ∀ (C : R) (x : X (A ◇ C)),
      shift (run (d ⨷ idG) x) s ≤
        shift (run (e ⨷ idG) x) t ⊔ shift (run (f ⨷ idG) x) u ⊔ shift (run (g ⨷ idG) x) v)
    (y : Stable X A) :
    shift (run d y) s ≤ shift (run e y) t ⊔ shift (run f y) u ⊔ shift (run g y) v := by
  apply gap_le_zero.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨C,c,x,hx⟩ := dense y (show 0 < ε / 4 by positivity)
  have hall (k : A ⇝ B) (r : ℝ) :
      dist (shift (run k y) r ⊠ pure c)
        (pure (shift (run (k ⨷ idG) x) r)) ≤ ε / 4 := by
    have hk : run k y ⊠ pure c = run (k ⨷ idG) (y ⊠ pure c) := by simp
    rw [LatticeAction.shift_pack, pure_shift, hk, pure_run, dist_shift, dist_run]
    exact hx.le
  have hgap := gap_eq_zero.mpr (pure_le.mpr (h C x))
  rw [← LatticeAction.gap_pack_right _ _ (pure c), LatticeAction.sup_pack, LatticeAction.sup_pack]
  suffices ∀ a b z w : Stable X (B ◇ C), gap z w = 0 →
      dist a z + dist b w ≤ ε → gap a b ≤ ε by
    refine this _ _ _ _ hgap ?_
    rw [pure_sup, pure_sup]
    calc
      _ ≤ ε / 4 + (ε / 4 + ε / 4 + ε / 4) :=
        add_le_add (hall ..) ((ShiftedLattice.dist_sup_le ..).trans
          (add_le_add ((ShiftedLattice.dist_sup_le ..).trans (add_le_add (hall ..) (hall ..))) (hall ..)))
      _ = _ := by ring
  intro a b z w hgw hd
  have he := (dist_gap_le a b z w).trans hd
  rwa [hgw, Real.dist_eq, sub_zero, abs_of_nonneg (gap_nonneg ..)] at he

theorem dense_totallyBounded {s : Set (Stable X A)}
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B), ∀ y ∈ s, ∃ x : X (A ◇ B), dist (y ⊠ pure b) (pure x) < ε := by
  obtain ⟨t, ht, hc⟩ := Metric.totallyBounded_iff.mp hs _ (half_pos hε)
  obtain ⟨B, b, hb⟩ := dense_finset ht.toFinset (half_pos hε)
  refine ⟨B, b, fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hc hy)
  obtain ⟨x,hx⟩ := hb z (ht.mem_toFinset.mpr hz)
  refine ⟨x, (dist_triangle _ (z ⊠ pure b) _).trans_lt ?_⟩
  rw [dist_pack_right]
  exact (add_lt_add (Metric.mem_ball.mp hyz) hx).trans_eq (add_halves _)

variable [∀ A, CompleteSpace (X A)] [∀ A, Nonempty (X A)]

private theorem retract_ex (y : Stable X A) :
    ∃ x : X A, Projects (Set.range pure) y (pure x) := by
  have hp := (Geoconvex.range_iso isometry_pure).projects
    ((completeSpace_iff_isComplete_range isometry_pure.isUniformInducing).mp inferInstance)
    (Set.range_nonempty _) y
  obtain ⟨x,hx⟩ := hp.mem
  exact ⟨x, hx.symm ▸ hp⟩

def retract (y : Stable X A) : X A :=
  (retract_ex y).choose

theorem projects_retract (y : Stable X A) :
    Projects (Set.range pure) y (pure (retract y)) :=
  (retract_ex y).choose_spec

theorem eq_retract {y : Stable X A} {x : X A}
    (h : dist y (pure x) ≤ dist y (pure (retract y))) : x = retract y :=
  pure_inj.mp ((projects_retract y).unique (Set.mem_range_self _) h)

theorem dist_pure_retract_le (y : Stable X A) (x : X A) :
    dist y (pure (retract y)) ≤ dist y (pure x) :=
  (projects_retract y).dist_le (Set.mem_range_self _)

@[simp] theorem retract_pure (x : X A) : retract (pure x) = x := by
  symm
  apply eq_retract
  rw [dist_self]
  exact dist_nonneg

theorem dist_retract_le (y z : Stable X A) :
    dist (retract y) (retract z) ≤ dist y z := by
  rw [← dist_pure]
  exact (projects_retract y).contract (projects_retract z)

@[fun_prop] theorem continuous_retract :
    Continuous (retract : Stable X A → X A) :=
  (show LipschitzWith 1 _ from LipschitzWith.of_dist_le_mul fun y z => by
    rw [NNReal.coe_one, one_mul]; exact dist_retract_le ..).continuous

theorem dense_retract {s : Set (Stable X A)}
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B), ∀ y ∈ s,
      dist (y ⊠ pure b) (pure (retract (y ⊠ pure b))) < ε := by
  obtain ⟨B,b,h⟩ := dense_totallyBounded hs hε
  refine ⟨B,b,fun y hy => ?_⟩
  obtain ⟨x,hx⟩ := h y hy
  exact (dist_pure_retract_le _ x).trans_lt hx

theorem retract_run (g : A ⇝ B) (y : Stable X A) :
    retract (run g y) = run g (retract y) := by
  symm
  apply eq_retract
  rw [pure_run, dist_run]
  calc
    _ ≤ _ := dist_pure_retract_le y (run (invG g) (retract (run g y)))
    _ = _ := by rw [pure_run, ← dist_run g y, run_inv']

theorem retract_shift (y : Stable X A) (s : ℝ) :
    retract (shift y s) = shift (retract y) s := by
  symm
  apply eq_retract
  rw [pure_shift, dist_shift]
  calc
    _ ≤ _ := dist_pure_retract_le y (shift (retract (shift y s)) (-s))
    _ = _ := by rw [pure_shift, ← dist_shift y _ s, neg_shift_cancel]

theorem monotone_retract : Monotone (retract : Stable X A → X A) := by
  intro y z h
  rw [← sup_eq_right]
  apply eq_retract
  apply le_of_sq_le_sq _ dist_nonneg
  have he := dist_sup_inf_le y z (pure (retract y)) (pure (retract z))
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h, ← pure_sup, ← pure_inf] at he
  have hm := pow_le_pow_left₀ dist_nonneg
    (dist_pure_retract_le y (retract y ⊓ retract z)) 2
  exact le_of_add_le_add_right ((add_le_add_right hm _).trans (he.trans_eq (add_comm ..)))

@[simp] theorem vol_retract (y : Stable X A) : vol (retract y) = vol y := by
  have h := pow_le_pow_left₀ dist_nonneg
    (dist_pure_retract_le y (shift (retract y) (vol y - vol (retract y)))) 2
  rw [pure_shift, dist_comm y (shift ..), dist_shift_sq, vol_pure, dist_comm y] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linear_combination h) (sq_nonneg _)))

theorem gap_retract_le (y z : Stable X A) :
    gap (retract y) (retract z) ≤ gap y z := by
  have h : vol (retract y ⊔ retract z) ≤ vol (retract (y ⊔ z)) :=
    vol_mono (sup_le (monotone_retract le_sup_left) (monotone_retract le_sup_right))
  rw [vol_retract] at h
  rw [gap, gap, vol_retract]
  gcongr

theorem call_retract_le (y z : Stable X A) (s : ℝ) :
    call (retract y) (retract z) s ≤ call y z s := by
  rw [call, ← retract_shift]
  exact gap_retract_le ..

theorem strip_retract {y z : Stable X A} {s : ℝ} (h : Strip y z s) :
    Strip (retract y) (retract z) s := by
  rw [Strip, ← retract_shift, ← retract_shift]
  exact ⟨monotone_retract h.1, monotone_retract h.2⟩

end OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable
