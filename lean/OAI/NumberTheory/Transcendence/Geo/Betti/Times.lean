module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Test
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Topology

/-!
# Simplex time coordinates

Descending times (tail sums of barycentric coordinates), so vertices
`0, (1,0,...), (1,1,0,...), ...`. Used for Stokes integration.
-/

@[expose] public section
noncomputable section

open Set
namespace OAI.NumberTheory.Transcendence.Betti
variable {n m : ℕ}

/-- Ordered simplex in time coordinates. -/
def ordered (n : ℕ) : Set (Fin n → ℝ) :=
  {t | Antitone t ∧ ∀ i, t i ∈ Set.Icc 0 1}

/-- Time coordinates of a point in the simplex. -/
def times (x : simplex n) (i : Fin n) : ℝ :=
  ∑ j : Fin (n+1) with i.castSucc < j, x.val j

@[simp] lemma times_vertex (j : Fin (n+1)) (i : Fin n) :
    times (vertex j) i = if i.castSucc < j then 1 else 0 := by
  simp [times, vertex, Pi.single_apply]

@[fun_prop] lemma continuous_times : Continuous (times (n := n)) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ =>
    (continuous_apply _).comp continuous_subtype_val

lemma times_mem (x : simplex n) : times x ∈ ordered n := by
  constructor
  · intro i j hij
    unfold times
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => x.property.1 _)
    intro k; simp only [Finset.mem_filter]
    rintro ⟨hk,hjk⟩
    exact ⟨hk, lt_of_le_of_lt (show i.castSucc ≤ j.castSucc from hij) hjk⟩
  intro i
  unfold times
  refine ⟨Finset.sum_nonneg (fun _ _ => x.property.1 _), ?_⟩
  rw [← x.property.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun _ _ _ => x.property.1 _)

/-- Upper endpoint of allowable insertions at `i`. -/
def hi (t : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons 1 t

/-- Lower endpoint of allowable insertions at `i`. -/
def lo (t : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.snoc t 0

variable (t : Fin n → ℝ)

@[simp] lemma hi_zero : hi t 0 = 1 := Fin.cons_zero ..
@[simp] lemma hi_succ (i : Fin n) : hi t i.succ = t i := Fin.cons_succ ..
@[simp] lemma lo_last : lo t (Fin.last n) = 0 := Fin.snoc_last ..
@[simp] lemma lo_cast (i : Fin n) : lo t i.castSucc = t i := Fin.snoc_castSucc ..

variable {d : WithTop ℕ∞}

@[fun_prop] lemma contDiff_hi : ContDiff ℝ d (hi (n := n)) := by
  rw [contDiff_pi]
  intro i
  cases i using Fin.cases <;> simp <;> fun_prop

@[fun_prop] lemma contDiff_lo : ContDiff ℝ d (lo (n := n)) := by
  rw [contDiff_pi]
  intro i
  cases i using Fin.lastCases <;> simp <;> fun_prop

/-- Barycentric coordinates on time space. -/
def bary : Fin (n+1) → ℝ := hi t - lo t

@[fun_prop] lemma contDiff_bary : ContDiff ℝ d (bary (n := n)) :=
  contDiff_hi.sub contDiff_lo

private lemma splitSum (a : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (∑ j with i ≤ j, a j) = a i + ∑ j with i < j, a j := by
  rw [show Finset.univ.filter (i ≤ ·) = insert i (Finset.univ.filter (i < ·))
    by ext j; simp; omega,
    Finset.sum_insert (by simp)]

lemma lo_times (x : simplex n) (i) : lo (times x) i = ∑ j with i < j, x.val j := by
  cases i using Fin.lastCases
  · simp [show ∀ j : Fin (n+1), ¬ Fin.last n < j from fun j => not_lt.mpr (Fin.le_last _)]
  · rw [lo_cast]; rfl

lemma hi_times (x : simplex n) (i) : hi (times x) i = ∑ j with i ≤ j, x.val j := by
  cases i using Fin.cases
  · simp [x.property.2]
  · rw [hi_succ]
    refine Finset.sum_congr ?_ (by simp)
    rfl

@[simp] lemma bary_times (x : simplex n) : bary (times x) = x.val := by
  funext i
  rw [bary, Pi.sub_apply, hi_times, lo_times, splitSum, add_sub_cancel_right]

lemma times_injective : Function.Injective (times (n := n)) := by
  intro x y h
  exact Subtype.ext (by rw [← bary_times, h, bary_times])

lemma sum_bary_ge (i : Fin (n+1)) : (∑ j with i ≤ j, bary t j) = hi t i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [bary]
    · intro j h ne
      exact (ne (le_antisymm (Fin.le_last _) (Finset.mem_filter.mp h).2)).elim
    · simp
  | cast i ih =>
    rw [splitSum]
    have e : (∑ j with i.castSucc < j, bary t j) = t i := ih.trans (hi_succ ..)
    rw [e, bary, Pi.sub_apply, lo_cast, sub_add_cancel]

lemma sum_bary_gt (i : Fin (n+1)) : (∑ j with i < j, bary t j) = lo t i :=
  add_left_cancel ((splitSum _ _).symm.trans ((sum_bary_ge ..).trans
    (sub_add_cancel _ _).symm))

@[simp] lemma sum_bary : ∑ i, bary t i = 1 := by simpa using sum_bary_ge t 0

variable {t}

lemma lo_le_hi (ht : t ∈ ordered n) (i) : lo t i ≤ hi t i := by
  have hip (j) (k : Fin n) (hk : k.castSucc = j) : t k ≤ hi t j := by
    cases j using Fin.cases with
    | zero => rw [hi_zero]; exact (ht.2 k).2
    | succ l =>
      rw [hi_succ]
      apply ht.1
      replace hk : k.val = l.val + 1 := congrArg Fin.val hk
      omega
  cases i using Fin.lastCases with
  | last =>
    rw [lo_last]
    generalize Fin.last n = i
    cases i using Fin.cases
    · rw [hi_zero]; exact zero_le_one
    · rw [hi_succ]; exact (ht.2 _).1
  | cast j => rw [lo_cast]; exact hip _ _ rfl

lemma ordered_bary (ht : t ∈ ordered n) :
    bary t ∈ barycentricSimplex _ :=
  ⟨fun i => sub_nonneg.mpr (lo_le_hi ht i), sum_bary _⟩

lemma times_bary (ht : bary t ∈ barycentricSimplex _) : times ⟨bary t, ht⟩ = t := by
  funext i
  exact (sum_bary_gt t i.castSucc).trans (lo_cast ..)

lemma ordered_iff : t ∈ ordered n ↔ ∀ i, 0 ≤ bary t i :=
  ⟨fun ht => (ordered_bary ht).1, fun h =>
    (times_bary ⟨h, sum_bary _⟩) ▸ times_mem ⟨bary t, h, sum_bary _⟩⟩

lemma range_times : Set.range times = ordered n :=
  Subset.antisymm (range_subset_iff.mpr times_mem)
    (fun _ ht => ⟨_, times_bary (ordered_bary ht)⟩)

/-- The time-coordinate homeomorphism. -/
def timesHomeo (n : ℕ) : simplex n ≃ₜ ↥(ordered n) where
  toFun x := ⟨times x, times_mem _⟩
  invFun t := ⟨bary t.val, ordered_bary t.property⟩
  left_inv x := Subtype.ext (bary_times x)
  right_inv _ := Subtype.ext (times_bary _)
  continuous_toFun := continuous_times.subtype_mk _
  continuous_invFun := ((contDiff_bary (d := 0)).continuous.comp
    continuous_subtype_val).subtype_mk _

@[simp] lemma timesHomeo_val (x : simplex n) : (timesHomeo n x).val = times x := rfl
@[simp] lemma timesHomeo_symm_val (t : ordered n) :
    ((timesHomeo n).symm t).val = bary t.val := rfl
@[simp] lemma times_timesHomeo_symm (t : ordered n) :
    times ((timesHomeo n).symm t) = t.val := times_bary _

lemma isCompact_ordered (n : ℕ) : IsCompact (ordered n) :=
  range_times ▸ isCompact_range continuous_times

lemma isClosed_ordered (n : ℕ) : IsClosed (ordered n) := (isCompact_ordered _).isClosed

lemma convex_ordered (n : ℕ) : Convex ℝ (ordered n) := by
  intro t ht u hu a b ha hb hab
  constructor
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (ht.1 hij) ha) (mul_le_mul_of_nonneg_left (hu.1 hij) hb)
  · intro i
    exact convex_Icc _ _ (ht.2 i) (hu.2 i) ha hb hab

open scoped Topology in
lemma interior_ordered_of_pos (h : ∀ i, 0 < bary t i) : t ∈ interior (ordered n) := by
  rw [mem_interior_iff_mem_nhds]
  have hpos : ∀ᶠ u in 𝓝 t, ∀ i, 0 < bary u i := Filter.eventually_all.mpr fun i =>
    ((continuous_apply i).comp (contDiff_bary (d := 0)).continuous).continuousAt.eventually
      (lt_mem_nhds (h i))
  exact hpos.mono (fun _ hu => ordered_iff.mpr (fun i => (hu i).le))

lemma interior_ordered_nonempty (n : ℕ) : (interior (ordered n)).Nonempty := by
  refine ⟨times BarycentricSimplex.barycenter, interior_ordered_of_pos (fun i => ?_)⟩
  rw [bary_times]
  change 0 < (BarycentricSimplex.barycenter : simplex n) i
  rw [BarycentricSimplex.barycenter_apply]
  positivity

lemma closure_interior_ordered (n : ℕ) : closure (interior (ordered n)) = ordered n :=
  ((convex_ordered n).closure_interior_eq_closure_of_nonempty_interior
    (interior_ordered_nonempty n)).trans (isClosed_ordered n).closure_eq

/-! ### Affine maps in times -/

/-- Extension of `blend` in time coordinates. -/
def blendTM (v : Fin (n+1) → simplex m) (t : Fin n → ℝ) : Fin m → ℝ :=
  ∑ j, bary t j • times (v j)

@[fun_prop] lemma contDiff_blendTM (v : Fin (n+1) → simplex m) :
    ContDiff ℝ d (blendTM v) := by unfold blendTM; fun_prop

lemma times_blend (v : Fin (n+1) → simplex m) (x : simplex n) :
    times (blend v x) = blendTM v (times x) := by
  unfold blendTM; rw [bary_times]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, times, blend_coord, Finset.mul_sum]
  exact Finset.sum_comm

lemma blendTM_mem (v : Fin (n+1) → simplex m) (ht : t ∈ ordered n) :
    blendTM v t ∈ ordered m := by
  rw [← range_times] at ht
  obtain ⟨x, rfl⟩ := ht
  rw [← times_blend]
  exact times_mem _

/-- Extension of face in time coordinates. -/
def faceTM (j : Fin (n+2)) : (Fin n → ℝ) → Fin (n+1) → ℝ :=
  blendTM (fun i => vertex (j.succAbove i))

@[fun_prop] lemma contDiff_faceTM (j : Fin (n+2)) : ContDiff ℝ d (faceTM j) :=
  contDiff_blendTM _

lemma times_face (j : Fin (n+2)) (x : simplex n) :
    times (face j x) = faceTM j (times x) := by
  rw [face, simplexMap_eq_blend, times_blend]; rfl

lemma faceTM_mem (j : Fin (n+2)) (ht : t ∈ ordered n) :
    faceTM j t ∈ ordered (n+1) := blendTM_mem _ ht

variable (t)

lemma faceTM_coord (j : Fin (n+2)) (k) :
    faceTM j t k = if k.castSucc < j then lo t k else hi t k := by
  simp only [faceTM, blendTM, Finset.sum_apply, Pi.smul_apply, times_vertex, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [← sum_bary_ge, ← sum_bary_gt]
  split
  all_goals
    refine Finset.sum_congr ?_ (by simp)
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAbove]
    erw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases ha : a.castSucc < j
    · have e : (if a.castSucc < j then a.castSucc else a.succ) = a.castSucc := ite_eq_left ha
      rw [e]
      simp only [Fin.lt_def, Fin.val_castSucc] at * <;> omega
    · have e : (if a.castSucc < j then a.castSucc else a.succ) = a.succ := ite_eq_right ha
      rw [e]
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega

lemma faceTM_castSucc (i : Fin (n+1)) :
    faceTM i.castSucc t = i.insertNth (hi t i) t := by
  funext k; rw [faceTM_coord]
  cases k using Fin.succAboveCases i
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    unfold Fin.succAbove
    split
    · rw [ite_eq_left (by simpa), lo_cast]
    · rw [ite_eq_right (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega), hi_succ]

lemma faceTM_succ (i : Fin (n+1)) :
    faceTM i.succ t = i.insertNth (lo t i) t := by
  funext k; rw [faceTM_coord]
  cases k using Fin.succAboveCases i
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    unfold Fin.succAbove
    split
    · rw [ite_eq_left (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega), lo_cast]
    · rw [ite_eq_right (by simp; omega), hi_succ]

lemma insertNth_mem_ordered (i : Fin (n+1)) (x : ℝ) :
    i.insertNth x t ∈ ordered (n+1) ↔
      t ∈ ordered n ∧ x ∈ Icc (lo t i) (hi t i) := by
  constructor
  · intro h
    have hx := h.2 i
    rw [Fin.insertNth_apply_same] at hx
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro j k le
      simpa using h.1 ((Fin.strictMono_succAbove i).monotone le)
    · intro j
      simpa using h.2 (i.succAbove j)
    · cases i using Fin.lastCases with
      | last => rw [lo_last]; exact hx.1
      | cast i =>
        rw [lo_cast]
        simpa only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using
          h.1 (show i.castSucc ≤ i.castSucc.succAbove i by simp [Fin.succAbove]; exact Nat.le_succ _)
    · cases i using Fin.cases with
      | zero => rw [hi_zero]; exact hx.2
      | succ i =>
        rw [hi_succ]
        simpa only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using
          h.1 (show i.succ.succAbove i ≤ i.succ by simp [Fin.succAbove]; exact Nat.le_succ _)
  · rintro ⟨ht,hx⟩
    rw [← segment_eq_Icc (lo_le_hi ht i)] at hx
    obtain ⟨a,b,ha,hb,h,rfl⟩ := hx
    have q := convex_ordered _ (faceTM_mem i.succ ht) (faceTM_mem i.castSucc ht) ha hb h
    rw [faceTM_succ, faceTM_castSucc] at q
    convert q using 1
    funext j
    cases j using Fin.succAboveCases i <;> simp [← add_mul,h]

lemma times_one (x : simplex 1) : times x 0 = x.val 1 := by
  simp [times, Finset.sum_filter, Fin.sum_univ_two]

/-- Time-coordinate extension of `clock`. -/
def clockTM (b : Fin (n+1) → Fin 2) : (Fin n → ℝ) → ℝ :=
  fun t => ∑ j with b j = 1, bary t j

@[fun_prop] lemma contDiff_clockTM (b : Fin (n+1) → Fin 2) :
    ContDiff ℝ d (clockTM b) := by unfold clockTM; fun_prop

@[simp] lemma clockTM_times (b : Fin (n+1) → Fin 2) (x : simplex n) :
    clockTM b (times x) = (clock b x : ℝ) := by
  rw [clock_real, clockTM, bary_times]

end OAI.NumberTheory.Transcendence.Betti
