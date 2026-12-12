module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface
import Mathlib.Analysis.Convex.Measure

/-!
# The model triangle

Barycentric coordinates `wt`. Edges, sides, signed indices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

variable {j k : Fin 3} {z w : ℂ} {t : ℝ}

lemma trichotomy3 (j k : Fin 3) : k = j ∨ k = j + 1 ∨ k = j + 2 := by
  revert j k
  decide

lemma sum3 {A} [AddCommMonoid A] (j : Fin 3) (f : Fin 3 → A) :
    ∑ k, f k = f j + f (j+1) + f (j+2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft j), Fin.sum_univ_three]
  simp

def wt (z : ℂ) : Fin 3 → ℝ
  | 0 => 1 - (z.re + z.im)
  | 1 => z.re
  | 2 => z.im

lemma mem_patch : z ∈ patch ↔ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1 := Iff.rfl

lemma mem_patch_iff : z ∈ patch ↔ ∀ j, 0 ≤ wt z j := by
  rw [mem_patch, Fin.forall_fin_succ]
  simp only [wt, sub_nonneg]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  rw [and_comm (a := z.re + z.im ≤ _), ← and_assoc (a := 0 ≤ z.re)]
  rfl

lemma wt_nonneg (hz : z ∈ patch) (j) : 0 ≤ wt z j := mem_patch_iff.mp hz j

lemma wt_sum (z) : ∑ j, wt z j = 1 := by
  rw [Fin.sum_univ_three]
  simp [wt]
  ring

lemma wt_add (z) (j : Fin 3) : wt z j + wt z (j+1) + wt z (j+2) = 1 :=
  (sum3 j _).symm.trans (wt_sum z)

lemma wt_le_one (hz : z ∈ patch) (j) : wt z j ≤ 1 := by
  linarith [wt_nonneg hz (j+1), wt_nonneg hz (j+2), wt_add z j]

lemma wt_combo (z w : ℂ) (a b : ℝ) (h : a + b = 1) (j) :
    wt (a • z + b • w) j = a * wt z j + b * wt w j := by
  fin_cases j <;> simp [wt]
  linear_combination -h

lemma wt_injective : Function.Injective wt :=
  fun _ _ h => Complex.ext (congrFun h 1) (congrFun h 2)

lemma eq_of_wt (j) (h : wt z j = wt w j) (h' : wt z (j+1) = wt w (j+1)) : z = w := by
  refine wt_injective (funext fun k => ?_)
  rcases trichotomy3 j k with rfl|rfl|rfl
  · exact h
  · exact h'
  · linarith [wt_add z j, wt_add w j]

lemma convex_patch : Convex ℝ patch := by
  intro z hz w hw a b ha hb h
  rw [mem_patch_iff]
  intro j
  rw [wt_combo z w a b h]
  exact add_nonneg (mul_nonneg ha (wt_nonneg hz j)) (mul_nonneg hb (wt_nonneg hw j))

lemma isClosed_patch : IsClosed patch :=
  (isClosed_le continuous_const Complex.continuous_re).inter <|
    (isClosed_le continuous_const Complex.continuous_im).inter <|
      isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const

lemma norm_le_one (hz : z ∈ patch) : ‖z‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hz.1, abs_of_nonneg hz.2.1]
  exact hz.2.2

lemma dist_le_two (hz : z ∈ patch) (hw : w ∈ patch) : dist z w ≤ 2 := by
  rw [dist_eq_norm]
  exact (norm_sub_le ..).trans (by linarith [norm_le_one hz, norm_le_one hw])

lemma isCompact_patch : IsCompact patch :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_patch fun _ h =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact norm_le_one h)

lemma measurableSet_patch : MeasurableSet patch := isClosed_patch.measurableSet

lemma wt_dist_le (z w : ℂ) (j) : dist (wt z j) (wt w j) ≤ 2 * dist z w := by
  rw [Real.dist_eq, dist_eq_norm]
  have h := abs_le.mp (Complex.abs_re_le_norm (z-w))
  have h' := abs_le.mp (Complex.abs_im_le_norm (z-w))
  simp only [Complex.sub_re, Complex.sub_im] at h h'
  fin_cases j <;> rw [abs_le] <;> simp [wt] <;> constructor <;> linarith

lemma dist_wt_le (z w : ℂ) : dist (wt z) (wt w) ≤ 2 * dist z w :=
  (dist_pi_le_iff (by positivity)).mpr (wt_dist_le z w)

lemma lipschitz_wt : LipschitzWith 2 wt :=
  LipschitzWith.of_dist_le_mul fun _ _ => by simpa using dist_wt_le _ _

lemma lipschitz_wt_apply (j) : LipschitzWith 2 (fun z => wt z j) :=
  LipschitzWith.of_dist_le_mul fun z w => by simpa using wt_dist_le z w j

lemma continuous_wt (j) : Continuous (fun z => wt z j) :=
  (lipschitz_wt_apply j).continuous

lemma mem_interior_patch :
    z ∈ interior patch ↔ 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1 := by
  let f := Complex.reCLM + Complex.imCLM
  have ho : IsOpenMap f :=
    f.isOpenMap fun x => ⟨x, by simp [f]⟩
  change z ∈ interior
    (Complex.re ⁻¹' Ici 0 ∩ (Complex.im ⁻¹' Ici 0 ∩ f ⁻¹' Iic 1)) ↔ _
  rw [interior_inter, interior_inter,
    ← Complex.isOpenMap_re.preimage_interior_eq_interior_preimage Complex.continuous_re,
    ← Complex.isOpenMap_im.preimage_interior_eq_interior_preimage Complex.continuous_im,
    ← ho.preimage_interior_eq_interior_preimage f.continuous,
    interior_Ici, interior_Iic]
  rfl

lemma mem_interior_patch_iff : z ∈ interior patch ↔ ∀ j, 0 < wt z j := by
  rw [mem_interior_patch, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, wt, sub_pos,
    and_comm (a := z.re + z.im < _), ← and_assoc (a := 0 < z.re)]
  rfl

def core : ℂ := ⟨1/3, 1/3⟩

lemma wt_core (j) : wt core j = 1/3 := by
  fin_cases j <;> norm_num [core, wt]

lemma closedBall_core : Metric.closedBall core (1/8) ⊆ interior patch := by
  intro z hz
  rw [mem_interior_patch_iff]
  intro j
  have h := wt_dist_le z core j
  rw [wt_core, Real.dist_eq, abs_le] at h
  linarith [Metric.mem_closedBall.mp hz]

lemma core_mem_interior : core ∈ interior patch :=
  closedBall_core (Metric.mem_closedBall_self (by norm_num))

lemma core_mem : core ∈ patch := interior_subset core_mem_interior

lemma interior_patch_nonempty : (interior patch).Nonempty :=
  ⟨core, core_mem_interior⟩

lemma uniqueDiffOn_patch : UniqueDiffOn ℝ patch :=
  uniqueDiffOn_convex convex_patch interior_patch_nonempty

lemma closure_interior_patch : closure (interior patch) = patch :=
  (convex_patch.closure_interior_eq_closure_of_nonempty_interior interior_patch_nonempty).trans
    isClosed_patch.closure_eq

section
open MeasureTheory

lemma null_frontier_patch : volume (frontier patch) = 0 := convex_patch.addHaar_frontier _

lemma interior_ae_patch : interior patch =ᵐ[volume] patch :=
  interior_ae_eq_of_null_frontier null_frontier_patch

lemma volume_patch_pos : 0 < volume patch :=
  (isOpen_interior.measure_pos _ interior_patch_nonempty).trans_le (measure_mono interior_subset)

lemma volumeReal_patch_pos : 0 < volume.real patch :=
  ENNReal.toReal_pos volume_patch_pos.ne' isCompact_patch.measure_lt_top.ne
end

/-! ## Corners and edges -/

@[simp] lemma wt_corner (j k) : wt (corner j) k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> simp [wt, corner]

lemma corner_injective : Function.Injective corner := by
  intro j k h
  by_contra hj
  have := congrArg (fun z => wt z k) h
  simp [hj] at this

lemma corner_mem (j) : corner j ∈ patch := by
  rw [mem_patch_iff]
  intro k
  rw [wt_corner]; split <;> simp

lemma zero_mem_patch : (0 : ℂ) ∈ patch := corner_mem 0

lemma eq_corner_iff (hz : z ∈ patch) : z = corner j ↔ wt z j = 1 := by
  refine ⟨fun h => by simp [h], fun h => eq_of_wt j (by simpa) ?_⟩
  simp
  linarith [wt_nonneg hz (j+1), wt_nonneg hz (j+2), wt_add z j]

lemma sum_wt_smul_corner (z) : ∑ j, wt z j • corner j = z := by
  apply Complex.ext <;> simp [Fin.sum_univ_three, wt, corner]

lemma wt_edge (j k) (t) :
    wt (edge j t) k = (if k = j then 1 - t else 0) + (if k = j+1 then t else 0) := by
  rw [edge, wt_combo _ _ _ _ (by ring)]
  simp [eq_comm, mul_ite]

lemma wt_edge_first (j t) : wt (edge j t) j = 1 - t := by simp [wt_edge]

lemma wt_edge_second (j t) : wt (edge j t) (j+1) = t := by simp [wt_edge]

lemma wt_edge_third (j t) : wt (edge j t) (j+2) = 0 := by
  have h : (2 : Fin 3) ≠ 0 := by decide
  have h' : (2 : Fin 3) ≠ 1 := by decide
  simp [wt_edge, h, h']

lemma eq_edge (h : wt z (j+2) = 0) : z = edge j (wt z (j+1)) :=
  eq_of_wt j (by rw [wt_edge_first]; linarith [wt_add z j]) (wt_edge_second ..).symm

lemma wt_mem (hz : z ∈ patch) (j) : wt z j ∈ Icc (0:ℝ) 1 :=
  ⟨wt_nonneg hz _, wt_le_one hz _⟩

lemma exists_eq_edge_iff (hz : z ∈ patch) :
    (∃ t ∈ Icc (0:ℝ) 1, z = edge j t) ↔ wt z (j+2) = 0 := by
  constructor
  · rintro ⟨_, _, rfl⟩; exact wt_edge_third ..
  · exact fun h => ⟨_, wt_mem hz _, eq_edge h⟩

lemma edge_injective (j) : Function.Injective (edge j) := by
  intro s t h
  rw [← wt_edge_second j s, ← wt_edge_second j t, h]

@[simp] lemma edge_zero (j) : edge j 0 = corner j := by simp [edge]

@[simp] lemma edge_one (j) : edge j 1 = corner (j+1) := by simp [edge]

lemma continuous_edge (j) : Continuous (edge j) := by unfold edge; fun_prop

lemma edge_mem (j) (ht : t ∈ Icc (0:ℝ) 1) : edge j t ∈ patch :=
  convex_patch (corner_mem _) (corner_mem _) (sub_nonneg.mpr ht.2) ht.1 (by ring)

lemma edge_notMem_interior (j t) : edge j t ∉ interior patch :=
  fun h => (mem_interior_patch_iff.mp h _).ne' (wt_edge_third ..)

lemma exists_edge (hz : z ∈ patch) (hz' : z ∉ interior patch) :
    ∃ j, ∃ t ∈ Icc (0:ℝ) 1, z = edge j t := by
  simp only [mem_interior_patch_iff, not_forall, not_lt] at hz'
  obtain ⟨k,h⟩ := hz'
  refine ⟨k-2, (exists_eq_edge_iff hz).mpr ?_⟩
  rw [sub_add_cancel]
  exact h.antisymm (wt_nonneg hz _)

lemma wt_edge_zero_iff (ht : t ∈ Ioo (0:ℝ) 1) : wt (edge j t) k = 0 ↔ k = j+2 := by
  refine ⟨fun h => ?_, by rintro rfl; exact wt_edge_third ..⟩
  rcases trichotomy3 j k with rfl|rfl|rfl
  · rw [wt_edge_first] at h
    linarith [ht.2]
  · rw [wt_edge_second] at h
    linarith [ht.1]
  · rfl

lemma one_sub_mem (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

lemma one_sub_mem_Ioo (ht : t ∈ Ioo (0:ℝ) 1) : 1 - t ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

/-! ## Oriented sides -/

namespace Mesh
variable {ι : Type} (M : Mesh ι) {e f : Edge ι}

def start (e : Edge ι) : Fin 3 := if M.neg e.1 then e.2+1 else e.2

def finish (e : Edge ι) : Fin 3 := if M.neg e.1 then e.2 else e.2+1

def ends (e : Edge ι) : Equiv.Perm (Fin 3) :=
  (if M.neg e.1 then Equiv.swap 0 1 else Equiv.refl _).trans (Equiv.addLeft e.2)

@[simp] lemma ends_zero (e) : M.ends e 0 = M.start e := by
  cases h : M.neg e.1 <;> simp [ends, start, h]
@[simp] lemma ends_one (e) : M.ends e 1 = M.finish e := by
  cases h : M.neg e.1 <;> simp [ends, finish, h]
@[simp] lemma ends_two (e) : M.ends e 2 = e.2+2 := by
  have h' : Equiv.swap (0:Fin 3) 1 2 = 2 := by decide
  cases h : M.neg e.1 <;> simp [ends, h, h']

lemma ends_cases (e j) : j = M.start e ∨ j = M.finish e ∨ j = e.2+2 := by
  unfold start finish
  split
  · rw [or_left_comm]
    apply trichotomy3
  · apply trichotomy3

lemma start_ne_finish (e) : M.start e ≠ M.finish e := by
  simpa using (M.ends e).injective.ne (show (0:Fin 3) ≠ 1 by decide)

lemma side_eq (e t) :
    M.side e t = (1-t) • corner (M.start e) + t • corner (M.finish e) := by
  unfold side start finish
  split
  · rw [edge, sub_sub_cancel, add_comm]
  · rfl

@[simp] lemma side_zero (e) : M.side e 0 = corner (M.start e) := by simp [side_eq]

@[simp] lemma side_one (e) : M.side e 1 = corner (M.finish e) := by simp [side_eq]

lemma continuous_side (e) : Continuous (M.side e) := by
  simp only [funext (M.side_eq e)]
  fun_prop

lemma side_mem (e) (ht : t ∈ Icc (0:ℝ) 1) : M.side e t ∈ patch := by
  apply edge_mem
  split
  · exact one_sub_mem ht
  · exact ht

lemma side_notMem_interior (e t) : M.side e t ∉ interior patch := edge_notMem_interior _ _

lemma wt_side_start (e t) : wt (M.side e t) (M.start e) = 1-t := by
  unfold side start
  split
  · exact wt_edge_second ..
  · exact wt_edge_first ..

lemma wt_side_finish (e t) : wt (M.side e t) (M.finish e) = t := by
  unfold side finish
  split
  · rw [wt_edge_first, sub_sub_cancel]
  · exact wt_edge_second ..

lemma wt_side_third (e t) : wt (M.side e t) (e.2+2) = 0 := wt_edge_third ..

lemma eq_side (h : wt z (e.2+2) = 0) : z = M.side e (wt z (M.finish e)) := by
  unfold side finish
  split
  · rw [show 1 - wt z e.2 = wt z (e.2+1) by linarith [wt_add z e.2]]
    exact eq_edge h
  · exact eq_edge h

lemma exists_side (i : ι) (hz : z ∈ patch) (hz' : z ∉ interior patch) :
    ∃ j, ∃ t ∈ Icc (0:ℝ) 1, z = M.side (i,j) t := by
  obtain ⟨j,_,_,rfl⟩ := exists_edge hz hz'
  exact ⟨j, _, wt_mem hz _, M.eq_side (wt_edge_third ..)⟩

lemma side_injective (e) : Function.Injective (M.side e) := by
  intro s t h
  rw [← M.wt_side_finish e s, ← M.wt_side_finish e t, h]

lemma wt_side_zero_iff (ht : t ∈ Ioo (0:ℝ) 1) : wt (M.side e t) j = 0 ↔ j = e.2+2 := by
  apply wt_edge_zero_iff
  split
  · exact one_sub_mem_Ioo ht
  · exact ht

lemma side_inj (ht : t ∈ Ioo (0:ℝ) 1) {t'} (h₁ : e.1 = f.1) (h : M.side e t = M.side f t') :
    e = f ∧ t = t' := by
  have hz : wt (M.side e t) (f.2+2) = 0 := h.symm ▸ M.wt_side_third ..
  have ef : e = f := Prod.ext h₁ (add_right_cancel ((M.wt_side_zero_iff ht).mp hz)).symm
  subst f
  exact ⟨rfl, M.side_injective _ h⟩

lemma corner_eq_side (h : corner j = M.side e t) :
    (t = 0 ∧ j = M.start e) ∨ (t = 1 ∧ j = M.finish e) := by
  have hf := M.wt_side_finish e t
  rw [← h, wt_corner] at hf
  split at hf <;> subst t <;> simp_all [corner_injective.eq_iff]

lemma rev_side (e t) : M.rev.side e t = M.side e (1 - t) := by
  cases h : M.neg e.1 <;> simp [rev, side, h]

end Mesh

/-! ## The equivalence relation -/

namespace Mesh
variable {ι : Type} (M : Mesh ι) {e : Edge ι} {a b c : ι × ℂ} {X : Type*}

@[simp] lemma twin_twin (e) : M.twin (M.twin e) = e := M.invol e

@[simp] lemma twin_mem : M.twin e ∈ M.rim ↔ e ∈ M.rim := by
  constructor
  · intro h
    rwa [← M.twin_twin e, M.fixed h]
  · intro h
    rwa [M.fixed h]

variable {M}

lemma Closed.notMem (h : M.Closed) (e) : e ∉ M.rim := by
  unfold Closed at h
  simp [h]

lemma Stitch.symm (h : M.Stitch a b) : M.Stitch b a := by
  cases h with
  | @side e he t ht =>
    simpa using Stitch.side (M.twin_mem.not.mpr he) (one_sub_mem ht)

instance : Std.Symm M.Stitch := ⟨fun _ _ => Stitch.symm⟩

lemma Stitch.rel (h : M.Stitch a b) : M.Rel a b := Relation.EqvGen.rel _ _ h

lemma Rel.side (he : e ∉ M.rim) (ht : t ∈ Icc (0:ℝ) 1) :
    M.Rel (e.1,M.side e t) ((M.twin e).1,M.side (M.twin e) (1-t)) :=
  (Stitch.side he ht).rel

lemma Rel.refl (a) : M.Rel a a := Relation.EqvGen.refl _

lemma Rel.symm (h : M.Rel a b) : M.Rel b a := Relation.EqvGen.symm _ _ h

lemma Rel.trans (h : M.Rel a b) (h' : M.Rel b c) : M.Rel a c :=
  Relation.EqvGen.trans _ _ _ h h'

lemma rel_iff_chain : M.Rel a b ↔ Relation.ReflTransGen M.Stitch a b := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact .single h
    | refl => exact .refl
    | symm _ _ _ ih => exact Std.Symm.symm _ _ ih
    | trans _ _ _ _ _ h h' => exact h.trans h'
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans h.rel

lemma Rel.chain (h : M.Rel a b) : Relation.ReflTransGen M.Stitch a b := rel_iff_chain.mp h

lemma Rel.mem (h : M.Rel a b) (ha : a.2 ∈ patch) : b.2 ∈ patch := by
  rw [rel_iff_chain] at h
  induction h with
  | refl => exact ha
  | tail _ h =>
    cases h.symm with
    | side _ ht => exact M.side_mem _ ht

lemma Fits.rel {f : ι → ℂ → X} (hf : M.Fits f) (h : M.Rel a b) : f a.1 a.2 = f b.1 b.2 := by
  rw [rel_iff_chain] at h
  induction h with
  | refl => rfl
  | tail _ h ih =>
    refine ih.trans ?_
    cases h with
    | side he ht => exact hf he _ ht

lemma Rel.eq_of_mem_interior (h : M.Rel a b) (ha : a.2 ∈ interior patch) : a = b := by
  rw [rel_iff_chain] at h
  induction h with
  | refl => rfl
  | tail _ h ih =>
    subst_vars
    cases h
    exact (M.side_notMem_interior _ _ ha).elim

lemma Stitch.eq_side (h : M.Stitch (e.1,M.side e t) b) (ht : t ∈ Ioo (0:ℝ) 1) :
    e ∉ M.rim ∧ b = ((M.twin e).1,M.side (M.twin e) (1-t)) := by
  generalize hx : (e.1,M.side e t) = x at h
  cases h with
  | side he _ =>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hx
    obtain ⟨rfl,rfl⟩ := M.side_inj ht h₁ h₂
    exact ⟨he, rfl⟩

lemma Rel.eq_side (h : M.Rel (e.1,M.side e t) b) (ht : t ∈ Ioo (0:ℝ) 1) :
    b = (e.1,M.side e t) ∨ e ∉ M.rim ∧ b = ((M.twin e).1,M.side (M.twin e) (1-t)) := by
  rw [rel_iff_chain] at h
  induction h with
  | refl => exact .inl rfl
  | tail _ h ih =>
    rcases ih with rfl | ⟨_,rfl⟩
    · exact .inr (h.eq_side ht)
    · left
      simpa using (h.eq_side (one_sub_mem_Ioo ht)).2

lemma Fits.comp {Y : Type*} {f : ι → ℂ → X} (hf : M.Fits f) (g : X → Y) :
    M.Fits (fun i => g ∘ f i) :=
  fun _ he t ht => congrArg g (hf he t ht)

lemma Fits.congr {f g : ι → ℂ → X} (hf : M.Fits f) (h : ∀ i, EqOn (f i) (g i) patch) :
    M.Fits g := by
  intro e he t ht
  rw [← h _ (M.side_mem _ ht), hf he _ ht, h _ (M.side_mem _ (one_sub_mem ht))]

lemma wt_side_perm (M : Mesh ι) (e f) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ t j,
      wt (M.side f (1-t)) j = wt (M.side e t) (σ j) := by
  refine ⟨(M.ends f).symm.trans ((Equiv.swap 0 1).trans (M.ends e)), ?_⟩
  intro t j
  obtain ⟨j,rfl⟩ := (M.ends f).surjective j
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  have h : Equiv.swap (0:Fin 3) 1 2 = 2 := by decide
  have : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using trichotomy3 0 j
  rcases this with rfl|rfl|rfl <;>
    simp [h, wt_side_start, wt_side_finish, wt_side_third]

lemma Rel.wt_perm (h : M.Rel a b) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ j, wt b.2 j = wt a.2 (σ j) := by
  rw [rel_iff_chain] at h
  induction h with
  | refl => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | tail _ h ih =>
    cases h with
    | @side e he t ht =>
      obtain ⟨σ,hσ⟩ := ih
      obtain ⟨τ,hτ⟩ := M.wt_side_perm e (M.twin e)
      exact ⟨τ.trans σ, fun j => (hτ t j).trans (hσ _)⟩

/-- Points obtained by permuting weights on a chosen face all lie in a fixed finite set. -/
lemma exists_fiber_cover [Finite ι] (z : ℂ) :
    ∃ s : Set (ι × ℂ), s.Finite ∧ s.ncard ≤ Nat.card ι * 6 ∧
      ∀ a : ι × ℂ, ∀ σ : Equiv.Perm (Fin 3), (∀ j, wt a.2 j = wt z (σ j)) → a ∈ s := by
  let f : ι × Equiv.Perm (Fin 3) → ι × ℂ :=
    fun x => (x.1, Function.invFun wt (fun j => wt z (x.2 j)))
  refine ⟨range f, finite_range _, ?_, ?_⟩
  · rw [← image_univ]
    refine (ncard_image_le (toFinite _)).trans ?_
    rw [ncard_univ]
    simp [Nat.card_prod, Fintype.card_perm, Nat.factorial]
  · intro a σ h
    refine ⟨(a.1,σ), Prod.ext rfl ?_⟩
    change Function.invFun wt (fun j => wt z (σ j)) = _
    rw [← funext h, Function.leftInverse_invFun wt_injective]

lemma finite_rel [Finite ι] (M : Mesh ι) (a) : {b | M.Rel a b}.Finite := by
  obtain ⟨s, hs, _, h⟩ := exists_fiber_cover (ι := ι) a.2
  refine hs.subset fun b (hb : M.Rel a b) => ?_
  obtain ⟨σ,hσ⟩ := hb.wt_perm
  exact h b σ hσ

lemma bounded [Finite ι] (M : Mesh ι) : M.Bounded (Nat.card ι * 3) := by
  intro a
  refine (ncard_le_card _).trans ?_
  simp [Edge, Nat.card_prod]

lemma Bounded.mono {n k} (h : M.Bounded n) (hn : n ≤ k) : M.Bounded k :=
  fun a => (h a).trans hn

lemma dist_wt_side (M : Mesh ι) (e s t) :
    dist (wt (M.side e s)) (wt (M.side e t)) = dist s t := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    rcases M.ends_cases e j with rfl|rfl|rfl
    · rw [wt_side_start, wt_side_start, dist_sub_left]
    · simp [wt_side_finish]
    · simp [wt_side_third, dist_nonneg]
  · simpa [wt_side_finish] using dist_le_pi_dist (wt (M.side e s)) (wt (M.side e t)) (M.finish e)

lemma ext {N : Mesh ι} (n : M.neg = N.neg) (t : M.twin = N.twin) (r : M.rim = N.rim) :
    M = N := by cases M; cases N; congr

/-! ## Reversing orientation -/

variable (M)

@[simp] lemma rev_neg (i) : M.rev.neg i = !M.neg i := rfl

@[simp] lemma rev_twin : M.rev.twin = M.twin := rfl

@[simp] lemma rev_rim : M.rev.rim = M.rim := rfl

@[simp] lemma rev_rev : M.rev.rev = M :=
  ext (funext fun _ => by simp) rfl rfl

variable {M}

lemma Closed.rev (h : M.Closed) : M.rev.Closed := h

lemma Fits.rev {f : ι → ℂ → X} (h : M.Fits f) : M.rev.Fits f := by
  intro e he t ht
  rw [rev_twin, rev_side, rev_side]
  exact h he _ (one_sub_mem ht)

@[simp] lemma fits_rev {f : ι → ℂ → X} : M.rev.Fits f ↔ M.Fits f :=
  ⟨fun h => rev_rev M ▸ h.rev, Fits.rev⟩

lemma Stitch.rev (h : M.Stitch a b) : M.rev.Stitch a b := by
  cases h with
  | @side e he t ht =>
    simpa [rev_side] using Stitch.side (M := M.rev) he (one_sub_mem ht)

lemma rel_rev_eq (M : Mesh ι) : M.rev.Rel = M.Rel := by
  have h : M.rev.Stitch = M.Stitch := by
    funext a b
    exact propext ⟨fun h => rev_rev M ▸ h.rev, Stitch.rev⟩
  unfold Rel
  rw [h]

lemma Bounded.rev {n} (h : M.Bounded n) : M.rev.Bounded n := by
  unfold Bounded
  rw [rel_rev_eq]
  exact h

lemma Presents.rev {S : Type*} [TopologicalSpace S] {p : ι → ℂ → S} (h : M.Presents p) :
    M.rev.Presents p where
  continuous := h.continuous
  fits := h.fits.rev
  surj := h.surj
  inj := by rw [rel_rev_eq]; exact h.inj

end Mesh

/-! ## Quotient topology -/

namespace Mesh.Presents

variable {ι : Type} {S Y : Type*} [TopologicalSpace S]
  {M : Mesh ι} {p : ι → ℂ → S} (h : M.Presents p)
include h

lemma fits_comp (f : S → Y) : M.Fits (fun i => f ∘ p i) := h.fits.comp f

lemma desc {f : ι → ℂ → Y} (hf : M.Fits f) :
    ∃ F, ∀ i, EqOn (F ∘ p i) (f i) patch := by
  choose j w hw he using h.surj
  refine ⟨fun x => f (j x) (w x), fun i z hz => ?_⟩
  exact hf.rel (h.inj (hw _) hz (he (p i z)))

lemma compact [Finite ι] : CompactSpace S := by
  refine ⟨?_⟩
  have : (univ : Set S) = ⋃ i, p i '' patch :=
    (eq_univ_of_forall fun x => mem_iUnion.mpr (h.surj x)).symm
  rw [this]
  exact isCompact_iUnion fun i => isCompact_patch.image_of_continuousOn (h.continuous i)

lemma eq_iff {i j} (hz : z ∈ patch) (hw : w ∈ patch) :
    p i z = p j w ↔ M.Rel (i,z) (j,w) := ⟨h.inj hz hw, h.fits.rel⟩

lemma eq_of_mem_interior {i j} (hz : z ∈ interior patch) (hw : w ∈ patch)
    (e : p i z = p j w) : i = j ∧ z = w :=
  Prod.mk.inj ((h.inj (interior_subset hz) hw e).eq_of_mem_interior hz)

lemma injOn (i) : InjOn (p i) (interior patch) :=
  fun _ hz _ hw e => (h.eq_of_mem_interior hz (interior_subset hw) e).2

lemma continuousAt (i) (hz : z ∈ interior patch) : ContinuousAt (p i) z :=
  (h.continuous i).continuousAt (mem_interior_iff_mem_nhds.mp hz)

variable [Finite ι] [T2Space S] {x : S}

/-- The parametrizations detect neighborhoods. -/
lemma eventually_iff {P : S → Prop} :
    (∀ᶠ y in 𝓝 x, P y) ↔ ∀ i, ∀ z ∈ patch, p i z = x → ∀ᶠ w in 𝓝[patch] z, P (p i w) := by
  refine ⟨?_, fun hyp => ?_⟩
  · rintro g i z hz rfl
    exact (h.continuous i z hz).tendsto.eventually g
  let B i := closure {w ∈ patch | ¬ P (p i w)}
  have sub (i) : B i ⊆ patch :=
    closure_minimal (fun _ hw => hw.1) isClosed_patch
  let D := ⋃ i, p i '' B i
  have cl : IsClosed D := isClosed_iUnion_of_finite fun i =>
    ((isCompact_patch.of_isClosed_subset isClosed_closure (sub i)).image_of_continuousOn
      ((h.continuous i).mono (sub i))).isClosed
  have nx : x ∉ D := by
    intro g
    obtain ⟨i,z,hz,e⟩ := mem_iUnion.mp g
    obtain ⟨u,hu,good⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hyp i z (sub i hz) e)
    obtain ⟨_,hw,hw',hw''⟩ := mem_closure_iff_nhds.mp hz _ hu
    exact hw'' (good ⟨hw,hw'⟩)
  filter_upwards [cl.isOpen_compl.mem_nhds nx] with y hy
  obtain ⟨i,w,hw,rfl⟩ := h.surj y
  by_contra no
  exact hy (mem_iUnion.mpr ⟨i,w,subset_closure ⟨hw,no⟩,rfl⟩)

lemma map_nhds (i) (hz : z ∈ interior patch) :
    map (p i) (𝓝 z) = 𝓝 (p i z) := by
  refine le_antisymm (h.continuousAt i hz) ?_
  intro s hs
  refine h.eventually_iff.mpr ?_
  intro j w hw e
  obtain ⟨rfl,rfl⟩ := h.eq_of_mem_interior hz hw e.symm
  exact nhdsWithin_le_nhds (mem_map.mp hs)

lemma isOpen_image (i) {s : Set ℂ} (hs : IsOpen s) (hsub : s ⊆ patch) :
    IsOpen (p i '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  rw [← h.map_nhds i (interior_maximal hsub hs hz)]
  exact image_mem_map (hs.mem_nhds hz)

variable [TopologicalSpace Y]

lemma continuousAt_of_comp {f : S → Y}
    (hf : ∀ i, ∀ z ∈ patch, p i z = x → ContinuousWithinAt (f ∘ p i) patch z) :
    ContinuousAt f x := by
  intro s hs
  refine h.eventually_iff.mpr ?_
  rintro i z hz rfl
  exact hf i z hz rfl hs

lemma continuous_iff {f : S → Y} :
    Continuous f ↔ ∀ i, ContinuousOn (f ∘ p i) patch := by
  refine ⟨fun hf i => hf.comp_continuousOn (h.continuous i), fun hf => ?_⟩
  rw [continuous_iff_continuousAt]
  exact fun x => h.continuousAt_of_comp fun i z hz _ => hf i z hz

/-- The interior of each face is an open chart of the topological space. -/
def chart (h : M.Presents p) (i : ι) : OpenPartialHomeomorph ℂ S :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((h.injOn i).toPartialEquiv _ _) ((h.continuous i).mono interior_subset)
    (by
      change IsOpenMap ((p i) ∘ (Subtype.val : interior patch → ℂ))
      intro s hs
      rw [image_comp]
      apply h.isOpen_image i (isOpen_interior.isOpenMap_subtype_val s hs)
      rintro _ ⟨z,_,rfl⟩
      exact interior_subset z.property)
    isOpen_interior

lemma coe_chart (i) : ⇑(h.chart i) = p i := rfl

lemma chart_source (i) : (h.chart i).source = interior patch := rfl

lemma chart_target (i) : (h.chart i).target = p i '' interior patch := rfl

end Mesh.Presents

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
