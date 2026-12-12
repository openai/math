module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Inclusions

/-!
# Triangle quadrisection

One step of refining. Each triangle replaced by four copies, named
by the corner at which the new triangle lies, with `none` denoting
the middle one. An edge of the new mesh can be specified by a coarse
edge and one of four slots:
* `center`, in the middle piece;
* `inset`, the same segment but in the corner piece;
* `outer`, first or second half of the coarse edge (according to a bit).
This is convenient for the sewing rules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

abbrev Chip := Option (Fin 3)

namespace Chip

def shift : Chip → ℂ
  | none => (1/2 : ℝ) • (1 + Complex.I)
  | some j => (1/2 : ℝ) • corner j

def scale : Chip → ℝ
  | none => -(1/2)
  | some _ => 1/2

def put (s : Chip) (z : ℂ) : ℂ := shift s + scale s • z

variable {z w : ℂ} {j : Fin 3}

lemma abs_scale (s) : |scale s| = 1/2 := by cases s <;> norm_num [scale]

lemma bijective (s) : Function.Bijective (put s) :=
  (AddGroup.addLeft_bijective _).comp
    (Homeomorph.smulOfNeZero (α := ℂ) (scale s) (by cases s <;> norm_num [scale])).bijective

lemma continuous (s) : Continuous (put s) := by unfold put; fun_prop

lemma wt_none (z j) : wt (put none z) j = (1 - wt z j) / 2 := by
  fin_cases j <;> simp [wt,put,shift,scale] <;> ring

lemma wt_some (j z k) :
    wt (put (some j) z) k = ((if j = k then 1 else 0) + wt z k) / 2 := by
  rw [put, shift, scale, wt_combo _ _ _ _ (by norm_num), wt_corner]
  ring

lemma mapsTo (s) : MapsTo (put s) patch patch := by
  intro z hz
  rw [mem_patch_iff]
  intro k
  cases s
  · rw [wt_none]; linarith [wt_le_one hz k]
  · rw [wt_some]; split <;> linarith [wt_nonneg hz k]

lemma mem_none : z ∈ put none '' patch ↔ ∀ j, wt z j ≤ 1/2 := by
  obtain ⟨z,rfl⟩ := (bijective none).surjective z
  rw [(bijective none).injective.mem_set_image, mem_patch_iff]
  simp only [wt_none]
  exact forall_congr' fun _ => by constructor <;> intro h <;> linarith

lemma mem_some (hz : z ∈ patch) :
    z ∈ put (some j) '' patch ↔ 1/2 ≤ wt z j := by
  obtain ⟨z,rfl⟩ := (bijective (some j)).surjective z
  rw [(bijective _).injective.mem_set_image, mem_patch_iff, wt_some, ite_eq_left rfl]
  constructor
  · intro h; linarith [h j]
  intro h k
  have := wt_nonneg hz k
  rw [wt_some] at this
  split at this
  · subst k; linarith
  · linarith

lemma cover (hz : z ∈ patch) : ∃ s, z ∈ put s '' patch := by
  by_cases h : ∀ j, wt z j ≤ 1/2
  · exact ⟨_,mem_none.mpr h⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact ⟨_,(mem_some hz).mpr hj.le⟩

lemma overlap {s t} (hs : z ∈ put s '' patch) (ht : z ∈ put t '' patch) (ne : s ≠ t) :
    z ∈ put none '' patch := by
  rcases s with _|j
  · exact hs
  rcases t with _|k
  · exact ht
  obtain ⟨_, hw,rfl⟩ := hs
  apply mem_none.mpr
  intro l
  by_cases e : j = l
  · obtain ⟨x,hx,ex⟩ := ht
    rw [← ex, ← e, wt_some, ite_eq_right (fun h => ne (congrArg some h.symm))]
    linarith [wt_le_one hx j]
  · rw [wt_some, ite_eq_right e]
    linarith [wt_le_one hw l]

end Chip

def chip {ι : Type} {X : Type*} (f : ι → ℂ → X) (a : ι × Chip) : ℂ → X :=
  f a.1 ∘ Chip.put a.2

namespace Mesh

variable {ι κ : Type} (M : Mesh ι) {e : Edge ι}

def center (e : Edge ι) : Edge (ι × Chip) := ((e.1,none),e.2)

def inset (e : Edge ι) : Edge (ι × Chip) := ((e.1,some (e.2+2)),e.2)

def outer (e : Edge ι) (b : Bool) : Edge (ι × Chip) :=
  ((e.1,some (cond b (M.finish e) (M.start e))),e.2)

lemma slot_cases (a : Edge (ι × Chip)) :
    ∃ e, a = center e ∨ a = inset e ∨ ∃ b, a = M.outer e b := by
  obtain ⟨⟨i,s⟩,j⟩ := a
  refine ⟨(i,j), ?_⟩
  rcases s with _|k
  · exact Or.inl rfl
  right
  rcases M.ends_cases (i,j) k with rfl|rfl|rfl
  · exact Or.inr ⟨false,rfl⟩
  · exact Or.inr ⟨true,rfl⟩
  · exact Or.inl rfl

def slot {A : Type} (c d : Edge ι → A) (o : Edge ι → Bool → A)
    (a : Edge (ι × Chip)) : A :=
  let e := (a.1.1,a.2)
  match a.1.2 with
  | none => c e
  | some j =>
    if j = M.start e then o e false else if j = M.finish e then o e true else d e

section
variable {A : Type} (c d : Edge ι → A) (o : Edge ι → Bool → A)

lemma slot_inset (e) : M.slot c d o (inset e) = d e := by
  change (if e.2+2 = M.start e then _ else if e.2+2 = M.finish e then _ else _) = d e
  have hs := (M.ends e).injective.ne (show (2:Fin 3) ≠ 0 by decide)
  have hf := (M.ends e).injective.ne (show (2:Fin 3) ≠ 1 by decide)
  simp only [ends_zero, ends_one, ends_two] at hs hf
  rw [ite_eq_right hs, ite_eq_right hf]
  rfl

lemma slot_outer (e b) : M.slot c d o (M.outer e b) = o e b := by
  cases b <;> simp [outer, slot, (M.start_ne_finish e).symm]

end

open Classical in
def mate : Edge (ι × Chip) → Edge (ι × Chip) :=
  M.slot inset center fun e b => if e ∈ M.rim then M.outer e b else M.outer (M.twin e) (!b)

def selvage : Set (Edge (ι × Chip)) :=
  {a | M.slot (fun _ => False) (fun _ => False) (fun e _ => e ∈ M.rim) a}

/-- Quadrisect every face. -/
def quarter : Mesh (ι × Chip) where
  neg a := M.neg a.1
  twin := M.mate
  rim := M.selvage
  invol a := by
    rcases M.slot_cases a with ⟨e,rfl|rfl|⟨b,rfl⟩⟩
    · exact M.slot_inset _ _ _ e
    · rw [mate, slot_inset]; rfl
    · by_cases he : e ∈ M.rim <;> simp [mate, slot_outer, he]
  fixed a := by
    rcases M.slot_cases a with ⟨e,rfl|rfl|⟨b,rfl⟩⟩
    · exact False.elim
    · simp [selvage, slot_inset]
    · by_cases he : e ∈ M.rim <;> simp [selvage, mate, slot_outer, he]

lemma quarter_neg (a) : M.quarter.neg a = M.neg a.1 := rfl

lemma quarter_side (a) : M.quarter.side a = M.side (a.1.1,a.2) := rfl

lemma twin_center (e) : M.quarter.twin (center e) = inset e := rfl

lemma twin_inset (e) : M.quarter.twin (inset e) = center e :=
  by rw [← twin_center, twin_twin]

lemma twin_outer (he : e ∉ M.rim) (b) :
    M.quarter.twin (M.outer e b) = M.outer (M.twin e) (!b) := by
  simp [quarter, mate, slot_outer, he]

lemma notMem_center (e) : center e ∉ M.quarter.rim := id

lemma notMem_inset (e) : inset e ∉ M.quarter.rim := by
  rw [← twin_center, twin_mem]
  exact M.notMem_center e

lemma mem_outer (e b) : M.outer e b ∈ M.quarter.rim ↔ e ∈ M.rim := by
  simp [quarter, selvage, slot_outer]

variable {M}

lemma Closed.quarter (h : M.Closed) : M.quarter.Closed := by
  refine eq_empty_of_forall_notMem fun a => ?_
  rcases M.slot_cases a with ⟨e,rfl|rfl|⟨b,rfl⟩⟩
  · exact M.notMem_center _
  · exact M.notMem_inset _
  · exact (M.mem_outer _ _).not.mpr (h.notMem _)

lemma outer_congr {N : Mesh ι} (h : M.neg = N.neg) : M.outer = N.outer := by
  unfold outer start finish
  rw [h]

lemma Link.outer {N : Mesh κ} {f} (h : M.Link N f) (e : Edge ι) (b) :
    (Prod.map f id (M.outer e b).1, (M.outer e b).2) = N.outer (f e.1,e.2) b := by
  simp [Mesh.outer,start,finish,h.neg]

lemma Link.quarter {N : Mesh κ} {f} (h : M.Link N f) :
    M.quarter.Link N.quarter (Prod.map f id) where
  neg a := h.neg a.1
  twin a := by
    rcases M.slot_cases a with ⟨e,rfl|rfl|⟨b,rfl⟩⟩
    · rw [twin_center]
      exact N.twin_center (f e.1,e.2)
    · rw [twin_inset]
      exact N.twin_inset (f e.1,e.2)
    · rw [h.outer]
      by_cases he : e ∈ M.rim
      · rw [M.quarter.fixed ((M.mem_outer _ _).mpr he),
          N.quarter.fixed ((N.mem_outer _ _).mpr ((h.rim _).mpr he)), h.outer]
      · rw [N.twin_outer ((h.rim _).not.mpr he), M.twin_outer he, h.twin, h.outer]
  rim a := by
    rcases M.slot_cases a with ⟨e,rfl|rfl|⟨b,rfl⟩⟩
    · exact iff_of_false (N.notMem_center (f e.1,e.2)) (M.notMem_center _)
    · exact iff_of_false (N.notMem_inset (f e.1,e.2)) (M.notMem_inset _)
    · rw [h.outer, mem_outer, mem_outer, h.rim]

lemma Component.quarter {N : Mesh κ} {f} (h : M.Component N f) :
    M.quarter.Component N.quarter (Prod.map f id) :=
  ⟨h.toLink.quarter,h.inj.prodMap Function.injective_id⟩

/-! ## Geometry of the quadrisection -/

variable (M)

lemma put_none (e t) :
    Chip.put none (M.side e t) = Chip.put (some (e.2+2)) (M.side e (1-t)) := by
  have h : corner (M.start e) + corner (M.finish e) + corner (e.2+2) = 1 + Complex.I := by
    have s : ∑ j, corner j = 1 + Complex.I := by simp [Fin.sum_univ_three,corner]
    rw [sum3 e.2] at s
    unfold start finish; split
    · rwa [add_comm (corner _)]
    · exact s
  simp only [Chip.put,Chip.shift,Chip.scale,side_eq, ← h]
  module

def halfParam (b : Bool) (t : ℝ) := (t + cond b 1 0) / 2

lemma put_outer (e b t) :
    Chip.put (M.outer e b).1.2 (M.side e t) = M.side e (halfParam b t) := by
  cases b <;>
    simp only [Bool.cond_false, Bool.cond_true, outer, Chip.put, Chip.shift, Chip.scale, side_eq, halfParam] <;>
    module

lemma halfParam_flip (b t) : halfParam (!b) (1-t) = 1 - halfParam b t := by
  cases b <;> simp [halfParam] <;> ring

lemma halfParam_mem (b) {t} (ht : t ∈ Icc (0:ℝ) 1) : halfParam b t ∈ Icc (0:ℝ) 1 := by
  cases b <;> simp [halfParam] <;> constructor <;> linarith [ht.1,ht.2]

lemma halfParam_surj {t} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ b, ∃ s ∈ Icc (0:ℝ) 1, halfParam b s = t := by
  rcases le_total t (1/2) with h|h
  · exact ⟨false,2*t,⟨by linarith [ht.1],by linarith⟩,by simp [halfParam]⟩
  · exact ⟨true,2*t-1,⟨by linarith,by linarith [ht.2]⟩,by simp [halfParam]⟩

variable {M} {X : Type*}

lemma chip_outer (f : ι → ℂ → X) (e b t) :
    chip f (M.outer e b).1 (M.quarter.side (M.outer e b) t) =
    f e.1 (M.side e (halfParam b t)) :=
  congrArg (f e.1) (M.put_outer _ _ _)

lemma Fits.chip {f : ι → ℂ → X} (h : M.Fits f) : M.quarter.Fits (chip f) := by
  intro a ha t ht
  rcases M.slot_cases a with ⟨e,rfl|rfl|⟨b,rfl⟩⟩
  · rw [twin_center]
    exact congrArg (f e.1) (M.put_none e t)
  · rw [twin_inset]
    have := (M.put_none e (1-t)).symm
    rw [sub_sub_cancel] at this
    exact congrArg (f e.1) this
  · have he := (M.mem_outer _ _).not.mp ha
    rw [M.twin_outer he,chip_outer,chip_outer,halfParam_flip]
    exact h he _ (halfParam_mem b ht)

lemma fits_chip {f : ι → ℂ → X} : M.quarter.Fits (chip f) ↔ M.Fits f := by
  refine ⟨fun h => ?_,Fits.chip⟩
  intro e he t ht
  obtain ⟨b,s,hs,rfl⟩ := halfParam_surj ht
  have := h ((M.mem_outer e b).not.mpr he) s hs
  rwa [M.twin_outer he,chip_outer,chip_outer,halfParam_flip] at this

lemma Rel.chip_center (i : ι) {s : Chip} {z w} (hz : z ∈ patch) (hw : w ∈ patch)
    (eq : Chip.put none z = Chip.put s w) :
    M.quarter.Rel ((i,none),z) ((i,s),w) := by
  cases s with
  | none =>
    obtain rfl := (Chip.bijective none).injective eq
    exact .refl _
  | some j =>
    have h := congrArg (fun a => wt a j) eq
    simp only [Chip.wt_none,Chip.wt_some,ite_true] at h
    have hzj : wt z j = 0 := by linarith [wt_nonneg hz j, wt_nonneg hw j]
    obtain ⟨k,rfl⟩ : ∃ k, k + 2 = j := ⟨j-2,sub_add_cancel ..⟩
    let e : Edge ι := (i,k)
    obtain ⟨t,ht,rfl⟩ : ∃ t ∈ Icc (0:ℝ) 1, z = M.side e t :=
      ⟨_,wt_mem hz _,M.eq_side hzj⟩
    rw [put_none] at eq
    rw [← (Chip.bijective _).injective eq]
    have := Rel.side (M.notMem_center e) ht
    rw [twin_center] at this
    exact this

lemma rel_overlap (i : ι) {s t : Chip} {z w} (hz : z ∈ patch) (hw : w ∈ patch)
    (eq : Chip.put s z = Chip.put t w) : M.quarter.Rel ((i,s),z) ((i,t),w) := by
  by_cases ne : s = t
  · subst t
    obtain rfl := (Chip.bijective s).injective eq
    exact .refl _
  obtain ⟨v,hv,e⟩ := Chip.overlap ⟨_,hz,eq⟩ ⟨_,hw,rfl⟩ ne
  exact (Rel.chip_center i hv hz (e.trans eq.symm)).symm.trans (Rel.chip_center i hv hw e)

lemma Fits.from_chip {f : ι × Chip → ℂ → X} (hf : M.quarter.Fits f) :
    ∃ g, M.Fits g ∧ ∀ a, EqOn (MetricMesh.chip g a) (f a) patch := by
  classical
  choose s w hw eq using fun z hz => Chip.cover (z := z) hz
  let g (i : ι) z := if h : z ∈ patch then f (i,s z h) (w z h) else f (i,none) z
  have e (a) : EqOn (MetricMesh.chip g a) (f a) patch := by
    intro z hz
    change g _ _ = _
    dsimp only [g]
    rw [dite_eq_left (Chip.mapsTo _ hz)]
    exact hf.rel (rel_overlap a.1 (hw _ _) hz (eq _ _))
  exact ⟨g,fits_chip.mp (hf.congr fun a => (e a).symm),e⟩

end Mesh

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
