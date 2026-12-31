module

public import OAI.NumberTheory.Langlands.GridCountable
public import OAI.NumberTheory.Langlands.IndepPair

/-!
# Reading a passive grid of active lattice elements

Use in P1 specialization calculus, P8 slits & arithmetic price.
A `RectReader` interprets rectangles (active lattice element on one
event) in a combined lattice, with product rank. A measurable monotone
function of the passive score taking values in the active lattice,
which admits a countable set of generating rectangles, can also be
interpreted in the combined lattice. See `RectReads`: those
interpretations form a lattice, and rank is the integral of ranks.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter hiding map_inf map_top
open MeasureTheory
open scoped Classical

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
  {X : Type*} {Y : Type*} [CompleteLattice X] [Ranked X] [CompleteLattice Y] [Ranked Y]

/-- Cylinder maps (through lattice elements on left,
measurable upper events on right) with independence. -/
structure RectReader (Ω : Type*) [Preorder Ω] [MeasurableSpace Ω]
    (X : Type*) (Y : Type*) [CompleteLattice X] [Ranked X] [CompleteLattice Y] [Ranked Y] where
  law : Measure Ω
  finiteLaw : IsFiniteMeasure law
  left : X → Y
  right : Set Ω → Y
  left_inf x y : left (x ⊓ y) = left x ⊓ left y
  right_inter {s t} : UpperEvent s → UpperEvent t → right (s ∩ t) = right s ⊓ right t
  left_top : left ⊤ = ⊤
  right_univ : right Set.univ = ⊤
  rk_inf x {s} : UpperEvent s → rk (left x ⊓ right s) = rk x * law.real s


/-- Reader from external tensor product and passive grid. -/
def IndepPair.reader {M : Type*} [CompleteLattice M] [Ranked M]
    (P : IndepPair X M Y) (G : Grid Ω M) : RectReader Ω X Y where
  law := G.law
  finiteLaw := inferInstance
  left := P.left
  right s := P.right (G.cut s)
  left_inf := map_inf _
  right_inter hs ht := by rw [G.cut_inter hs ht, map_inf]
  left_top := map_top _
  right_univ := by rw [G.cut_univ, map_top]
  rk_inf x _ hs := by rw [P.rk_inf, G.rk_cut hs]

namespace RectReader

attribute [instance] finiteLaw
attribute [simp] left_top right_univ

variable (R : RectReader Ω X Y)

/-- A rectangle in the combined lattice. -/
def rect (x : X) (s : Set Ω) : Y :=
  R.left x ⊓ R.right s

/-- Countable join of rectangles, as passive-indexed function and in
the combined lattice. -/
def Reads (f : Ω → X) (y : Y) : Prop :=
  ∃ (x : ℕ → X) (s : ℕ → Set Ω), (∀ i, UpperEvent (s i)) ∧
    (∀ᵐ ω ∂R.law, f ω = ⨆ i, ⨆ _ : ω ∈ s i, x i) ∧
    y = ⨆ i, R.rect (x i) (s i)

variable {s t : Set Ω}

theorem rk_rect (x) (hs : UpperEvent s) :
    rk (R.rect x s) = rk x * R.law.real s := R.rk_inf x hs

@[simp] theorem rect_univ (x) : R.rect x Set.univ = R.left x := by simp [rect]

@[simp] theorem top_rect (s) : R.rect ⊤ s = R.right s := by simp [rect]

theorem left_mono : Monotone R.left := fun _ _ h =>
  inf_eq_left.mp (by rw [← R.left_inf, inf_eq_left.mpr h])

theorem right_mono (hs : UpperEvent s) (ht : UpperEvent t) (h : s ⊆ t) :
    R.right s ≤ R.right t :=
  inf_eq_left.mp (by rw [← R.right_inter hs ht, Set.inter_eq_left.mpr h])

theorem rect_mono {x y} (hxy : x ≤ y) (hs : UpperEvent s) (ht : UpperEvent t)
    (hst : s ⊆ t) : R.rect x s ≤ R.rect y t :=
  inf_le_inf (R.left_mono hxy) (R.right_mono hs ht hst)

theorem rect_inf_rect (x y) (hs : UpperEvent s) (ht : UpperEvent t) :
    R.rect x s ⊓ R.rect y t = R.rect (x ⊓ y) (s ∩ t) := by
  rw [rect, rect, rect, left_inf, R.right_inter hs ht, inf_inf_inf_comm]

theorem sup_rect (x y) (hs : UpperEvent s) :
    R.rect (x ⊔ y) s = R.rect x s ⊔ R.rect y s := by
  symm
  refine eq_of_le_of_rk_ge (sup_le
    (R.rect_mono le_sup_left hs hs le_rfl) (R.rect_mono le_sup_right hs hs le_rfl)) ?_
  have h := rk_sup_add_rk_inf (R.rect x s) (R.rect y s)
  rw [R.rect_inf_rect _ _ hs hs, Set.inter_self,
      R.rk_rect _ hs, R.rk_rect _ hs, R.rk_rect _ hs, ← add_mul,
      ← rk_sup_add_rk_inf x y, add_mul, add_left_inj] at h
  rw [h, R.rk_rect _ hs]

theorem rect_union (x) (hs : UpperEvent s) (ht : UpperEvent t) :
    R.rect x (s ∪ t) = R.rect x s ⊔ R.rect x t := by
  symm
  refine eq_of_le_of_rk_ge (sup_le
    (R.rect_mono le_rfl hs (hs.union ht) Set.subset_union_left)
    (R.rect_mono le_rfl ht (hs.union ht) Set.subset_union_right)) ?_
  have h := rk_sup_add_rk_inf (R.rect x s) (R.rect x t)
  rw [R.rect_inf_rect _ _ hs ht, inf_idem,
      R.rk_rect _ (hs.inter ht), R.rk_rect _ hs, R.rk_rect _ ht, ← mul_add,
      ← measureReal_union_add_inter ht.meas (s:=s) (μ:=R.law), mul_add, add_left_inj] at h
  rw [h, R.rk_rect _ (hs.union ht)]

variable [CutOK Y]

@[simp] theorem rect_empty (x) : R.rect x ∅ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by simp [R.rk_rect _ .empty])).symm

variable [CutOK X]

@[simp] theorem left_bot : R.left ⊥ = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [← rect_univ, R.rk_rect _ .univ, rk_bot, rk_bot, zero_mul]

@[simp] theorem bot_rect (s) : R.rect ⊥ s = ⊥ := by simp [rect]


theorem finset_sup_rect {ι : Type*} (u : Finset ι) (x : ι → X) (hs : UpperEvent s) :
    R.rect (u.sup x) s = u.sup (fun i => R.rect (x i) s) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u _ ih => simp only [Finset.sup_insert, R.sup_rect _ _ hs, ih]

end RectReader

namespace RectReader

theorem rect_biUnion_finset [CutOK Y] (R : RectReader Ω X Y)
    {ι : Type*} (u : Finset ι) (x) {s : ι → Set Ω} (hs : ∀ i, UpperEvent (s i)) :
    R.rect x (⋃ i ∈ u, s i) = u.sup (fun i => R.rect x (s i)) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert, ← ih]
    exact R.rect_union x (hs i) (.biUnion_finset hs u)

variable {R : RectReader Ω X Y} {f g : Ω → X} {y : Y}

/-- Congruence almost everywhere. -/
theorem Reads.congr (h : R.Reads f y) (he : f =ᵐ[R.law] g) :
    R.Reads g y := by
  obtain ⟨x,s,hs,hf,hy⟩ := h
  exact ⟨x,s,hs,by filter_upwards [he,hf] with _ e he'; exact e.symm.trans he',hy⟩

/-- One rectangle. -/
theorem reads_rect (R : RectReader Ω X Y) (x) {s} (hs : UpperEvent s) :
    R.Reads (fun ω => ⨆ _ : ω ∈ s, x) (R.rect x s) :=
  ⟨fun _ => x, fun _ => s, fun _ => hs,
    .of_forall (fun _ => iSup_const.symm), iSup_const.symm⟩

theorem reads_left (R : RectReader Ω X Y) (x) :
    R.Reads (fun _ => x) (R.left x) := by
  simpa using R.reads_rect x .univ

variable [CutOK Y]

theorem reads_bot (R : RectReader Ω X Y) :
    R.Reads (fun _ => ⊥) ⊥ := by
  simpa using R.reads_rect ⊥ .empty


theorem reads_of_countable {ι : Type*} [Countable ι] (x : ι → X) (s : ι → Set Ω)
    (hs : ∀ i, UpperEvent (s i))
    (hf : ∀ᵐ ω ∂R.law, f ω = ⨆ i, ⨆ _ : ω ∈ s i, x i)
    (hy : y = ⨆ i, R.rect (x i) (s i)) : R.Reads f y := by
  rw [hy]
  cases isEmpty_or_nonempty ι
  · simp only [iSup_of_empty] at hf ⊢
    exact R.reads_bot.congr (hf.mono (fun _ => Eq.symm))
  obtain ⟨k, hk⟩ := exists_surjective_nat ι
  refine ⟨fun n => x (k n), fun n => s (k n), fun _ => hs _, ?_, (hk.iSup_comp _).symm⟩
  filter_upwards [hf] with ω hω
  exact hω.trans (hk.iSup_comp (fun i => ⨆ _ : ω ∈ s i, x i)).symm

theorem reads_iSup {ι : Type*} [Countable ι] {f : ι → Ω → X} {y : ι → Y}
    (hr : ∀ i, R.Reads (f i) (y i)) : R.Reads (fun ω => ⨆ i, f i ω) (⨆ i, y i) := by
  choose x s hs hf hy using hr
  refine reads_of_countable (ι := ι × ℕ) (fun i => x i.1 i.2)
    (fun i => s i.1 i.2) (fun _ => hs _ _) ?_ ?_
  · filter_upwards [ae_all_iff.2 hf] with ω hω
    rw [iSup_prod]
    exact iSup_congr hω
  · rw [iSup_prod]
    exact iSup_congr hy

theorem Reads.sup {z} (hf : R.Reads f y) (hg : R.Reads g z) :
    R.Reads (fun ω => f ω ⊔ g ω) (y ⊔ z) := by
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using
    reads_iSup (R := R) (f := fun b => cond b f g) (y := fun b => cond b y z)
      (by intro b; cases b; exact hg; exact hf)

end RectReader

end OAI.NumberTheory.Langlands
