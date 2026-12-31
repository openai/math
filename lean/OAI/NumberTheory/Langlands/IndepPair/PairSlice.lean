module

public import OAI.NumberTheory.Langlands.IndepPair.Stripe
public import OAI.NumberTheory.Langlands.RankedInterval

/-!
# Slicing a pair of registers

If two ranked lattices embed as independent cylinders in a third one (in
the sense of `IndepPair`, allowing noninjective maps in the zero case),
one may replace the left one by an interval, by also passing to its
interval of cylinders in the target. Alternatively slice in both,
targeting the cell [the two lower edges, the rectangle].
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IndepPair

theorem map_inf_of_sup_rank {A B : Type*} [Lattice A] [Lattice B] [Ranked A] [Ranked B]
    (f : A → B) (c : ℝ) (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (rank : ∀ x, rk (f x) = rk x * c) (x y : A) :
    f (x ⊓ y) = f x ⊓ f y := by
  have mono : Monotone f := fun a b h => sup_eq_right.mp (by rw [← sup, sup_eq_right.mpr h])
  refine eq_of_le_of_rk_ge (le_inf (mono inf_le_left) (mono inf_le_right)) ?_
  apply le_of_add_le_add_left (a := rk (f x ⊔ f y))
  rw [rk_sup_add_rk_inf, ← sup, rank, rank, rank, rank,
    ← add_mul, ← add_mul, rk_sup_add_rk_inf]

variable {L M N : Type*}
  [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [Lattice N] [BoundedOrder N] [Ranked N]

/-- Build an independent pair from union-preserving cylinders. -/
def ofSup (l : L → N) (r : M → N) (ls : ∀ x y, l (x ⊔ y) = l x ⊔ l y)
    (rs : ∀ x y, r (x ⊔ y) = r x ⊔ r y)
    (lb : l ⊥ = ⊥) (rb : r ⊥ = ⊥) (lt : l ⊤ = ⊤) (rt : r ⊤ = ⊤)
    (rank : ∀ x y, rk (l x ⊓ r y) = rk x * rk y) : IndepPair L M N where
  left := {
    toFun := l
    map_sup' := ls
    map_bot' := lb
    map_top' := lt
    map_inf' := map_inf_of_sup_rank _ (rk (⊤ : M)) ls fun x => by rw [← rank, rt, inf_top_eq]
  }
  right := {
    toFun := r
    map_sup' := rs
    map_bot' := rb
    map_top' := rt
    map_inf' := map_inf_of_sup_rank _ (rk (⊤ : L)) rs fun y => by
      rw [mul_comm, ← rank, lt, top_inf_eq]
  }
  rk_inf := rank

variable (P : IndepPair L M N) {a b : L} {c d : M} (h : a ≤ b) (k : c ≤ d)

include h in
theorem left_mono : P.left a ≤ P.left b := OrderHomClass.monotone _ h

include k in
theorem right_mono : P.right c ≤ P.right d := OrderHomClass.monotone _ k

section SliceLeft

theorem sliceLeft_inf (x : RankIcc h) (y : M) :
    P.left x.val ⊓ (P.rect b y ⊔ P.left a) = P.rect x.val y ⊔ P.left a := by
  rw [← inf_sup_assoc_of_le _ (P.left_mono x.lower), rect, ← inf_assoc,
    inf_eq_left.mpr (P.left_mono x.upper)]
  rfl

/-- Slice in the left variable. -/
def sliceLeft : IndepPair (RankIcc h) M (RankIcc (P.left_mono h)) := by
  refine ofSup (fun x => ⟨P.left x.val, P.left_mono x.lower, P.left_mono x.upper⟩)
    (fun y => ⟨P.rect b y ⊔ P.left a, le_sup_right, sup_le inf_le_left (P.left_mono h)⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x y => RankIcc.ext (map_sup _ _ _)
  · intro x y
    apply RankIcc.ext
    simp only [RankIcc.val_sup, rect_sup]
    rw [sup_sup_sup_comm _ (P.left a), sup_idem]
  · exact RankIcc.ext rfl
  · exact RankIcc.ext (by simp)
  · exact RankIcc.ext rfl
  · exact RankIcc.ext (by simp [P.left_mono h])
  · intro x y
    rw [RankIcc.rk_eq, RankIcc.rk_eq, RankIcc.val_inf, P.sliceLeft_inf, ← gap_eq, gap]
    have meet : P.rect x.val y ⊓ P.left a = P.rect a y := by
      rw [inf_comm, rect, ← inf_assoc, inf_eq_left.mpr (P.left_mono x.lower)]
      rfl
    rw [meet, rk_rect, rk_rect, sub_mul]

@[simp] theorem val_left_sliceLeft (x : RankIcc h) : ((P.sliceLeft h).left x).val = P.left x.val :=
  rfl

theorem val_right_sliceLeft (y : M) : ((P.sliceLeft h).right y).val = P.rect b y ⊔ P.left a :=
  rfl

theorem val_rect_sliceLeft (x : RankIcc h) (y : M) :
    ((P.sliceLeft h).rect x y).val = P.rect x.val y ⊔ P.left a :=
  P.sliceLeft_inf h x y

end SliceLeft

section Slice

include h k in
theorem cell_le : P.rect a d ⊔ P.rect b c ≤ P.rect b d :=
  sup_le (P.rect_mono h le_rfl) (P.rect_mono le_rfl k)

theorem slice_inf (x : RankIcc h) (y : RankIcc k) :
    (P.rect x.val d ⊔ P.rect b c) ⊓ (P.rect b y.val ⊔ P.rect a d) =
    P.rect x.val y.val ⊔ (P.rect a d ⊔ P.rect b c) := by
  rw [sup_comm (P.rect x.val d),
    sup_inf_assoc_of_le _ ((P.rect_mono le_rfl y.lower).trans le_sup_left),
    ← inf_sup_assoc_of_le _ (P.rect_mono x.lower le_rfl),
    rect_inf_rect, inf_eq_left.mpr x.upper, inf_eq_right.mpr y.upper,
    sup_comm, sup_assoc]

theorem gap_rect_cell (x : RankIcc h) (y : RankIcc k) :
    gap (P.rect x.val y.val) (P.rect a d ⊔ P.rect b c) = rk x * rk y := by
  have e := P.rect_inf_stripe b d a c
  rw [inf_eq_right.mpr h, inf_eq_right.mpr k] at e
  rw [gap, ← e, ← inf_assoc, inf_eq_left.mpr (P.rect_mono x.upper y.upper), ← gap,
    gap_rect_stripe]
  simp only [gap, RankIcc.rk_eq, inf_eq_right.mpr x.lower, inf_eq_right.mpr y.lower]

/-- Cell sliced in both coordinates. -/
def slice : IndepPair (RankIcc h) (RankIcc k) (RankIcc (P.cell_le h k)) := by
  refine ofSup
    (fun x => ⟨P.rect x.val d ⊔ P.rect b c, sup_le_sup (P.rect_mono x.lower le_rfl) le_rfl,
      sup_le (P.rect_mono x.upper le_rfl) (P.rect_mono le_rfl k)⟩)
    (fun y => ⟨P.rect b y.val ⊔ P.rect a d, sup_le le_sup_right
      ((P.rect_mono le_rfl y.lower).trans le_sup_left),
      sup_le (P.rect_mono le_rfl y.upper) (P.rect_mono h le_rfl)⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x x'
    apply RankIcc.ext
    simp only [RankIcc.val_sup, sup_rect]
    rw [sup_sup_sup_comm _ (P.rect b c), sup_idem]
  · intro y y'
    apply RankIcc.ext
    simp only [RankIcc.val_sup, rect_sup]
    rw [sup_sup_sup_comm _ (P.rect a d), sup_idem]
  · exact RankIcc.ext rfl
  · exact RankIcc.ext (sup_comm _ _)
  · exact RankIcc.ext (sup_eq_left.mpr (P.rect_mono le_rfl k))
  · exact RankIcc.ext (sup_eq_left.mpr (P.rect_mono h le_rfl))
  · intro x y
    rw [RankIcc.rk_eq, RankIcc.val_inf, slice_inf, ← gap_eq, gap_rect_cell]

theorem val_left_slice (x : RankIcc h) :
    ((P.slice h k).left x).val = P.rect x.val d ⊔ P.rect b c := rfl

theorem val_right_slice (y : RankIcc k) :
    ((P.slice h k).right y).val = P.rect b y.val ⊔ P.rect a d := rfl

theorem val_rect_slice (x : RankIcc h) (y : RankIcc k) :
    ((P.slice h k).rect x y).val =
      P.rect x.val y.val ⊔ (P.rect a d ⊔ P.rect b c) :=
  P.slice_inf h k x y

end Slice

end OAI.NumberTheory.Langlands.IndepPair
