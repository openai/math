module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.PrimeFact
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A finite crown in the open disk

Contact depths use negative natural logarithm units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

/-- A nonempty subset of addresses, with a distinct small root for each. -/
structure Crown (p : Nat.Primes) (Λ : Type) where
  tips : Finset Λ
  nonempty : tips.Nonempty
  root : Λ → Cp p
  small {i} : i ∈ tips → ‖root i‖ < 1
  distinct : Set.InjOn root tips

variable {p : Nat.Primes} {Λ : Type}

namespace Crown

open Real

variable (C : Crown p Λ)

def radius (x : Cp p) := ∏ j ∈ C.tips, dist x (C.root j)

open Classical in
def depths (x : Cp p) (j : Λ) :=
  if j ∈ C.tips then -log (dist x (C.root j)) else 0

def span (x : Cp p) := ∑ j ∈ C.tips, C.depths x j

open Classical in
/-- Depth profile on extending past all contacts. -/
def leaf (i : Λ) (d : ℝ) (j : Λ) :=
  if j = i then d else C.depths (C.root i) j

def Light (τ : ℝ) : Prop := ∀ i ∈ C.tips, C.span (C.root i) ≤ τ

structure Near (x : Cp p) (i : Λ) : Prop where
  mem : i ∈ C.tips
  le {j} : j ∈ C.tips → dist x (C.root i) ≤ dist x (C.root j)

/-- A good center. -/
structure At (x : Cp p) : Prop where
  small : ‖x‖ < 1
  ne {j} : j ∈ C.tips → x ≠ C.root j

lemma near (x : Cp p) : ∃ i, C.Near x i := by
  obtain ⟨i,hi,h⟩ := C.tips.exists_min_image (fun i => dist x (C.root i)) C.nonempty
  exact ⟨i,hi,fun hj => h _ hj⟩

variable {C} {x : Cp p} {i : Λ}

lemma dist_lt (hx : ‖x‖ < 1) (hi : i ∈ C.tips) : dist x (C.root i) < 1 := by
  refine (dist_triangle_max x 0 _).trans_lt ?_
  simpa using And.intro hx (C.small hi)

lemma depths_eq (hi : i ∈ C.tips) (x) : C.depths x i = -log (dist x (C.root i)) :=
  ite_eq_left hi

@[simp] lemma depths_root (C : Crown p Λ) (i) : C.depths (C.root i) i = 0 := by simp [depths]

lemma nonneg (hx : ‖x‖ < 1) : 0 ≤ C.depths x := by
  intro i
  unfold depths
  split
  · exact neg_nonneg.mpr (log_nonpos dist_nonneg (dist_lt hx ‹_›).le)
  · exact le_rfl

lemma depths_le (hx : ‖x‖ < 1) (hi : i ∈ C.tips) : C.depths x i ≤ C.span x :=
  Finset.single_le_sum (fun j _ => nonneg (C := C) hx j) hi

lemma At.pos (h : C.At x) (hi : i ∈ C.tips) : 0 < C.depths x i := by
  rw [depths_eq hi]
  exact neg_pos.mpr (log_neg (dist_pos.mpr (h.ne hi)) (dist_lt h.small hi))

lemma At.span_pos (h : C.At x) : 0 < C.span x := by
  obtain ⟨i,hi⟩ := C.nonempty
  exact (h.pos hi).trans_le (depths_le h.small hi)

lemma span_eq [Fintype Λ] (C : Crown p Λ) (x) : C.span x = ∑ j, C.depths x j :=
  Finset.sum_subset (Finset.subset_univ _) fun _ _ h => ite_eq_right h

lemma radius_nonneg (C : Crown p Λ) (x) : 0 ≤ C.radius x :=
  Finset.prod_nonneg fun _ _ => dist_nonneg

lemma at_of_pos (hx : ‖x‖ < 1) (h : 0 < C.radius x) : C.At x :=
  ⟨hx,fun hj => dist_ne_zero.mp (Finset.prod_ne_zero_iff.mp h.ne' _ hj)⟩

lemma At.radius_eq (h : C.At x) : C.radius x = exp (- C.span x) := by
  rw [span, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [depths_eq hi, neg_neg, exp_log (dist_pos.mpr (h.ne hi))]

lemma span_sub (h : C.Near x i) :
    C.span x - C.depths x i ≤ C.span (C.root i) := by
  classical
  rw [span,span, ← C.tips.add_sum_erase _ h.mem,
    ← C.tips.add_sum_erase (C.depths (C.root i)) h.mem,
    depths_root,add_sub_cancel_left,zero_add]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  have hp : 0 < dist (C.root i) (C.root j) :=
    dist_pos.mpr fun he => hne.symm (C.distinct h.mem hj he)
  rw [depths_eq hj,depths_eq hj]
  apply neg_le_neg
  apply log_le_log hp
  refine (dist_triangle_max _ x _).trans (max_le ?_ le_rfl)
  rw [dist_comm]
  exact h.le hj

lemma contact_nonneg (hi : i ∈ C.tips) : 0 ≤ C.span (C.root i) :=
  Finset.sum_nonneg fun _ _ => nonneg (C.small hi) _

variable {τ : ℝ}

lemma Light.nonneg (h : C.Light τ) : 0 ≤ τ := by
  obtain ⟨_,hi⟩ := C.nonempty
  exact (contact_nonneg hi).trans (h _ hi)

/-- Strictly closer than all contacts on the branch. -/
structure Late (C : Crown p Λ) (x : Cp p) (i : Λ) : Prop where
  mem : i ∈ C.tips
  close : dist x (C.root i) < exp (- C.span (C.root i))

lemma Light.late (h : C.Light τ) (hi : i ∈ C.tips) (hx : dist x (C.root i) < exp (-τ)) :
    C.Late x i :=
  ⟨hi,hx.trans_le (exp_le_exp.mpr (neg_le_neg (h _ hi)))⟩

lemma Light.close (h : C.Light τ) (hx : C.At x) (hi : C.Near x i)
    (hs : 2*τ < C.span x) : dist x (C.root i) < exp (-τ) := by
  rw [← log_lt_iff_lt_exp (dist_pos.mpr (hx.ne hi.mem)), lt_neg, ← depths_eq hi.mem]
  linarith only [hs, (span_sub hi).trans (h _ hi.mem)]

lemma Late.small (h : C.Late x i) : ‖x‖ < 1 := by
  rw [← dist_zero_right]
  refine (dist_triangle_max _ (C.root i) _).trans_lt (max_lt ?_ ?_)
  · exact h.close.trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr (contact_nonneg h.mem)))
  · simpa using C.small h.mem

lemma Late.other (h : C.Late x i) {j} (hj : j ∈ C.tips) (hne : j ≠ i) :
    dist x (C.root i) < dist x (C.root j) ∧
      dist x (C.root j) = dist (C.root i) (C.root j) := by
  have hp : 0 < dist (C.root i) (C.root j) :=
    dist_pos.mpr fun he => hne.symm (C.distinct h.mem hj he)
  have hlt : dist x (C.root i) < dist (C.root i) (C.root j) := by
    refine h.close.trans_le ?_
    rw [← le_log_iff_exp_le hp,neg_le,←depths_eq hj]
    exact depths_le (C.small h.mem) hj
  rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist x (C.root i) (C.root j) hlt.ne,
    max_eq_right hlt.le]
  exact ⟨hlt,rfl⟩

lemma Late.near_iff (h : C.Late x i) (j) : C.Near x j ↔ j = i := by
  constructor
  · exact fun hj => by_contra fun hne => (h.other hj.mem hne).1.not_ge (hj.le h.mem)
  rintro rfl
  refine ⟨h.mem, ?_⟩
  intro i hi
  by_cases he : i = j
  · exact he ▸ le_rfl
  exact (h.other hi he).1.le

lemma Late.at_ (h : C.Late x i) (hne : x ≠ C.root i) : C.At x := by
  refine ⟨h.small,fun {j} hj => dist_pos.mp ?_⟩
  exact (dist_pos.mpr hne).trans_le (((h.near_iff i).mpr rfl).le hj)

lemma leaf_mono (C : Crown p Λ) (i) : Monotone (C.leaf i) := by
  intro d e h j
  unfold leaf
  split
  · exact h
  · exact le_rfl

lemma leaf_nonneg (hi : i ∈ C.tips) {d} (hd : 0 ≤ d) : 0 ≤ C.leaf i d := by
  intro j
  unfold leaf
  split
  · exact hd
  · exact nonneg (C.small hi) j

lemma Late.depths (h : C.Late x i) : C.depths x = C.leaf i (C.depths x i) := by
  ext j
  unfold leaf
  split
  · subst j; rfl
  unfold Crown.depths
  split
  · rw [(h.other ‹_› ‹_›).2]
  · rfl

lemma sum_leaf [Fintype Λ] (C : Crown p Λ) (i) (d) :
    (∑ j, C.leaf i d j) = d + C.span (C.root i) := by
  classical
  rw [span_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (C.depths (C.root i)) (Finset.mem_univ i),
    depths_root,zero_add]
  simp only [leaf,↓reduceIte]
  congr 1
  exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1

lemma Late.span [Fintype Λ] (h : C.Late x i) :
    C.span x = C.depths x i + C.span (C.root i) := by
  rw [span_eq, ← C.sum_leaf]
  exact congrArg _ h.depths

end Crown

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
