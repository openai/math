module

public import OAI.NumberTheory.Langlands.NFlag.Slice
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Binary cubes in ranked lattices

Grade by many independent cuts. Here independent means that for any one
cut, the other cuts belong to a sublattice independent of it.
A fixed ordering of the cube cells is used, extending reverse inclusion
of subsets. The independence allows calculating any lattice expression
as two layers at that cut: the "success" and "failure" parts, given by
the substitutions of ⊤ and ⊥ for that input.

Used in balancing estimates in P4.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag.Cube

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L] {p : ℝ} {X : L}

/-- A bounded sublattice independent of X with proportion p. -/
structure Tail (X : L) (p : ℝ) where
  has : L → Prop
  top : has ⊤
  bot : has ⊥
  inf {x y} : has x → has y → has (x ⊓ y)
  sup {x y} : has x → has y → has (x ⊔ y)
  measure {x} : has x → mass (X ⊓ x) = p * mass x

namespace Tail

variable (T : Tail X p)

/-- Layer decomposition. -/
structure Layers (x h t : L) : Prop where
  yes : T.has h
  no : T.has t
  le : t ≤ h
  eq : x = X ⊓ h ⊔ t

theorem self_layers : T.Layers X ⊤ ⊥ := ⟨T.top, T.bot, bot_le, by simp⟩

theorem tail_layers {x} (h : T.has x) : T.Layers x x x :=
  ⟨h,h,le_rfl,(sup_eq_right.mpr inf_le_right).symm⟩

namespace Layers

variable {T} {x y h t h' t' : L}
  (a : T.Layers x h t) (b : T.Layers y h' t')
include a

theorem mass_eq : mass x = p * mass h + (1-p) * mass t := by
  rw [a.eq]
  have e := mass_sup_add_inf (X ⊓ h) t
  rw [inf_assoc, inf_eq_right.mpr a.le, T.measure a.no, T.measure a.yes] at e
  linarith only [e]

include b

theorem sup : T.Layers (x ⊔ y) (h ⊔ h') (t ⊔ t') := by
  have q : (X ⊓ h) ⊔ (X ⊓ h') = X ⊓ (h ⊔ h') := by
    refine eq_of_le_of_rk_ge
      (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)) ?_
    apply (sub_le_sub_iff_right (rk (⊥ : L))).mp
    change mass _ ≤ mass _
    rw [T.measure (T.sup a.yes b.yes)]
    have e := mass_sup_add_inf (X ⊓ h) (X ⊓ h')
    rw [inf_inf_inf_comm, inf_idem, T.measure (T.inf a.yes b.yes),
      T.measure a.yes, T.measure b.yes, ← mul_add, ← mass_sup_add_inf] at e
    linarith only [e]
  refine ⟨T.sup a.yes b.yes, T.sup a.no b.no, sup_le_sup a.le b.le, ?_⟩
  rw [a.eq, b.eq, ← q, sup_sup_sup_comm]

theorem inf : T.Layers (x ⊓ y) (h ⊓ h') (t ⊓ t') := by
  let z := X ⊓ (h ⊓ h') ⊔ (t ⊓ t')
  have c : T.Layers z (h ⊓ h') (t ⊓ t') :=
    ⟨T.inf a.yes b.yes, T.inf a.no b.no, inf_le_inf a.le b.le, rfl⟩
  suffices z = x ⊓ y from this ▸ c
  apply eq_of_le_of_rk_ge
  · rw [a.eq, b.eq]
    exact le_inf (sup_le_sup (inf_le_inf le_rfl inf_le_left) inf_le_left)
      (sup_le_sup (inf_le_inf le_rfl inf_le_right) inf_le_right)
  apply (sub_le_sub_iff_right (rk (⊥ : L))).mp
  change mass _ ≤ mass _
  rw [c.mass_eq]
  have e := mass_sup_add_inf x y
  rw [(a.sup b).mass_eq, a.mass_eq, b.mass_eq] at e
  linarith only [e,
    congrArg (p * ·) (mass_sup_add_inf h h'),
    congrArg ((1-p) * ·) (mass_sup_add_inf t t')]

end Layers
end Tail


open Finset

variable (I : Type*) [Fintype I]

abbrev Cells := Fin (Fintype.card (Finset I))

theorem exists_configs :
    ∃ e : Cells I ≃ Finset I, Antitone (fun i => (e i).card) := by
  let e := (Fintype.equivFin (Finset I)).symm
  let w i := OrderDual.toDual (e i).card
  exact ⟨(Tuple.sort w).trans e, Tuple.monotone_sort w⟩

/-- A fixed order of configurations, refining reverse inclusion. -/
def cell : Cells I ≃ Finset I := (exists_configs I).choose

variable {I}

theorem card_anti : Antitone (fun i => (cell I i).card) :=
  (exists_configs I).choose_spec

def prior (I : Type*) [Fintype I] (n : ℕ) : Finset (Cells I) := {j : Cells I | j.val < n}

def cut (v : I → L) (n : ℕ) : L :=
  (prior I n).sup fun j => (cell I j).inf v


section

omit [Ranked L]

variable (v : I → L)

theorem cut_zero : cut v 0 = ⊥ := by simp [cut, prior]

theorem monom_le (k : Cells I) (n : ℕ) (h : k.val < n) :
    (cell I k).inf v ≤ cut v n :=
  le_sup (f := fun j => (cell I j).inf v) (by simp [prior, h])

theorem cut_end : cut v (Fintype.card (Finset I)) = ⊤ :=
  top_unique (by simpa using monom_le v ((cell I).symm ∅) _ (Fin.isLt _))

theorem cut_step (k : Cells I) :
    cut v (k.val+1) = (cell I k).inf v ⊔ cut v k.val := by
  have h : prior I (k.val+1) = insert k (prior I k.val) := by
    ext; simp [prior, le_iff_eq_or_lt, Fin.ext_iff]
  rw [cut, h, sup_insert]
  rfl

theorem cut_stutter_yes (k : Cells I) (i : I) (hi : v i = ⊤) (hk : i ∉ cell I k) :
    cut v (k.val+1) = cut v k.val := by
  classical
  let j := (cell I).symm (insert i (cell I k))
  have hj : j < k := by
    apply lt_of_not_ge
    intro h
    simpa [j, hk] using card_anti h
  rw [cut_step]
  apply sup_eq_right.mpr
  simpa [j, hi] using monom_le v j _ hj

theorem cut_stutter_no (k : Cells I) (i : I) (hi : v i = ⊥) (hk : i ∈ cell I k) :
    cut v (k.val+1) = cut v k.val := by
  rw [cut_step]
  apply sup_eq_right.mpr
  exact (inf_le hk).trans (hi.le.trans bot_le)

/-- Chain rule for the cube grading. -/
theorem telescope (f : L → ℝ) :
    ∑ k : Cells I, (f (cut v (k.val+1)) - f (cut v k.val)) = f ⊤ - f ⊥ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (cut v (i+1)) - f (cut v i)),
    sum_range_sub (fun i => f (cut v i)), cut_end, cut_zero]

theorem map_cut (e : L ≃o L) (n : ℕ) :
    e (cut v n) = cut (e ∘ v) n := by
  simp [cut, map_finset_sup, map_finset_inf, Function.comp_def]

end

theorem Tail.layers_cut (T : Tail X p) (v h t : I → L)
    (hv : ∀ i, T.Layers (v i) (h i) (t i)) (n : ℕ) :
    T.Layers (cut v n) (cut h n) (cut t n) := by
  classical
  have aux (s : Finset I) : T.Layers (s.inf v) (s.inf h) (s.inf t) := by
    induction s using Finset.induction_on with
    | empty => exact T.tail_layers T.top
    | insert i _ _ ih =>
      rw [inf_insert, inf_insert, inf_insert]
      exact (hv i).inf ih
  unfold cut
  induction prior I n using Finset.induction_on with
  | empty => exact T.tail_layers T.bot
  | insert i _ _ ih =>
    rw [sup_insert, sup_insert, sup_insert]
    exact (aux _).sup ih

variable (v : I → L)

/-- Mass on cube cells obtained by slicing at a cut. -/
def share (z : L) (k : Cells I) : ℝ :=
  mass (cut v (k.val+1) ⊓ z) - mass (cut v k.val ⊓ z)

theorem share_mono {a b} (h : a ≤ b) (k : Cells I) :
    share v a k ≤ share v b k :=
  mass_inc_inf_mono (by rw [cut_step]; exact le_sup_right) h

theorem share_nonneg (z) (k) : 0 ≤ share v z k := by
  simpa [share] using share_mono v (bot_le (a := z)) k

theorem sum_share (z) : ∑ k, share v z k = mass z := by
  simpa [share] using telescope v (fun s => mass (s ⊓ z))

/-- Cell outcome at a coordinate. -/
def bit (i : I) (k : Cells I) : ℝ :=
  Set.indicator {k | i ∈ cell I k} (fun _ => 1) k

theorem bit_eq [DecidableEq I] (i : I) (k : Cells I) :
    bit i k = if i ∈ cell I k then 1 else 0 := by
  unfold bit
  split
  · exact Set.indicator_of_mem (show k ∈ {k | i ∈ cell I k} from ‹_›) _
  · exact Set.indicator_of_notMem (show k ∉ {k | i ∈ cell I k} from ‹_›) _

structure Axis (p : ℝ) (i : I) extends Tail (v i) p where
  other : ∀ j, j ≠ i → has (v j)

namespace Axis
variable {v} {i : I} (T : Axis v p i)

/-- Exact cell computation when slicing at an independent cut z. -/
theorem share_inf {z} (hz : T.has z) (k : Cells I) :
    share v (v i ⊓ z) k = share v z k * bit i k := by
  classical
  let h := Function.update v i ⊤
  let t := Function.update v i ⊥
  have hv (j) : T.Layers (v j) (h j) (t j) := by
    by_cases hj : j = i
    · subst j
      simpa [h,t] using T.self_layers
    · simpa [h,t,hj] using T.tail_layers (T.other j hj)
  have H n := T.layers_cut v h t hv n
  unfold share
  rw [((H _).inf (T.self_layers.inf (T.tail_layers hz))).mass_eq,
      ((H _).inf (T.self_layers.inf (T.tail_layers hz))).mass_eq,
      ((H _).inf (T.tail_layers hz)).mass_eq,
      ((H _).inf (T.tail_layers hz)).mass_eq, bit_eq]
  split
  · rw [cut_stutter_no t k i (by simp [t]) ‹_›]
    simp
  · rw [cut_stutter_yes h k i (by simp [h]) ‹_›]
    simp

include T

theorem share_eq (k) :
    share v (v i) k = share v ⊤ k * bit i k := by
  simpa using T.share_inf T.top k

theorem lower (z) :
    mass (v i ⊓ z) ≤ ∑ k, share v z k * bit i k := by
  classical
  rw [← sum_share v]
  refine sum_le_sum fun k _ => ?_
  rw [bit_eq]
  split
  · rw [mul_one]
    exact share_mono v inf_le_right k
  · refine (share_mono v inf_le_left k).trans ?_
    simp [T.share_eq, bit_eq, *]


theorem mean_zero {z} (hz : T.has z) :
    ∑ k, share v z k * (bit i k - p) = 0 := by
  simp_rw [mul_sub, ← T.share_inf hz]
  rw [sum_sub_distrib, ← sum_mul, sum_share, sum_share, T.measure hz]
  ring

theorem orthogonal {j} (S : Axis v p j) (hne : i ≠ j) :
    ∑ k, share v ⊤ k * ((bit i k - p) * (bit j k - p)) = 0 := by
  simp_rw [← mul_assoc, mul_sub (share ..), ← T.share_eq, sub_mul]
  rw [sum_sub_distrib, S.mean_zero (S.other i hne)]
  simp_rw [mul_right_comm _ p, ← sum_mul, S.mean_zero S.top, zero_mul, sub_self]

end Axis

end OAI.NumberTheory.Langlands.NFlag.Cube

