module

public import OAI.NumberTheory.Langlands.LMS.Mix.Fiber
import OAI.NumberTheory.Langlands.LMSStable

/-!
# Direct sums of grade slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}
  {S : LMS C}

namespace Fiber

variable {x : Fiber S g X} {y : Fiber S g Y} {z : Fiber S g (bip X Y)}

structure Pair (x : Fiber S g X) (y : Fiber S g Y) (z : Fiber S g (bip X Y)) : Prop where
  fst : z.Arr bip.fst x
  snd : z.Arr bip.snd y
  inl : x.Arr bip.inl z
  inr : y.Arr bip.inr z

theorem Pair.le (h : Pair x y z) {w} (k : Pair x y w) : z ≤ w := by
  rw [← arr_id, ← bip.total]
  exact (h.fst.seq k.inl).add (h.snd.seq k.inr)

theorem Pair.unique (h : Pair x y z) {w} (k : Pair x y w) : z = w :=
  le_antisymm (h.le k) (k.le h)

theorem pair_both (p : Part g X A) (q : Part g Y B)
    (h : read S (p.sum q) z = S.sum (p.same q) (read S p x) (read S q y)) :
    Pair x y z where
  fst := by rw [arr_iff (p.sum q) p, Part.sum_fst, h]; exact S.stable_fst ..
  snd := by rw [arr_iff (p.sum q) q, Part.sum_snd, h]; exact S.stable_snd ..
  inl := by rw [arr_iff p (p.sum q), Part.sum_inl, h]; exact S.stable_inl ..
  inr := by rw [arr_iff q (p.sum q), Part.sum_inr, h]; exact S.stable_inr ..

theorem pair_left (p : Part g X A) (hy : g ∉ supp Y)
    (h : read S (p.left hy) z = read S p x) : Pair x y z where
  fst := by rw [arr_iff (p.left hy) p, Part.left_fst, h]; exact S.stable_aid_refl ..
  snd := arr_right hy
  inl := by rw [arr_iff p (p.left hy), Part.left_inl, h]; exact S.stable_aid_refl ..
  inr := arr_left hy

theorem pair_right (q : Part g Y B) (hx : g ∉ supp X)
    (h : read S (q.right hx) z = read S q y) : Pair x y z where
  fst := arr_right hx
  snd := by rw [arr_iff (q.right hx) q, Part.right_snd, h]; exact S.stable_aid_refl ..
  inl := arr_left hx
  inr := by rw [arr_iff q (q.right hx), Part.right_inr, h]; exact S.stable_aid_refl ..

theorem exists_pair (x : Fiber S g X) (y : Fiber S g Y) : ∃ z, Pair x y z := by
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx <;>
    rcases cases_part Y g with ⟨_, ⟨q⟩⟩ | hy
  · exact ⟨_, pair_both p q (OrderIso.apply_symm_apply ..)⟩
  · exact ⟨_, pair_left p hy (OrderIso.apply_symm_apply ..)⟩
  · exact ⟨_, pair_right q hx (OrderIso.apply_symm_apply ..)⟩
  · exact ⟨0, arr_right hx, arr_right hy, arr_left hx, arr_left hy⟩

def pair (x : Fiber S g X) (y : Fiber S g Y) : Fiber S g (bip X Y) :=
  (exists_pair x y).choose

variable (x y)

theorem isPair : Pair x y (pair x y) := (exists_pair x y).choose_spec

theorem read_pair (p : Part g X A) (q : Part g Y B) :
    read S (p.sum q) (pair x y) = S.sum (p.same q) (read S p x) (read S q y) := by
  rw [(isPair x y).unique (pair_both p q (OrderIso.apply_symm_apply ..))]
  exact OrderIso.apply_symm_apply ..

theorem read_pair_left (p : Part g X A) (hy : g ∉ supp Y) :
    read S (p.left hy) (pair x y) = read S p x := by
  rw [(isPair x y).unique (pair_left p hy (OrderIso.apply_symm_apply ..))]
  exact OrderIso.apply_symm_apply ..

theorem read_pair_right (q : Part g Y B) (hx : g ∉ supp X) :
    read S (q.right hx) (pair x y) = read S q y := by
  rw [(isPair x y).unique (pair_right q hx (OrderIso.apply_symm_apply ..))]
  exact OrderIso.apply_symm_apply ..

theorem val_pair : (pair x y).val = x.val + y.val := by
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx <;>
    rcases cases_part Y g with ⟨_, ⟨q⟩⟩ | hy
  · rw [val_eq (p.sum q), read_pair, val_eq p, val_eq q, S.rk_sum]
  · rw [val_eq (p.left hy), read_pair_left, val_eq p, val_off hy, add_zero]
  · rw [val_eq (q.right hx), read_pair_right, val_off hx, val_eq q, zero_add]
  · rw [val_off (by simp [mem_supp_bip, hx, hy]), val_off hx, val_off hy, zero_add]

theorem pair_left_surj (hy : g ∉ supp Y) : Function.Surjective (pair · y : Fiber S g X → _) := by
  intro z
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx
  · refine ⟨(read S p).symm (read S (p.left hy) z), (read S (p.left hy)).injective ?_⟩
    rw [read_pair_left, OrderIso.apply_symm_apply]
  · exact ⟨0, (sub (by simp [mem_supp_bip, hx, hy])).elim ..⟩

theorem pair_right_surj (hx : g ∉ supp X) : Function.Surjective (pair x : Fiber S g Y → _) := by
  intro z
  rcases cases_part Y g with ⟨_, ⟨q⟩⟩ | hy
  · refine ⟨(read S q).symm (read S (q.right hx) z), (read S (q.right hx)).injective ?_⟩
    rw [read_pair_right, OrderIso.apply_symm_apply]
  · exact ⟨0, (sub (by simp [mem_supp_bip, hx, hy])).elim ..⟩

variable {x y}

theorem pair_sep (h : Sep X Y) (z : Fiber S g (bip X Y)) : ∃ x y, pair x y = z := by
  by_cases hx : g ∈ supp X
  · obtain ⟨x, he⟩ := pair_left_surj 0 (sep_iff.mp h g hx) z
    exact ⟨x, 0, he⟩
  · exact ⟨0, pair_right_surj 0 hx z⟩

theorem interval {x'} (h : pair x y ≤ z) (h' : z ≤ pair x' y) : ∃ t, pair t y = z := by
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx
  · rcases cases_part Y g with ⟨_, ⟨q⟩⟩ | hy
    · rw [← (read S (p.sum q)).le_iff_le, read_pair] at h h'
      obtain ⟨t, ht⟩ := S.sum_interval _ h h'
      refine ⟨(read S p).symm t, (read S (p.sum q)).injective ?_⟩
      rw [read_pair, OrderIso.apply_symm_apply, ht]
    · exact pair_left_surj y hy z
  · rw [(sub hx).elim x' x] at h'
    exact ⟨x, h.antisymm h'⟩

omit [Rows.Mixable C] in
theorem shear_iso (p : Part g X A) :
    (p.sum p).iso (p.sum p) (bip.shear (aid X)) = Row.Iso.shear .rfl (aid A.obj) := by
  apply Row.Iso.ext
  change (p.sum p).map (p.sum p) _ = (bip.shear (aid A.obj)).hom
  apply bip.ext_in
  · rw [bip.shear_hom_fst, ← p.sum_fst p, ← Part.map_seq, bip.shear_hom_fst]
  · rw [bip.shear_hom_snd, Mor.seq_aid, ← p.sum_snd p, ← Part.map_seq, bip.shear_hom_snd,
      Mor.seq_aid, Part.map_add, Part.sum_fst]

def diff (x y : Fiber S g X) : ℝ := x.val - (x ⊓ y).val

theorem diff_eq (p : Part g X A) (x y : Fiber S g X) :
    x.diff y = A.dim * gap (read S p x) (read S p y) := by
  rw [diff, val_eq p, val_eq p, map_inf, gap, mul_sub]

theorem diff_off (hx : g ∉ supp X) (x y : Fiber S g X) : x.diff y = 0 := by
  rw [diff, val_off hx, val_off hx, sub_self]

theorem shear (x y : Fiber S g X) :
    (tr (bip.shear (aid X)) (pair x y)).diff (pair x y) = x.diff y := by
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx
  · rw [diff_eq (p.sum p), diff_eq p, read_tr (p.sum p), shear_iso, read_pair,
      Row.dim_sum, ← mul_two, mul_assoc, S.gap_shear]
  · rw [diff_off hx, diff_off (by simp [mem_supp_bip, hx])]

end Fiber
end OAI.NumberTheory.Langlands.LMS.Mix
