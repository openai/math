module
public import OAI.NumberTheory.RankCircuits.Flags.Grain

/-!
# Cells of a grain

A cell is the half-open interval (left,right].
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA.Grain
open Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} (s : Grain G) {x t : ℝˢ}

@[internal] def cellPred : IPred s.index :=
  ★[w := opack s.weight,l := s.lo](fun i => l < w i)

@[internal] def cell := ISub s.cellPred

instance : G.Small s.cell := by unfold cell; infer_instance

@[internal] def right (i : s.cell) := s.weight (ival i)

@[internal] def left (i : s.cell) : ℝˢ :=
  ★[p := s.points,r := s.right i](high (p.filter (· < r)))

variable (i : s.cell)

@[simp] theorem right_mem : s.right i ∈ s := weight_mem _

theorem lo_lt_right : s.lo < s.right i := by standardize; exact i.2

theorem left_spec : s.left i ∈ s ∧ s.left i < s.right i ∧
    ∀ y ∈ s, y < s.right i → y ≤ s.left i := by
  have h := s.lo_mem
  have k := s.lo_lt_right i
  standardize with h k
  rw [high,dite_eq_left ⟨_,Finset.mem_filter.mpr ⟨h,k⟩⟩, ← and_assoc]
  exact ⟨Finset.mem_filter.mp (Finset.max'_mem ..),
    fun _ hy c => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy,c⟩)⟩

@[simp] theorem left_mem : s.left i ∈ s := (s.left_spec i).1

theorem left_lt_right : s.left i < s.right i := (s.left_spec i).2.1

theorem lo_le_left : s.lo ≤ s.left i := lo_le (s.left_mem i)
theorem right_le_hi : s.right i ≤ s.hi := le_hi (s.right_mem i)

theorem left_mod : G.Mod (s.left i) := s.mod (s.left_mem i)
theorem right_mod : G.Mod (s.right i) := s.mod (s.right_mem i)

@[trop_trigger left, trop_trigger right] theorem cell_bounds :
    s.lo ≤ s.left i ∧ s.left i < s.right i ∧ s.right i ≤ s.hi :=
  ⟨s.lo_le_left i,s.left_lt_right i,s.right_le_hi i⟩

theorem right_injective : Function.Injective s.right := by
  intro a b h
  standardize with h
  exact Subtype.ext (Subtype.ext h)

@[internal, trop_unfold] def width := s.right i - s.left i

def mass : G.R := G.res (s.right i) - G.res (s.left i)

theorem mass_nonneg : 0 ≤ s.mass i := by unfold mass; rtrop

theorem mass_eq : s.mass i = G.res (s.width i) := by unfold mass; rtrop

@[legal] theorem legal_mass : Legal (@mass G) := by
  change Legal (fun (r : Grain G) (j : r.cell) =>
    G.res' _ (r.right_mod j) - G.res' _ (r.left_mod j))
  legal

@[internal, trop_unfold] def Has (t : ℝˢ) := s.left i < t ∧ t ≤ s.right i

@[internal, trop_unfold] def Inside (t : ℝˢ) := s.lo < t ∧ t ≤ s.hi

@[simp] theorem has_right : s.Has i (s.right i) := ⟨s.left_lt_right i,le_rfl⟩

variable {s i}

theorem le_left (hx : x ∈ s) (h : x < s.right i) : x ≤ s.left i :=
  (s.left_spec i).2.2 _ hx h

theorem right_le (hx : x ∈ s) (h : s.left i < x) : s.right i ≤ x :=
  le_of_not_gt fun k => not_le.mpr h (le_left hx k)

theorem Has.inside (h : s.Has i t) : s.Inside t := by trop

theorem Has.ceil (h : s.Has i t) : s.ceil t = s.right i :=
  le_antisymm (ceil_le (s.right_mem _) h.2)
    (right_le (ceil_mem h.inside.2) (h.1.trans_le (le_ceil h.inside.2)))

theorem Has.lt (h : s.Has i t) {j : s.cell} (k : s.Has j x)
    (l : s.right i < s.right j) : t < x :=
  (h.2.trans (le_left (s.right_mem i) l)).trans_lt k.1

theorem Has.mono (h : s.Has i t) {j : s.cell} (k : s.Has j x) (l : t ≤ x) :
    s.right i ≤ s.right j := le_of_not_gt fun r => not_le.mpr (k.lt h r) l

theorem Has.unique (h : s.Has i t) {j : s.cell} (k : s.Has j t) :
    i = j := s.right_injective (h.ceil.symm.trans k.ceil)

@[internal] def cellAt (s : Grain G) (t) (h : s.Inside t) : s.cell :=
  have w := ceil_mem h.2
  have r := h.1.trans_le (le_ceil h.2)
  ★[a := s.ceil t](⟨⟨a,w⟩,r⟩)

@[legal] theorem legal_cellAt : Legal (@cellAt G) := by unfold cellAt; legal

theorem right_cellAt (h : s.Inside t) : s.right (s.cellAt t h) = s.ceil t := by
  standardize; rfl

theorem has_of_right (e : s.right i = s.ceil t) (h : s.Inside t) : s.Has i t :=
  ⟨lt_of_not_ge fun r =>
    not_le.mpr (s.left_lt_right i) (e.trans_le (ceil_le (s.left_mem i) r)),
   (le_ceil h.2).trans e.ge⟩

@[simp] theorem has_cellAt (h : s.Inside t) : s.Has (s.cellAt t h) t :=
  has_of_right (right_cellAt h) h

theorem Has.cellAt (h : s.Has i t) : s.cellAt t h.inside = i :=
  (has_cellAt _).unique h

theorem Inside.exists_has (h : s.Inside t) : ∃ i, s.Has i t := ⟨_,has_cellAt h⟩

/-- Cases according to range, with cell index in the inside case. -/
theorem cases (s : Grain G) (t : ℝˢ) :
    t ≤ s.lo ∨ s.hi < t ∨ ∃ i, s.Has i t :=
  or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k =>
    Inside.exists_has ⟨not_le.mp h,not_lt.mp k⟩

end OAI.NumberTheory.RankCircuits.NSA.Grain
