module

public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs

/-!
# The Ainf gap in v_p units

Interface for the annular lattices and jets. Length is available for all submodules;
no smallness hypothesis.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index

open ArithmeticGeometry.Langlands

abbrev Plane (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (AinfC p) M] :=
  Submodule (AinfC p) M

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]

def gap (X Y : Plane p M) : ℝ≥0∞ :=
  boxOut p X Y / ENNReal.ofReal (Real.log p)

/-- Elementary length laws. -/
class Laws : Prop where
  zero {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
    {X Y : Plane p M} : X ≤ Y → gap X Y = 0
  trans {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
    {X Y Z : Plane p M} : Z ≤ Y → Y ≤ X → gap X Z = gap X Y + gap Y Z
  sup {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
    (X Y : Plane p M) : gap (X ⊔ Y) Y = gap X Y
  inf {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
    (X Y : Plane p M) : gap X (X ⊓ Y) = gap X Y
  map_le {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
    {N : Type} [AddCommGroup N] [Module (AinfC p) N]
    (f : M →ₗ[AinfC p] N) (X Y : Plane p M) : gap (X.map f) (Y.map f) ≤ gap X Y
  comap_le {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
    {N : Type} [AddCommGroup N] [Module (AinfC p) N]
    (f : M →ₗ[AinfC p] N) (X Y : Plane p N) : gap (X.comap f) (Y.comap f) ≤ gap X Y

namespace gap

variable [Laws] {X Y Z W : Plane p M} {f : M →ₗ[AinfC p] N}

lemma left (h : X ≤ Z) (Y) : gap X Y ≤ gap Z Y := by
  rw [←Laws.sup X, ←Laws.sup Z, Laws.trans le_sup_right (sup_le_sup h (le_refl Y))]
  exact le_add_self

lemma right (X) (h : Y ≤ Z) : gap X Z ≤ gap X Y := by
  rw [←Laws.inf X Z, ←Laws.inf X Y, Laws.trans (inf_le_inf (le_refl X) h) inf_le_left]
  exact le_self_add

lemma mono (h : X ≤ Z) (k : W ≤ Y) : gap X Y ≤ gap Z W :=
  (left h Y).trans (right Z k)

lemma of_le_inf (h : X ⊓ Y ≤ Z) : gap X Z ≤ gap X Y := by
  rw [←Laws.inf X Y]; exact right X h

lemma of_le_sup (h : X ≤ Z ⊔ Y) : gap X Y ≤ gap Z Y := by
  rw [←Laws.sup Z Y]; exact left h Y

lemma cut (h : Y ≤ X) (Z : Plane p M) (l : Y ≤ Z) :
    gap X Y = gap X Z + gap (X ⊓ Z) Y := by
  rw [Laws.trans (le_inf h l) inf_le_left, Laws.inf]

lemma slice (h : Y ≤ X) (Z : Plane p M) :
    gap X Y = gap X (Y ⊔ Z) + gap (X ⊓ Z) Y := by
  rw [cut h (Y ⊔ Z) le_sup_left]
  rw [inf_comm X, sup_inf_assoc_of_le _ h, inf_comm Z, sup_comm Y (X ⊓ Z), Laws.sup]

lemma inf_slice (h : Y ≤ X) (Z : Plane p M) :
    gap X Y = gap X (Y ⊔ Z) + gap (X ⊓ Z) (Y ⊓ Z) := by
  rw [slice h Z, ←Laws.inf (X ⊓ Z) (Y ⊓ Z), ←inf_assoc, inf_right_comm _ Y Z,
    inf_assoc X Z Z, inf_idem, Laws.inf]

lemma triangle (X Y Z : Plane p M) : gap X Z ≤ gap X Y + gap Y Z := by
  rw [←Laws.sup X Z, slice le_sup_right Y]
  refine add_le_add ?_ (left inf_le_right Z)
  rw [←Laws.sup _ (Z ⊔ Y), sup_assoc, ←sup_assoc Z Z, sup_idem, Laws.sup]
  exact right X le_sup_right

/-- Projection formula. -/
lemma projection (X : Plane p M) (Y : Plane p N) (f : M →ₗ[AinfC p] N) :
    gap (X.map f) Y = gap X (Y.comap f) :=
  le_antisymm ((right _ (Submodule.map_comap_le f _)).trans (Laws.map_le ..))
    ((left (Submodule.le_comap_map _ _) _).trans (Laws.comap_le ..))

omit [Laws] in
lemma comap_conv (f : M →ₗ[AinfC p] N) (X : Plane p M) (V : Plane p N) :
    (X.map f ⊔ V).comap f = X ⊔ V.comap f := by
  simpa only [Submodule.map_sup, sup_assoc, sup_eq_right.mpr (Submodule.map_comap_le f _)] using
    (Submodule.comap_map_sup_of_comap_le
      (show V.comap f ≤ X ⊔ V.comap f from le_sup_right))

lemma image_conv (f : M →ₗ[AinfC p] N) (X Y : Plane p M) (V : Plane p N) :
    gap (X.map f ⊔ V) (Y.map f ⊔ V) = gap X (Y ⊔ V.comap f) := by
  rw [←Laws.sup _ (Y.map f ⊔ V), sup_assoc, sup_eq_right.mpr le_sup_right, Laws.sup,
    projection, comap_conv]

lemma push_conv {V : Plane p N} (h : Y ≤ X) :
    gap X Y = gap (X.map f ⊔ V) (Y.map f ⊔ V) +
      gap (X ⊓ V.comap f) (Y ⊓ V.comap f) := by
  rw [image_conv]
  exact inf_slice h _

lemma push (f : M →ₗ[AinfC p] N) (h : Y ≤ X) :
    gap X Y = gap (X.map f) (Y.map f) +
      gap (X ⊓ f.ker) (Y ⊓ f.ker) := by
  simpa using push_conv (V:=⊥) (f:=f) h

lemma image (h : Y ≤ X) (k : X ⊓ f.ker ≤ Y) :
    gap (X.map f) (Y.map f) = gap X Y := by
  rw [push f h, Laws.zero (le_inf k inf_le_right), add_zero]

lemma injective (h : Function.Injective f) (X Y : Plane p M) :
    gap (X.map f) (Y.map f) = gap X Y := by
  rw [projection, Submodule.comap_map_eq_of_injective h]

lemma preimage {X Y : Plane p N} (h : X ≤ f.range ⊔ Y) (k : Y ≤ X) :
    gap (X.comap f) (Y.comap f) = gap X Y := by
  rw [←projection, Submodule.map_comap_eq]
  apply le_antisymm (left inf_le_right _)
  apply of_le_sup
  rw [sup_comm _ Y, ←sup_inf_assoc_of_le _ k, sup_comm Y]
  exact le_inf h le_rfl

/-- Defective projection onto a jet ambient with kernel ideal `V` already
included in the test. The unobservable length term is independent of `K`. -/
theorem jet (f : M →ₗ[AinfC p] N) (h : Y ≤ X) {K V : Plane p N} (k : V ≤ K) :
    gap (X ⊓ K.comap f) (Y ⊓ K.comap f) =
      gap ((X.map f ⊔ V) ⊓ K) ((Y.map f ⊔ V) ⊓ K) +
      gap (X ⊓ V.comap f) (Y ⊓ V.comap f) := by
  rw [push_conv (V:=V) (f:=f) (inf_le_inf h le_rfl), ←Submodule.map_inf_eq_map_inf_comap,
    ←Submodule.map_inf_eq_map_inf_comap, inf_assoc, inf_assoc, inf_eq_right.mpr (Submodule.comap_mono k)]
  have e (W : Plane p N) : W ⊓ K ⊔ V = (W ⊔ V) ⊓ K := by
    rw [sup_comm W, sup_inf_assoc_of_le _ k, sup_comm]
  rw [e, e]

end gap

variable {I : Type}

/-- Product plane on cells. -/
def cells (X : I → Plane p M) : Plane p (I → M) := Submodule.pi Set.univ X

@[simp]
lemma mem_cells {X : I → Plane p M} {x} : x ∈ cells X ↔ ∀ i, x i ∈ X i := by
  simp [cells, Submodule.mem_pi]

lemma cells_mono {X Y : I → Plane p M} (h : X ≤ Y) : cells X ≤ cells Y :=
  fun _ hx => mem_cells.mpr fun i => h i (mem_cells.mp hx i)

lemma cells_inf (X Y : I → Plane p M) :
    cells (X ⊓ Y) = cells X ⊓ cells Y := by
  ext x; simp [forall_and]

lemma cells_sup (X Y : I → Plane p M) :
    cells (X ⊔ Y) = cells X ⊔ cells Y := by
  apply le_antisymm _ (sup_le (cells_mono le_sup_left) (cells_mono le_sup_right))
  intro x hx
  choose a ha b hb e using fun i => Submodule.mem_sup.mp (mem_cells.mp hx i)
  exact Submodule.mem_sup.mpr ⟨a, mem_cells.mpr ha, b, mem_cells.mpr hb, funext e⟩

lemma cells_proj (X : I → Plane p M) (i) :
    (cells X).map (LinearMap.proj i) = X i := by
  classical
  ext x
  refine ⟨?_, fun h => ⟨Pi.single i x, mem_cells.mpr (fun j => ?_), by simp⟩⟩
  · rintro ⟨_, hy, rfl⟩; exact mem_cells.mp hy i
  · by_cases k : j = i
    · subst j; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne k]
      exact Submodule.zero_mem _

variable [Laws]

lemma gap_site {X Y : I → Plane p M} (h : Y ≤ X) (i) (k : ∀ j, j ≠ i → X j = Y j) :
    gap (cells X) (cells Y) = gap (X i) (Y i) := by
  rw [←cells_proj X i, ←cells_proj Y i, gap.image (cells_mono h)]
  rintro x ⟨hx, h0⟩
  refine mem_cells.mpr fun j => ?_
  by_cases e : j = i
  · rw [e, show x i = 0 from h0]; exact Submodule.zero_mem _
  · rw [←k j e]; exact mem_cells.mp hx _

lemma gap_sites {X Y : I → Plane p M} (h : Y ≤ X) (s : Finset I)
    (k : ∀ i, i ∉ s → X i = Y i) : gap (cells X) (cells Y) = ∑ i ∈ s, gap (X i) (Y i) := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [show X = Y from funext fun i => k i (by simp), Laws.zero le_rfl, Finset.sum_empty]
  | @insert i s hi ih =>
    let Z j := if j = i then Y j else X j
    have l : Y ≤ Z := fun j => by unfold Z; split; rfl; exact h j
    have r : Z ≤ X := fun j => by unfold Z; split; exact h j; rfl
    have eq j (e : j ∉ s) : Z j = Y j := by
      dsimp [Z]; split_ifs with f; rfl
      exact k j (by simpa [f] using e)
    rw [Laws.trans (cells_mono l) (cells_mono r), ih l eq,
      gap_site r i (fun j hj => (ite_eq_right hj).symm), eq i hi, Finset.sum_insert hi]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [show Z j = X j from ite_eq_right (ne_of_mem_of_not_mem hj hi)]

theorem gap_cells [Fintype I] (X Y : I → Plane p M) :
    gap (cells X) (cells Y) = ∑ i, gap (X i) (Y i) := by
  rw [←Laws.inf, ←cells_inf, gap_sites inf_le_left Finset.univ (by simp)]
  simp [Laws.inf]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index
