module
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Quotient.Pi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

variable {R : Type} [CommRing R] {M N : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {X Y Z : Submodule R M}

def rix (X Y : Submodule R M) : ℕ := X.toAddSubgroup.relIndex Y.toAddSubgroup

lemma rix_top (X : Submodule R M) :
    rix X ⊤ = Nat.card (M ⧸ X) :=
  X.toAddSubgroup.relIndex_top_right

lemma rix_mul (h : X ≤ Y) (k : Y ≤ Z) :
    rix X Y * rix Y Z = rix X Z :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ h k

lemma rix_comap (f : M →ₗ[R] N) (Y : Submodule R M) (X : Submodule R N) :
    rix (X.comap f) Y = rix X (Y.map f) :=
  X.toAddSubgroup.relIndex_comap f.toAddMonoidHom _

lemma rix_map (f : M →ₗ[R] N) (hf : Function.Injective f) (X Y : Submodule R M) :
    rix (X.map f) (Y.map f) = rix X Y :=
  AddSubgroup.relIndex_map_map_of_injective (f := f.toAddMonoidHom)
    X.toAddSubgroup Y.toAddSubgroup hf

lemma rix_one : rix X Y = 1 ↔ Y ≤ X := AddSubgroup.relIndex_eq_one

lemma rix_of_le (h : Y ≤ X) : rix X Y = 1 := rix_one.mpr h

lemma rix_inf (X Y : Submodule R M) : rix (X ⊓ Y) Y = rix X Y :=
  AddSubgroup.inf_relIndex_right X.toAddSubgroup Y.toAddSubgroup

lemma rix_sup (X Y : Submodule R M) : rix X (X ⊔ Y) = rix X Y := by
  rw [rix, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left, rix]

lemma rix_sup_congr {Z : Submodule R M}
    (h : X ⊔ Y = X ⊔ Z) : rix X Y = rix X Z :=
  (rix_sup ..).symm.trans (h ▸ rix_sup ..)

lemma rix_congr {Z : Submodule R M} (h : ∀ x ∈ Y, x ∈ X ↔ x ∈ Z) :
    rix X Y = rix Z Y := by
  rw [← rix_inf, ← rix_inf Z]
  congr 1
  ext x
  exact and_congr_left (h x)

lemma rix_span {Z : Submodule R M}
    (h : Y ≤ X ⊔ Z) (k : Z ≤ X ⊔ Y) : rix X Y = rix X Z :=
  rix_sup_congr (le_antisymm (sup_le le_sup_left h) (sup_le le_sup_left k))

lemma rix_via (f : M →ₗ[R] N) {X' Y' : Submodule R N}
    (ker : ∀ x ∈ Y, x ∈ X ↔ f x ∈ X')
    (into : ∀ x ∈ Y, f x ∈ Y')
    (onto : ∀ y ∈ Y', ∃ x ∈ Y, y - f x ∈ X') :
    rix X Y = rix X' Y' := by
  rw [rix_congr (Z := X'.comap f) ker, rix_comap]
  refine rix_span ((Submodule.map_le_iff_le_comap.mpr into).trans le_sup_right) ?_
  intro y hy
  obtain ⟨x,hx,h⟩ := onto y hy
  exact Submodule.mem_sup.mpr ⟨_,h,_,⟨x,hx,rfl⟩,sub_add_cancel ..⟩

variable {ι : Type}

lemma rix_slice (X Y : Submodule R M) : rix (X.comap Y.subtype) ⊤ = rix X Y := by
  rw [rix_comap, Submodule.map_top, Submodule.range_subtype]

lemma rix_pi [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (X Y : ∀ i, Submodule R (V i)) :
    rix (Submodule.pi Set.univ X) (Submodule.pi Set.univ Y) =
      ∏ i, rix (X i) (Y i) := by
  classical
  simp_rw [← rix_slice _ (Y _)]
  let Z i := (X i).comap (Y i).subtype
  simp_rw [rix_top, ← Nat.card_pi]
  rw [← Nat.card_congr (Submodule.quotientPi Z).toEquiv, ← rix_top]
  symm
  refine rix_via (LinearMap.piMap (fun i => (Y i).subtype)) (fun x _ => Iff.rfl)
    (fun x _ i _ => (x i).2) ?_
  intro y hy
  exact ⟨fun i => ⟨y i, hy _ (Set.mem_univ i)⟩, trivial,
    show y - y ∈ _ by rw [sub_self]; exact zero_mem _⟩

/-- Lane power -/
def lanes (ι : Type) (X : Submodule R M) : Submodule R (ι → M) :=
  Submodule.pi Set.univ (fun _ => X)

lemma mem_lanes {x : ι → M} : x ∈ lanes ι X ↔ ∀ i, x i ∈ X := by
  simp [lanes, Submodule.mem_pi]

lemma lanes_mono (ι : Type) (h : X ≤ Y) : lanes ι X ≤ lanes ι Y :=
  fun _ hx i hi => h (hx i hi)

lemma rix_lanes (ι : Type) [Finite ι] (X Y : Submodule R M) :
    rix (lanes ι X) (lanes ι Y) = rix X Y ^ Nat.card ι := by
  let := Fintype.ofFinite ι
  simp [lanes, rix_pi, Nat.card_eq_fintype_card]


lemma rix_ne_zero_trans (h : rix X Y ≠ 0) (k : rix Y Z ≠ 0) : rix X Z ≠ 0 :=
  AddSubgroup.relIndex_ne_zero_trans h k

lemma rix_ne_zero {A B : Submodule R M} (h : rix X Y ≠ 0) (a : X ≤ A) (b : B ≤ Y) :
    rix A B ≠ 0 :=
  rix_ne_zero_trans (rix_of_le a ▸ one_ne_zero) <|
    rix_ne_zero_trans h (rix_of_le b ▸ one_ne_zero)

lemma rix_le {A B : Submodule R M} (h : rix X Y ≠ 0) (a : X ≤ A) (b : B ≤ Y) :
    rix A B ≤ rix X Y :=
  le_trans (AddSubgroup.relIndex_le_of_le_right b (rix_ne_zero h a le_rfl)) <|
    AddSubgroup.relIndex_le_of_le_left a h

end OAI.NumberTheory.RankCircuits.WPrism
