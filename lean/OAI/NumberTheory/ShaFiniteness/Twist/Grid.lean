module

public import OAI.NumberTheory.ShaFiniteness.Twist.Hull
public import OAI.NumberTheory.ShaFiniteness.Green.Defined
public import OAI.NumberTheory.RankCircuits.EC.Job
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Division fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits.EC Module IntermediateField

def gridField (E : Geo) (m : ℕ) : Amb :=
  adjoin ℚ (E.T.x '' grid m ∪ E.T.y '' grid m)

variable {E : Geo} {K : Amb} {m n : ℕ}

lemma gridField_le : gridField E m ≤ K ↔ grid m ≤ Defined E K := by
  rw [gridField, adjoin_le_iff, Set.union_subset_iff,
    Set.image_subset_iff, Set.image_subset_iff]
  simp [Set.subset_def, SetLike.le_def, mem_defined, forall_and]

lemma grid_defined (E : Geo) (m : ℕ) : grid m ≤ Defined E (gridField E m) :=
  gridField_le.mp le_rfl

lemma gridField_mono (h : m ∣ n) : gridField E m ≤ gridField E n :=
  gridField_le.mpr ((grid_mono h).trans (grid_defined _ _))

lemma fixes_gridField {g} : Fixes g (gridField E m) ↔ ∀ P ∈ grid m, E.auto g P = P := by
  refine ⟨fun h P hp => grid_defined E m hp g h, fun h => ?_⟩
  rw [gridField, fixes_adjoin]
  rintro _ (⟨P,hp,rfl⟩ | ⟨P,hp,rfl⟩)
  · rw [← E.auto_x, h _ hp]
  · rw [← E.auto_y, h _ hp]

variable (E m) [NeZero m]

instance : NumberField (gridField E m) := by
  have hf : (grid m : Set Pt).Finite := inferInstanceAs (Finite (Grid m))
  refine numberField_adjoin ((hf.image _).union (hf.image _)) ?_
  rintro _ (⟨P,hp,rfl⟩ | ⟨P,hp,rfl⟩)
  · exact (mem_defined.mp (grid_algebraic E m hp)).1
  · exact (mem_defined.mp (grid_algebraic E m hp)).2

open Matrix

lemma finrank_gridField_dvd :
    finrank ℚ (gridField E m) ∣ Nat.card (GL (Fin 2) (ZMod m)) := by
  let V := Fin 2 → ZMod m
  let e : V ≃+ Grid m :=
    (LinearEquiv.finTwoArrow (ZMod m) (ZMod m)).toAddEquiv.trans Grid.ofPair
  let a (g : AutC) : Grid m ≃+ Grid m :=
    { (E.auto g).toEquiv.subtypeEquiv (fun _ => (E.auto_grid g).symm) with
      map_add' := fun x y => Subtype.ext (map_add (E.auto g) x.val y.val) }
  let f (g : AutC) : V ≃+ V := e.trans ((a g).trans e.symm)
  let F (g : AutC) : V ≃ₗ[ZMod m] V := { f g with map_smul' := ZMod.map_smul (f g) }
  have hF (g x) : (e (F g x)).val = E.auto g (e x) :=
    congrArg Subtype.val (e.apply_symm_apply (a g (e x)))
  let ρ := MonoidHom.mk' F (by
    intro g h
    apply LinearEquiv.ext
    intro x
    refine e.injective (Subtype.ext ?_)
    change (e (F (g*h) x)).val = (e (F g (F h x))).val
    rw [hF, hF, hF, E.auto_mul])
  have ker : ρ.ker = fixer (gridField E m) := by
    ext g
    rw [MonoidHom.mem_ker, mem_fixer, fixes_gridField]
    change F g = 1 ↔ _
    constructor
    · intro h P hp
      simpa [h] using (hF g (e.symm ⟨P,hp⟩)).symm
    · intro h
      apply LinearEquiv.ext
      intro x
      exact e.injective (Subtype.ext ((hF g x).trans (h _ (e x).property)))
  let b : GL (Fin 2) (ZMod m) ≃* (V ≃ₗ[ZMod m] V) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  rw [← index_fixer, ← ker, Subgroup.index_ker, Nat.card_congr b.toEquiv]
  exact ρ.range.card_subgroup_dvd_card

lemma finrank_gridField_le : finrank ℚ (gridField E m) ≤ m ^ 4 := by
  apply (Nat.le_of_dvd Nat.card_pos (finrank_gridField_dvd E m)).trans
  apply (Nat.card_le_card_of_injective _ Units.val_injective).trans
  change Nat.card (Fin 2 → Fin 2 → ZMod m) ≤ _
  simp [Nat.card_eq_fintype_card, ← pow_mul, ZMod.card]

instance : IsGalois ℚ (gridField E m) := by
  apply isGalois_of_conj
  intro g f hf
  apply fixes_gridField.mpr
  intro P hp
  rw [E.auto_mul, E.auto_mul,
    fixes_gridField.mp hf _ ((E.auto_grid g).mpr hp), E.auto_inv, AddEquiv.symm_apply_apply]

end OAI.NumberTheory.ShaFiniteness
