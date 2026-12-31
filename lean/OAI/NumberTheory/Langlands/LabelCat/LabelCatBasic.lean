module

public import OAI.NumberTheory.Langlands.LabelCat

/-!
# Basic API for labelled categories

* `L.mor_induction hX hY`
* `L.lift hX hY` to define additive maps out of a Hom between pures
* `L.singleIso`
* `L.aug hX hY`: augmentation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LabelCat

open scoped Ac
open SG

variable {C : Ac} [Tensor C] {G : SG} (L : LabelCat C G)
variable {X X' Y Y' Z : L.cat}

section
variable (hX : L.Pure X) (hY : L.Pure Y)

@[simp]
theorem decode_single (g : GA (L.lab X) (L.lab Y)) (f : Mor (L.base X) (L.base Y)) :
    L.decode hX hY (L.single hX hY g f) = Finsupp.single g f :=
  (L.decode hX hY).apply_symm_apply (Finsupp.single g f)

theorem single_injective (g : GA (L.lab X) (L.lab Y)) :
    Function.Injective (L.single hX hY g) :=
  (L.decode hX hY).symm.injective.comp (Finsupp.single_injective g)

@[elab_as_elim]
theorem mor_induction {motive : Mor X Y → Prop} (a : Mor X Y)
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (single : ∀ g f, motive (L.single hX hY g f)) : motive a := by
  obtain ⟨m, rfl⟩ := (L.decode hX hY).symm.surjective a
  induction m using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | single g f => exact single g f

variable {M : Type*} [AddCommMonoid M]

def lift (φ : GA (L.lab X) (L.lab Y) → Mor (L.base X) (L.base Y) →+ M) :
    Mor X Y →+ M :=
  (Finsupp.liftAddHom φ).comp (L.decode hX hY).toAddMonoidHom

@[simp]
theorem lift_single (φ : GA (L.lab X) (L.lab Y) → Mor (L.base X) (L.base Y) →+ M)
    (g : GA (L.lab X) (L.lab Y)) (f : Mor (L.base X) (L.base Y)) :
    L.lift hX hY φ (L.single hX hY g f) = φ g f := by
  change Finsupp.liftAddHom φ (L.decode hX hY _) = _
  rw [decode_single, Finsupp.liftAddHom_apply_single]

/-- Augmentation, i.e. sum all coefficients. -/
def aug : Mor X Y →+ Mor (L.base X) (L.base Y) :=
  L.lift hX hY fun _ => AddMonoidHom.id _

@[simp]
theorem aug_single (g : GA (L.lab X) (L.lab Y)) (f : Mor (L.base X) (L.base Y)) :
    L.aug hX hY (L.single hX hY g f) = f :=
  L.lift_single hX hY (fun _ => AddMonoidHom.id _) g f

end

variable [L.Law]

def singleIso (hX : L.Pure X) (hY : L.Pure Y)
    (g : GA (L.lab X) (L.lab Y)) (f : IsoA (L.base X) (L.base Y)) :
    IsoA X Y where
  hom := L.single hX hY g f.hom
  inv := L.single hY hX g.inv f.inv
  hom_inv := by rw [single_seq, GA.seq_inv, f.hom_inv, ← aid_eq]
  inv_hom := by rw [single_seq, GA.inv_seq, f.inv_hom, ← aid_eq]

@[simp]
theorem aug_aid (hX : L.Pure X) : L.aug hX hX (aid _) = aid _ := by
  rw [aid_eq hX, aug_single]

theorem aug_seq (hX : L.Pure X) (hY : L.Pure Y) (hZ : L.Pure Z)
    (a : Mor X Y) (b : Mor Y Z) :
    L.aug hX hZ (a ≫ₐ b) = L.aug hX hY a ≫ₐ L.aug hY hZ b := by
  induction a using L.mor_induction hX hY with
  | zero => simp
  | add _ _ ha hb => simp only [Mor.add_seq, map_add, ha, hb]
  | single =>
    induction b using L.mor_induction hY hZ with
    | zero => simp
    | add _ _ ha hb => simp only [Mor.seq_add, map_add, ha, hb]
    | single => simp only [single_seq, aug_single]

private theorem zero_left (A B : C) {D E : C} (f : Mor D E) :
    (0 : Mor A B) ⊗ₐ f = 0 :=
  add_left_cancel ((add_tMap (0 : Mor A B) 0 f).symm.trans (by simp))

private theorem zero_right {A B : C} (f : Mor A B) (D E : C) :
    f ⊗ₐ (0 : Mor D E) = 0 :=
  add_left_cancel ((tMap_add f (0 : Mor D E) 0).symm.trans (by simp))

theorem aug_tensor (hX : L.Pure X) (hX' : L.Pure X')
    (hY : L.Pure Y) (hY' : L.Pure Y') (a : Mor X X') (b : Mor Y Y') :
    L.aug (hX.mul hY) (hX'.mul hY') (a ⊗ₐ b) =
      L.aug hX hX' a ⊗ₐ L.aug hY hY' b := by
  induction a using L.mor_induction hX hX' with
  | zero => simp only [zero_left, map_zero]
  | add _ _ ha hb => simp only [add_tMap, map_add, ha, hb]
  | single =>
    induction b using L.mor_induction hY hY' with
    | zero => simp only [zero_right, map_zero]
    | add _ _ ha hb => simp only [tMap_add, map_add, ha, hb]
    | single => simp only [single_tensor, aug_single]

def augIso (hX : L.Pure X) (hY : L.Pure Y) (i : IsoA X Y) :
    IsoA (L.base X) (L.base Y) where
  hom := L.aug hX hY i.hom
  inv := L.aug hY hX i.inv
  hom_inv := by rw [← aug_seq, i.hom_inv, aug_aid]
  inv_hom := by rw [← aug_seq, i.inv_hom, aug_aid]

theorem assoc_iso (hX : L.Pure X) (hY : L.Pure Y) (hZ : L.Pure Z) :
    tAssoc X Y Z = L.singleIso ((hX.mul hY).mul hZ) (hX.mul (hY.mul hZ))
      (.assoc (L.lab X) (L.lab Y) (L.lab Z)) (tAssoc (L.base X) (L.base Y) (L.base Z)) :=
  core_ext_aux (L.assoc_eq hX hY hZ)

theorem braid_iso (hX : L.Pure X) (hY : L.Pure Y) :
    tBraid X Y = L.singleIso (hX.mul hY) (hY.mul hX)
      (.braid (L.lab X) (L.lab Y)) (tBraid (L.base X) (L.base Y)) :=
  core_ext_aux (L.braid_eq hX hY)

theorem lunit_iso (hX : L.Pure X) :
    tLUnit X = L.singleIso (L.pure_unit.mul hX) hX
      (.lUnit (L.lab X)) (tLUnit (L.base X)) :=
  core_ext_aux (L.lunit_eq hX)

theorem runit_iso (hX : L.Pure X) :
    tRUnit X = L.singleIso (hX.mul L.pure_unit) hX
      (.rUnit (L.lab X)) (tRUnit (L.base X)) :=
  core_ext_aux (L.runit_eq hX)

@[simp]
theorem singleIso_hom (hX : L.Pure X) (hY : L.Pure Y)
    (g : GA (L.lab X) (L.lab Y)) (f : IsoA (L.base X) (L.base Y)) :
    (L.singleIso hX hY g f).hom = L.single hX hY g f.hom := rfl

@[simp]
theorem singleIso_inv (hX : L.Pure X) (hY : L.Pure Y)
    (g : GA (L.lab X) (L.lab Y)) (f : IsoA (L.base X) (L.base Y)) :
    (L.singleIso hX hY g f).inv = L.single hY hX g.inv f.inv := rfl

end OAI.NumberTheory.Langlands.LabelCat
