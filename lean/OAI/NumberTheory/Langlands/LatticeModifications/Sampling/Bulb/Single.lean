module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Accounting
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Special
import OAI.NumberTheory.Langlands.AG.LocalPush
import Mathlib.RingTheory.LocalRing.Length

/-!
# Counting a one-point ordinary fiber by length
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Function

variable {k : Type} [Field k] {A : CommAlgCat.{0} k}

open IsLocalRing in
private lemma len {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B]
    [Module.Finite k B] (x : B →ₐ[k] k) :
    Module.length B B = Module.finrank k B := by
  have : IsLocalHom (algebraMap k B) := inferInstance
  have sur : Surjective x.toRingHom := fun y => ⟨_, x.commutes y⟩
  have s : Surjective (algebraMap (ResidueField k) (ResidueField B)) := by
    intro y
    obtain ⟨b, rfl⟩ := residue_surjective y
    refine ⟨IsLocalRing.residue k (x b), ?_⟩
    change ResidueField.map (algebraMap k B) _ = _
    rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      ← ker_eq_maximalIdeal _ sur]
    change x _ = _
    rw [map_sub, x.commutes]
    exact sub_self _
  rw [← Module.length_eq_finrank, length_restrictScalars k B B,
    Module.length_eq_of_surjective s, Module.length_eq_finrank (ResidueField B),
    Module.finrank_self, Nat.cast_one, mul_one]

private lemma stalk_len [Module.Finite k A] [Subsingleton (Spec A).Pt]
    (x : A →ₐ[k] k) (p : (Spec A).Pt) :
    (QC.unit (Spec A)).stalkLength p = Module.finrank k A := by
  let f : A ⟶ stalk p := stalkPoint p
  obtain ⟨g, h⟩ := (isStalk p).lift (𝟙 A) (fun _ => (Subsingleton.elim ..).le)
  change f ≫ g = 𝟙 _ at h
  have h' : g ≫ f = 𝟙 _ :=
    stalk_ext (show f ≫ g ≫ f = f ≫ 𝟙 _ by
      rw [← Category.assoc, h, Category.id_comp, Category.comp_id])
  let e : A ≃ₐ[k] stalk p :=
    { f.hom with
      invFun := g.hom
      left_inv := fun a => congrArg (·.hom a) h
      right_inv := fun b => congrArg (·.hom b) h' }
  have : Module.Finite k (stalk p) := .equiv e.toLinearEquiv
  rw [e.toLinearEquiv.finrank_eq]
  exact len (x.comp g.hom)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k]

lemma qp_pt : QP (pt k) :=
  ((QPFlatAPI.flat_pt _ _).mp (BSmooth.iso (𝟙 (pt k))).flat).1

/-- A finite singleton: degree of its flat orientation at a rational point. -/
lemma single [Module.Finite k A] [Subsingleton (Spec A).Pt]
    (hf : BFlat (toPt (Spec A)) 0) (v : A ⟶ baseAlg k) :
    (flatOp (toPt (Spec A))).localDegree (here v) = Module.finrank k A := by
  let x := here v
  let p := bpt x
  have : QP (pt k) := qp_pt
  have : QP (Spec A) := hf.qp
  have proper : BProper x := .of_comp
    (show BProper (x ≫ toPt _) by change BProper (𝟙 (pt k)); exact .iso _) hf.rep
  have : Mono x := ⟨fun _ _ _ => Subsingleton.elim ..⟩
  have pushx : push x (ptClass k) = Cy.classMap _ (Cy.gen p) := by
    rw [ptClass, ← Cy.classMap_gen, ← Cy.classMap_push proper, Cy.push_gen_mono proper]
    rfl
  have cy : (QC.unit (Spec A)).cycle (0:ℕ) =
      (Module.finrank k A : ℚ) • Cy.gen p := by
    refine Finsupp.ext (fun q => ?_)
    obtain rfl : p = q := Subsingleton.elim ..
    have dim : iDim p = (0:ℕ) := iDim_of_dimCl
      (by rw [Nat.cast_zero]; exact Order.coheight_eq_zero.mpr (fun _ _ => (Subsingleton.elim ..).le))
    rw [QC.cycle_apply_of_finite (Set.toFinite _), QC.coeff, ite_eq_left dim,
      QC.qLength, stalk_len v.hom, Finsupp.smul_apply, Cy.gen_apply, ite_eq_left rfl,
      smul_eq_mul, mul_one, ENat.toNat_natCast]
  have iso : IsolatedAt (toPt _) x :=
    isolated_of_inj (fun _ _ _ => Subsingleton.elim ..) _
  rw [← localDegree_eval (pt_duality k)]
  change localDegree (toPt (Spec A)) x (fundamental _) _ = _
  rw [fundamental_unit hf, cy, map_smul, cost_smul _ (pt_duality k), ← pushx,
    localDegree_push_one proper iso (𝟙 _) (Category.id_comp _)
      (fun z _ => (eq_basePt z).trans (eq_basePt _).symm) _ (pt_duality k)]
  change _ * localDegree (𝟙 (pt k)) (𝟙 _) _ _ = _
  rw [localDegree_id _ (pt_duality k), mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
