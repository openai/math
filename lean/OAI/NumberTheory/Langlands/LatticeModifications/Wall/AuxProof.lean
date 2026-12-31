module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuxSlice
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.AG.Grass.BlockBasis.BlockCell
import OAI.NumberTheory.Langlands.AG.OpenImm.ChowOpenSlice
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Op.RightFactor
import OAI.NumberTheory.Langlands.LatticeModifications.UpperColumn
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! # Slice law for auxiliary factors -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Algebra.Langlands
open AG Space Shape

section
variable {k : Type} [CommRing k] {n : ℕ} (g : MatUnit n k)

private def axes : Grass.BlockBasis (QC.free (pt k) (Fin n)) (Fin n) where
  val {A} _ := (Pi.basisFun A _).map
    ((MatUnit.aut (MatUnit.map (algebraMap k A) g)).trans
      (Finsupp.linearEquivFunOnFinite ..).symm)
  map {A B} φ x i := by
    simp only [Module.Basis.map_apply, Pi.basisFun_apply]
    apply Finsupp.ext
    intro j
    refine (finsuppOver_apply (σ := φ.hom.toRingHom) _ j).trans ?_
    change φ.hom (MatUnit.shaft (MatUnit.map (algebraMap k A) g) i j) =
      MatUnit.shaft (MatUnit.map (algebraMap k B) g) i j
    rw [MatUnit.shaft_map, MatUnit.shaft_map]
    exact φ.hom.commutes _

private lemma axes_val {A : CommAlgCat.{0} k} (i : Fin n) :
    (Finsupp.linearEquivFunOnFinite A A _) ((axes g).val () i) =
      MatUnit.shaft (MatUnit.map (algebraMap k A) g) i := by
  simp only [axes,Module.Basis.map_apply, Pi.basisFun_apply]; rfl

end

section
variable {k : Type} [CommRing k] {n : ℕ} (g : MatUnit (n+1) k)
    (s : Step (n+1) Unit) (e : Nat.card {i // s.High s.factor i} = 1)

private lemma axes_point {A : CommAlgCat.{0} k} (v : s.UpperIdx → A)
    (h : s.High s.factor 0) :
    ((axes g).cell _ e).app ((),v) =
      Far.dimmer (MatUnit.map (algebraMap k A) g * s.upper v ()) := by
  let b := MatUnit.map (algebraMap k A) g
  let u := s.upper v ()
  let q := (Far.dimmer (b*u)).pt
  refine congrArg (Grass.Point.mk (M := QC.free (pt k) (Fin (n+1))) (A := A) ()) (BlockCell.unique ((axes g).val ()) _ v e q ?_).symm
  intro j
  have low : (0 : Fin (n+1)) ≠ j.val := fun e => j.property (e ▸ h)
  change (MatUnit.aut (b*u)⁻¹) ((Finsupp.linearEquivFunOnFinite A A _)
    (BlockCell.rel ((axes g).val ()) _ v j)) 0 = 0
  have shift :
      (Finsupp.linearEquivFunOnFinite A A _)
        (BlockCell.rel ((axes g).val ()) _ v j) = MatUnit.shaft (b*u) j := by
    let B : Module.Basis (Fin (n+1)) A (Fin (n+1) →₀ A) := (axes g).val ()
    have w (i) : Finsupp.linearEquivFunOnFinite A A _ (B i) = b.shaft i :=
      axes_val _ _
    change Finsupp.linearEquivFunOnFinite A A _ (BlockCell.rel B _ v j) = _
    simp only [BlockCell.rel,map_add,map_sum,map_smul,w]
    exact (s.shaft_mul_upper v b j).symm
  rw [shift,MatUnit.shaft,map_inv]
  change (MatUnit.aut (b*u)).symm _ 0 = _
  rw [LinearEquiv.symm_apply_apply,Pi.single_eq_of_ne low]

end

variable (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [FlatBasic R.k] [ChowModelAPI R.k] [GrassChowAPI R.k] [Grass.API]

theorem prove_auxSliceLaw : AuxSliceLaw R where
  chart S j Y _ _ z i h := by
    let s := S.auxStep j
    have e : Nat.card {i // s.High s.factor i} = 1 := s.card_high_grRank
    let P := ProjSpace (pt R.k) (S.auxIndex j)
    have : IsScheme P := Grass.scheme ..
    have eq : z ≫ (axes h.g).cell _ e = i ≫ perfection.proj R.p P := by
      have t : s.High s.factor 0 := by simp [Step.High,s,Profile.step]
      refine PerfectLocal.hom_ext R.p (fun A _ y => ?_)
      exact (axes_point h.g s e (z.app y).2 t).trans (h.target y).symm
    have d := QC.free_fin_hasRank (pt R.k) ((S.profile j.1).dim j.2 + 1)
    have : Good P := (grass_proper d.isBundle 1).rep (.id_horiz _)
    have b := ChowModelAPI.proj_equiv R.p P
    have f := (grass_smooth d 1).flat
    refine ((axes h.g).open_cell _ e).normalize h.pe (.proj R.p P) eq
      f rfl rfl b.proper ?_ _
    rw [S.auxOrientSlot_eq _ b]
    exact Op.thenEquiv_post f.rep b _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
