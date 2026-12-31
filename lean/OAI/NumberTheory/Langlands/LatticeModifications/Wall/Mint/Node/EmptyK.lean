module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Mask
public import OAI.NumberTheory.Langlands.AG.Net
import OAI.NumberTheory.Langlands.AG.MeshSupport
import Mathlib.RingTheory.LocalProperties.Submodule
import OAI.NumberTheory.Langlands.IsBCTensor

/-! # Empty support -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG Space BComplex _root_.CategoryTheory

variable {k : Type} [Field k] [MeshFlatAPI k]
    {X : Space k} {G : GD X} {A : CommAlgCat.{0} k}

lemma empty_zero {P : WPerf X G.steps} (h : P.Supp ∅) (x : X A) :
    (P.obj x).IsZero := by
  refine (P.perf x).zero_of_acyclic fun n a => ?_
  apply Module.eq_of_localization_maximal (R := A) _
    (fun I _ => LocalizedModule.mkLinearMap I.primeCompl _)
  intro I _
  let B := Localization.AtPrime I
  let φ : A ⟶ CommAlgCat.of k B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  have fl : (Mesh.ring φ).Flat := RingHom.flat_algebraMap_iff.mpr (show Module.Flat A B from inferInstance)
  have bc := MeshFlatAPI.h_bc fl (P.cart (G.step (x:=x) rfl)) n
  have z := P.zero_local h (X.map φ x) (by simp)
  exact (bc.lift_apply (toSL B (LocalizedModule.mkLinearMap I.primeCompl _)) a).symm.trans (by
    exact (congrArg _ (z.acyclic n _)).trans ((map_zero _).trans (map_zero _).symm))

lemma empty_iso {P : WPerf X G.steps} (h : P.Supp ∅) : P.Iso 0 :=
  ⟨0,fun _ => ⟨0,
    (rel_ext (by intro; simp)).trans (empty_zero h _).symm,
    rel_ext fun _ => Subsingleton.elim (α:=Unit) ..⟩⟩

lemma emptyK : EmptyK k where
  vanish := by
    intro Y e x
    induction x using WK.inductionOn with
    | of P h =>
      exact (WK.of_iso (empty_iso (e ▸ h)) h WPerf.supp_zero).trans WK.of_zero
    | _ => simp [*]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
