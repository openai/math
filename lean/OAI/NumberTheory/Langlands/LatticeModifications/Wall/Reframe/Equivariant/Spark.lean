module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-!
# # Positivity through isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Reframe.Equivariant

open LinearAlgebra.Langlands

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs} {l : ℕ∞}
  {P : Reframe l q} {Q : Reframe l r} {f : X ⟶ Y} [IsIso f]

lemma spark_inv (h : P.Equivariant Q f) : Q.Equivariant P (CategoryTheory.inv f) := by
  have e {A} (y : Y A) : f.app ((CategoryTheory.inv f).app y) = y := hom_inv_app (asIso f) y
  apply equivariant_mk (fun y => by rw [← h.inputs, e])
  intro A a y _
  apply Space.app_injective f
  rw [e, h.act]
  exact Q.act_congr rfl (e y).symm

lemma pull_surj (h : P.Equivariant Q f) : Function.Surjective (EPicR.pull h.map) := by
  intro x
  refine ⟨EPicR.pull h.spark_inv.map x, ?_⟩
  have e := IsIso.hom_inv_id f
  rw [← EPicR.pull_comp, ← gd_trans, pull_eq_of_arr e
    ((h.trans h.spark_inv).gd_congr P.equivariant_id e), gd_refl, EPicR.pull_id]

lemma positive_iso (h : P.Equivariant Q f) {x} (hx : x ∈ Q.gd.positive) :
    EPicR.pull h.map x ∈ P.gd.positive := by
  apply PointedCone.mem_algInterior.mpr
  intro y
  obtain ⟨z,rfl⟩ := pull_surj h y
  obtain ⟨r,hr,xz⟩ := PointedCone.mem_algInterior.mp hx z
  exact ⟨r,hr,by rw [← map_smul, ← map_add]; exact GD.weak_pull _ xz⟩

end Reframe.Equivariant

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
