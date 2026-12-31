module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
import OAI.NumberTheory.Langlands.StockVault

/-! # Spool construction -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {f : Starlight}

lemma shared (e : Echo U f.W) (hr : f.T.Bank f.regionSeed) :
    Album.Shared e.d (f.zone U) := by
  have b : (U.store _).Bank (f.zone U) :=
    (U.store_bank _ _).mpr (.of_forall fun _ => hr)
  let := e.lengths_step
  refine ⟨e.scales,b,?_,?_⟩
  · intro X
    obtain ⟨Y,⟨i⟩⟩ := e.stock.essSurj X
    obtain ⟨n,h⟩ := exists_nat_gt (len _ Y)
    obtain ⟨l,r,t⟩ := e.stepShape.opens _ n Y (tUnit _) (by rw [len_tUnit,mul_one]; exact h.le)
    refine ⟨⟨n,fun j => i.inv ≫ₐ l j,fun j => r j ≫ₐ i.hom,?_⟩⟩
    simp only [Mor.seq_assoc i.inv, ← Mor.seq_assoc (l _), ← Mor.seq_sum, ← Mor.sum_seq, t,
      Mor.aid_seq,i.inv_hom]
  · intro V h
    exact Pocket.shapely e.d (f.zone U) b e.stepShape V (tUnit _) (h.trans (len_tUnit _).symm)

lemma spool [Stock.StepLaw] [ZoomKit] (hr : f.T.Bank f.regionSeed) :
    Nonempty (Spool f U) := by
  let e : Echo U f.W := ⟨f.scale, Stock.step U _ _⟩
  exact ⟨⟨e,(e.stock.zoom_dim e.scales).some,shared e hr⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
