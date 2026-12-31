module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeOps

/-!
# Raw arrows in fog, packaged version
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Air

open DG
open scoped Ac

variable {I : Type} {g : Gauge I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] {P : BUP.Prices C}
variable (X Y Z : g.Air P)

abbrev obj := (g.world P).pack X.z
abbrev component (i) := (C i).triCat.pack (X.1 i)

def arrow (f : ∀ i, Mor (X.component i) (Y.component i)) : Mor X.obj Y.obj :=
  (g.world P).packMor (X.map Y (fun i => (f i).untri))

lemma arrow_congr {f h} (e : ∀ i, f i = h i) : X.arrow Y f = X.arrow Y h :=
  congrArg _ (funext e)

lemma arrow_aid : X.arrow X (fun i => aid (X.component i)) = aid _ :=
  X.map_id

lemma arrow_seq (f : ∀ i, Mor (X.component i) (Y.component i))
    (h : ∀ i, Mor (Y.component i) (Z.component i)) :
    X.arrow Z (fun i => f i ≫ₐ h i) = X.arrow Y f ≫ₐ Y.arrow Z h :=
  X.map_comp Y Z (fun i => (f i).untri) (fun i => (h i).untri)

lemma arrow_add (f h : ∀ i, Mor (X.component i) (Y.component i)) :
    X.arrow Y (fun i => f i + h i) = X.arrow Y f + X.arrow Y h :=
  X.map_add Y (fun i => (f i).untri) (fun i => (h i).untri)

def isoA (e : ∀ i, IsoA (X.component i) (Y.component i)) : IsoA X.obj Y.obj :=
  ⟨X.arrow Y (fun i => (e i).hom), Y.arrow X (fun i => (e i).inv),
    by rw [← arrow_seq]; simpa only [IsoA.hom_inv] using X.arrow_aid,
    by rw [← arrow_seq]; simpa only [IsoA.inv_hom] using Y.arrow_aid⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Air
