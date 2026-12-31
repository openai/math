module

public import OAI.NumberTheory.Langlands.UFrame.RankedFlat
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Knit
public import OAI.NumberTheory.Langlands.EquivBasic

/-! Merging iterated ranked sequences through a flattened index. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Merge

variable [Serre.Available.{0}] {I K : Type} {J : I → Type}
    {U : UFrame I} {V : ∀ i, UFrame (J i)} {W : UFrame K}
    (r : W.Reindex (U.bind V)) (C : ∀ i, J i → Ac.{0})
    [∀ i j, Abel (C i j)] [∀ i j, Measured (C i j)]

variable (U V) in
abbrev row (i) := (V i).ranked (C i)

variable (U V) in
abbrev step := U.ranked (fun i => (row V C i).cat)
abbrev flat := W.ranked (fun k => C (r k).1 (r k).2)

/-- Merging ranked sequences through a flattened index. -/
def merge : AF (step U V C).cat (flat r C).cat :=
  (U.rankedFlat V C).seq (r.ranked (fun ij => C ij.1 ij.2))

lemma rep (X : (step U V C).cat) (k) :
    (merge r C X).rep k = (X.rep (r k).1).rep (r k).2 := rfl

lemma scales : (merge r C).Scales 1 := by
  simpa [merge] using (U.rankedFlat_scales V C).seq
    (r.ranked_scales (fun ij => C ij.1 ij.2))

lemma map (X Y : (step U V C).cat) (f) :
    (merge r C).map ((step U V C).double (row V C) X Y f) =
      (flat r C).map (merge r C X) (merge r C Y) (fun k => f (r k).1 (r k).2) := by
  unfold merge
  rw [AF.seq_map, U.rankedFlat_map, r.ranked_map]
  rfl

lemma sub (X : (step U V C).cat) (s) :
    (merge r C).sub ((step U V C).doubleSub (row V C) X s) =
      (flat r C).sub (merge r C X) (fun k => s (r k).1 (r k).2) := by
  unfold merge
  rw [(U.rankedFlat_scales V C).exact.seq_sub, U.rankedFlat_sub, r.ranked_sub]
  rfl

variable (U V) in
lemma id : merge (UFrame.Reindex.id (U.bind V)) C = U.rankedFlat V C := by
  unfold merge
  rw [UFrame.Reindex.ranked_id]
  rfl

section Prod

variable (U) {S : Type} (Z : UFrame S)
    (D : I → S → Ac.{0}) [∀ i j, Abel (D i j)] [∀ i j, Measured (D i j)]

omit [Serre.Available.{0}] in
def pair : (U.bind fun _ => Z).Reindex (U.prod Z) :=
  ⟨fun ij => (ij.1,ij.2), fun _ h => U.eventually_bind.mpr (U.eventually_prod.mp h)⟩

lemma prodIndex_isEquiv :
    ((Knit.prodIndex U Z).ranked (fun ij => D ij.1 ij.2)).IsEquiv :=
  .of_inverse (G := (pair U Z).ranked (fun ij => D ij.1 ij.2))
    (.ofEq (((Knit.prodIndex U Z).ranked_seq (pair U Z) (fun ij => D ij.1 ij.2)).trans
      (UFrame.Reindex.ranked_id _ _)).symm)
    (.ofEq (((pair U Z).ranked_seq (Knit.prodIndex U Z) (fun ij => D ij.1 ij.2)).trans
      (UFrame.Reindex.ranked_id _ _)))

lemma prod_isEquiv : (merge (Knit.prodIndex U Z) D).IsEquiv :=
  (U.rankedFlat_isEquiv (fun _ => Z) D).seq (prodIndex_isEquiv U Z D)

end Prod

end Merge
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
