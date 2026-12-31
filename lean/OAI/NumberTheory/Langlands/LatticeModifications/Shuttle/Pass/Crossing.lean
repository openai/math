module

public import OAI.NumberTheory.Langlands.DG.SeqUP

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pass.Curb
public import OAI.NumberTheory.Langlands.LatticeModifications.Passage

/-!
# Compare crate presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Shuttle.Pass
open _root_.CategoryTheory DG Supply PIT

variable [RoofLaw]
variable {D E : DGCat.{0}} [Stable D] [Stable E]
  {P : Price D.triCat} {Q : Price E.triCat} {F : Enh D E}

private theorem crossing {C : DGCat.{0}} [Stable C] {j : Enh C D} {k : Enh C E}
    (e : F.comp j ≅ k)
    (d : P.Display Q F.h) (p : P.DirectComplete) (q : Q.DirectComplete)
    (S : Diag seq C → Prop)
    (u : seq.Presents (fun X => S X ∧ P.Pres j X) j)
    (v : seq.Presents (fun X => S X ∧ Q.Pres k X) k) :
    IsIso (DMap.mk F) := by
  rw [← Passage.pres e d q] at v
  exact Passage.through e d p q (fun _ => And.right) (u.up D) (v.up E) (v.up D)

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M} {A : Face} {w : I → Tokens → Prop}
variable {j : Enh (cpx (Raw (bend H A w) v)) D} {k : Enh (cpx (Raw H v)) E}

theorem cross (u : (bend H A w).Includes (R := M.R) H)
    (h : Hinged (bend H A w) v) {y : H.grove.graph.Rep E.Obj}
    (n : ∀ i j, E.NoNeg (y.obj i) (y.obj j))
    (r : ReadsRaw (y.pre u.graph) (F.comp j)) (s : ReadsRaw y k)
    (d : P.Display Q F.h) (p : P.DirectComplete) (q : Q.DirectComplete)
    {θ} (a : FaceGoal (A := A) (fun _ => id) P j θ)
    (b : FaceGoal (A := A) u.face Q k θ) :
    IsIso (DMap.mk F) := by
  -- Present both on the very same negative cell crate.
  let B : Crate A := ⟨fun _ => -2, fun _ => -1, fun _ _ => by norm_num⟩
  have box {p} (r : p ≤ H.Grown) (e : p = B.cell H) :
      seq.Presents (fun X => Gapped B X ∧ Q.Pres (cut k r) X) (cut k r) := by
    subst p
    exact b.box B
  exact crossing (curb u h n r s B).some d p q (Gapped B) (a.box B) (box _ (cell B))

end Shuttle.Pass

end OAI.NumberTheory.Langlands.LatticeModifications

