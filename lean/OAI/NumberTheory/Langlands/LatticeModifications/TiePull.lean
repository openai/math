module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
# Pulling suppleness across embeddings
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace LatticeModifications

open Supply

namespace Ordinary

variable {K : Ac.{0}} [Tensor K] (b : Book K Sigil) {S T : WireSys K}

set_option backward.isDefEq.respectTransparency.types false in
lemma emb_role_tie (f : S.Emb T) (w : Sigils) (p : S.pred (b.v w))
    (x : (role b S).Plan) :
    f ((role b S).tie w p x) =
      (role b T).tie w (f p) (fun a => f (x a)) := by
  have : (fun a => f (plug b S x a)) = plug b T (fun a => f (x a)) := by
    funext a
    unfold plug
    split
    · exact f.app_top
    · rfl
  exact (emb_tie b f w p (plug b S x)).trans
    (congrArg ((script b T).tie w (f p)) this)

end Ordinary

namespace Tender

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  {I : Type} {U : UFrame I} {X Y : I → WireSys B.N} {q : Purse S Y} {f : Face}

lemma Supple.pull_emb (h : Supple q U f) (e : ∀ i, (X i).Emb (Y i)) :
    Supple (X := X) (S := S) (fun i w n b => q i w n (e i b)) U f := by
  intro A z r x hx y hy
  change Pass q U A z (fun i => e i ((B.script S (X i)).tie _ (x i) (y i)))
  let y' : ∀ i, (B.script S (Y i)).Plan := fun i a => e i (y i a)
  refine (congrArg (Pass q U A z) ?_).mpr (h A z r (fun i => e i (x i)) hx y' hy)
  funext i
  exact Ordinary.emb_role_tie (B.lib S) (e i) _ (x i) (y i)

end Tender
end LatticeModifications
end OAI.NumberTheory.Langlands
