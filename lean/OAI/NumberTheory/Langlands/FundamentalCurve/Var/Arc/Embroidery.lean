module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Anchor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge.Patch

/-!
# Embroidery
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

namespace Arc
variable {w w' : Ctx Noise} (D)

abbrev coins (w : Ctx Noise) := w.shape.pow D.B.coin

/-- Displayed patch rule for a matching on given anchors. -/
def embroider (p : Matching w) (f : w.pos ↪ m.A.pos) : Rule m (D.coins w) :=
  fun _ i => D.B.patch D.S p (f.trans i.a)

/-- Make the elementary knot rule. -/
def tie {m : Machine D.P} (l r : m.A.pos) : Rule m (D.B.coin ⊗ₒ D.B.coin) :=
  D.passive m D.B.knot ⊓
    ((Rule.mark D.B m l).amplify ⊤ ⊓
      Rule.push (tBraid ..).hom ((Rule.mark D.B m r).amplify ⊤))

lemma anchored_tie {m : Machine D.P} (l r : m.A.pos) : D.Anchored (D.tie l r) :=
  .inf (.passive ..)
    (.inf (.amplify (.mark _) _) (.turn (.amplify (.mark _) _) (tBraid ..)))

lemma embroider_unit (f : (Ctx.one (α := Noise)).pos ↪ m.A.pos) :
    D.embroider .unit f = Rule.full D.S _ _ :=
  funext fun _ => funext fun _ => D.B.patch_unit D.S _

lemma embroider_pair (x y : Noise) (f : (Badge.twins x y).pos ↪ m.A.pos) :
    D.embroider (.pair x y) f = D.tie (m := m) (f (.inl ())) (f (.inr ())) :=
  funext fun _ => funext fun _ => D.B.patch_pair D.S x y _

lemma embroider_join (p : Matching w) (q : Matching w') (f : (w.pair w').pos ↪ m.A.pos) :
    D.embroider (p.join q) f = (D.embroider p (.trans .inl f)).amplify ⊤ ⊓
      Rule.push (tBraid ..).hom ((D.embroider q (.trans .inr f)).amplify ⊤) :=
  funext fun _ => funext fun _ => D.B.patch_join D.S _ _ _

lemma embroider_iso (p : Matching w) (e : w.Iso w') (f : w'.pos ↪ m.A.pos) :
    D.embroider (p.reindex e) f =
      Rule.push (e.coh (fun _ => D.B.coin)).hom
        (D.embroider p (e.equiv.toEmbedding.trans f)) :=
  funext fun _ => funext fun _ => D.B.patch_iso D.S _ _ _

lemma extend_embroider (p : Matching w) (f : w.pos ↪ m.A.pos) (i : m.Emb n) :
    (D.embroider p f).extend i = D.embroider p (f.trans i.a) := rfl

lemma anchored_embroider (p : Matching w) (f : w.pos ↪ m.A.pos) :
    D.Anchored (D.embroider p f) := by
  induction p with
  | unit => rw [embroider_unit]; exact .full ..
  | pair => rw [embroider_pair]; exact D.anchored_tie ..
  | join _ _ l r =>
    rw [embroider_join]
    exact .inf ((l _).amplify _) (((r _).amplify _).turn (tBraid ..))
  | reindex _ e ih =>
    rw [embroider_iso]
    exact (ih _).turn (e.coh (fun _ => D.B.coin))

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
