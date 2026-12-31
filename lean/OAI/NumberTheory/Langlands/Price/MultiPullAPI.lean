module

public import OAI.NumberTheory.Langlands.DG.Hub
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.Price.HalfComplete
public import OAI.NumberTheory.Langlands.Price.CompareDefs

/-!
# Multi-pullbacks with prices

Interface: for any family of spans a hub exists. For price-displaying
spans, the price pulls back. Direct completeness preserved.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open DG

class MultiPullAPI : Prop where
  hub {I : Type} {A : DGCat.{0}} {B C : I → DGCat.{0}}
    [Stable A] [∀ i, Stable (B i)] [∀ i, Stable (C i)]
    (F : ∀ i, Enh A (C i)) (G : ∀ i, Enh (B i) (C i)) : Nonempty (Hub F G)
  pull {I : Type} {A : DGCat.{0}} {B C : I → DGCat.{0}}
    [Stable A] [∀ i, Stable (B i)] [∀ i, Stable (C i)]
    {F : ∀ i, Enh A (C i)} {G : ∀ i, Enh (B i) (C i)} (H : Hub F G)
    {P : Price A.triCat} {Q : ∀ i, Price (B i).triCat} {R : ∀ i, Price (C i).triCat}
    (f : ∀ i, P.Display (R i) (F i).h)
    (g : ∀ i, (Q i).Display (R i) (G i).h) :
    ∃ S : Price H.cat.triCat,
      S.Display P H.p.h ∧ (∀ i, S.Display (Q i) (H.q i).h) ∧
      (P.DirectComplete → (∀ i, (Q i).DirectComplete) →
        (∀ i, (R i).DirectComplete) → S.DirectComplete)

end OAI.NumberTheory.Langlands.Price
