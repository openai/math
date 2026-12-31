module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Banner
public import OAI.NumberTheory.Langlands.Concerto
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Cell

/-!
# Exposure seam
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open Filter Probability.Langlands.Amal WireSys Slots

def Redemption : Prop :=
  ∀ {A B : Ac.{0}} [Abel A] [Abel B] [Tensor A] [Tensor B]
    [Measured A] [Measured B] [TensorMeasured A] [TensorMeasured B]
    {Λ : Type} {j : TFun A B} {x : Tuple Λ B} {y : Tuple Λ A}
    {S T : Store.{0}} {D : ChartBook S} {K : PackOn D A}
    {W : Stock A S} {G : (ofCategory A).Amplifier K W.sys}
    {κ : Type} {Z : Stock A ((store κ).tandem S)}
    {E : Stock A (store κ)}
    (g : G.Full)
    {F : E.sys.Amplifier K Z.sys},
  F.Full → F.Concert →
  ∀ (v : (ofCategory A).Emb E.sys)
    {I : Type} {U : UFrame I} [U.CI]
    {R : I → B} {m : ∀ i, (ofCategory B).mass (R i) = 1}
    (w : Weft U E.sys (fun i => cell (ofCategory B) j (m i)))
    (z : Equiv.Perm ℕ → Λ → Z.arr (tUnit A) (tUnit A)),
  (∀ σ, ∃ (a : Λ → E.sys.pred (fork A)) (f : ∀ i, Λ → Mor (R i) (R i)),
    (∀ l, F.base (a l) = Z.F.graphSb (z σ l)) ∧
    (∀ l, w.link (a l) (fun i => label (ofCategory B) j (m i) (f i l))) ∧

    ∀ᶠ i in U.f, ∃ P : B, len B P = 1 ∧
      ((if σ 0 = 0 then x else y.map j.toAF).right P).Filtered ⟨_,f i⟩) →
  ∀ (Q : Stock B T) [Q.Sound] (H : (ofCategory B).Amplifier (K.after j) Q.sys)
    (d : T.Region), T.Bank d →
    Exposure G H d x y (g.liftEmb F v) z

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
