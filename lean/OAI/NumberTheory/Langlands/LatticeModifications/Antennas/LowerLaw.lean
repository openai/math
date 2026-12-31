module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Expansion
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Music

/-! # Recessing both instruments to a smaller seed space -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache

class LowerLaw : Prop where
  lower {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
    {H : Heart} {Z : DGCat.{0}}
    (e : Expansion x U) (f : Expansion y V)
    {δ : house x U F m ⟶ house e.plus U F m}
    {δ' : house y V F n ⟶ house f.plus V F n}
    {a : Pole e.plus U F m d s H} {b : Pole f.plus V F n d s H}
    {L : house e.plus U F m ⟶ Z} {R : house f.plus V F n ⟶ Z}
    {p : Beat a b} {o r} :
    Sunny s →
    Powered x U F m → Powered y V F n →
    Powered e.plus U F m → Powered f.plus V F n →
    Linked δ e.push → Linked δ' f.push →
    Recital L R p o r →
    Nonempty (Recital (a := e.base a) (b := f.base b) (δ ≫ L) (δ' ≫ R) p o r)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
