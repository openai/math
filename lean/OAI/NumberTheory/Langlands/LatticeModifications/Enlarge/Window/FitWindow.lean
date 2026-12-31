module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Yield
import OAI.NumberTheory.Langlands.DG.IntegerStepComplete

/-!
# Window: assembly

Uses the strict part only of Yield (see `Licence`).
Given Yield, we obtain a posting. This enables us to
certify even resolution on quota after enlargement (`Receipt`).
This matters e.g. for seals even held to low usage
of the width stock.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Enlarge.Window

open Licence DG Emission Lab FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T) (s : ℕ → ℕ) (π : (I → Supply.Tokens) → Prop)

variable {P s π}

private theorem tails [Db.Law] [BUP.Law] [P.U.CI]
    {b : Boosts P} (h : YearSplit P b) :
    (stamp P π b).heart.coin.Tails :=
  Heart.tails _ (Db.price_step_complete P.U (fun i => (b i).H.C)
    (fun i _ _ f ef => h i f ef))

theorem fit [CanvasLaw] [StampLaw] [SurfaceLaw]
    {p d} (h : P.x.Age P.U p s d P.F P.m)
    (r : Markhouse.Regalia P s π)
    (v : P.bill.studio.Valid P.F.cone (P.F.light s))
    (official : ∃ e : P.Extension, e.Certified ∧ Bonus.Port.Extension.Full P e s)
    (yields : ∀ {c} {e : P.Extension}, e.Certified → ∀ z : P.Sibling c e, P.Yield s π z) :
    Warrants P s π := by
  have good b : (stamp P π b).Good 1 := (strictGood P π b h r.armed).quota _
  refine ⟨r,v,official,⟨_,_,_,h⟩,strict_sound P π h r.armed,good,?_,?_⟩
  · intro c e he z b
    have y := yields he z
    have sm := y.strict
    have res := y.trim _ r.patch.some
    have re := receipt _ sm (good b)
    exact ⟨sm,res,re,Posted.resolves_quota _ ⟨rfl,rfl⟩ _ re.postage.some res⟩
  · intros; exact tails ‹_›

theorem regalia_free [PaintLaw]
    {p d} (h : P.x.Age P.U p s d P.F P.m)
    (r : Markhouse.Regalia P s π) :
    Markhouse.Regalia P s FullTest.free := by
  obtain ⟨a⟩ := r.patch
  refine ⟨⟨{ a with
    add := by intros; trivial
    const := by intros; trivial
    slack := ?_ }⟩, PaintLaw.freeArsenal P h⟩
  intro w N h
  obtain ⟨n,x,y,_⟩ := a.slack w N h
  exact ⟨n,x,y,by intros; trivial⟩
end Enlarge.Window

end OAI.NumberTheory.Langlands.LatticeModifications
