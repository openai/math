module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lamps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Closed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack
import OAI.NumberTheory.Langlands.FundamentalCurve.Saturation
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Sail
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint

/-!
# Local principalization at the chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Sites Shadow PrimeSpectrum Recovery CategoryTheory

variable {k : Type} [CommRing k] {D : Display k}

private theorem single [IsPrest D] {U : D.Patch} (h : Thin U) {X} (p : Prine X)
    (y : X.base.space) : SingleAt (U.on X) y := by
  have stable {Y Z} (f : Y ⟶ Z) (g : ∃ a, U.on Z = basicOpen a) :
      ∃ b, U.on Y = basicOpen b := by
    obtain ⟨a,e⟩ := g
    exact ⟨_,by rw [← U.map f,e,preimage_basicOpen]⟩
  obtain ⟨ι,-,d,t,l⟩ := p (P := fun Z => ∃ a, U.on Z = basicOpen a) @stable (h _)
  have : ∃ i, d i ∉ y.asIdeal := by
    by_contra! n
    exact y.isPrime.ne_top (top_unique (by rw [← t]; exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact n i)))
  obtain ⟨i,hy⟩ := this
  obtain ⟨_,f,-,e⟩ := IsPrest.hasLift X (toAway _ (d i)).op
  obtain ⟨b,k⟩ := l i f (by rw [e]; exact toAway_unit _ _)
  have a : IsPrincipal (baseMap f) (d i) := by rw [e]; exact principal_toAway _ _
  obtain ⟨z,rfl⟩ := a.space_range.ge hy
  apply SingleAt.localize a
  rw [U.map,k]
  exact ⟨1,b,by simp,rfl⟩

theorem narrow {W N : Type} {P : Pool W} {m : N → Model k P} (S : Stage m)
    {ok} (g : S.Merges ok) (w : S.MatrixRoom) : Narrow S.stack := by
  intro U h X p
  let b := originBridge S
  obtain ⟨f⟩ := b.chart.reaches X
  rw [← U.map f]
  exact SingleAt.change _ _ _ (single h (b.prine (S.closedTheorem w).canClose g) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
