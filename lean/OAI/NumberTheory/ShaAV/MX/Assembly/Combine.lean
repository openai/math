module

public import OAI.NumberTheory.ShaAV.MX.Assembly.API
public import OAI.NumberTheory.ShaAV.MX.Assembly.Basic
public import OAI.NumberTheory.ShaAV.MX.Theory

/-!
# Final combination lemmas
-/

public section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness Filter

variable [ArchTorusKit]

/-- Pass from interpolation draws and cost bounds to transfer systems
on the arithmetic arena. -/
theorem transfers
    [NNData] [NNTheory] [PathKit] [WalkKit] [BridgeKit] [LocalizationKit]
    (X : AV) [X.Algebraic] [X.Standard] [NeZero X.g]
    (F : Amb) [NumberField F] (hF : X.Defined F)
    (h : ∀ᶠ A in large X, F ≤ A.K → ∀ l, 2^l ∣ A.u.D → Nonempty (Draw A l))
    (hc : ∀ᶠ A in large X, ∀ l (W : Draw A l), Jets.Raw.SolCost W.pack) :
    ∀ᶠ A in large X, F ≤ A.K → Jets.Raw.Theory A.arena := by
  filter_upwards [h, hc, WalkKit.step X, BridgeKit.bridge X F hF, LocalizationKit.loc X]
    with A he hcost hstep hbridge hloc hK
  intro d nz hd
  obtain ⟨l, rfl⟩ := A.level_dyadic d hd
  obtain ⟨W⟩ := he hK l hd
  have hc' := hcost l W
  exact ⟨A.dom l, A.shape l, W.pack, {
    toSolCost := hc'
    toSolPath := hstep l W hc'
    toSolBridge := hbridge hK l W hc'
    fit := A.fit l
    perm := W.perm
    loc := hloc l W hc'
  }⟩

/-- Translate transfer systems to the arithmetic kit hypothesis. -/
theorem ofTransfers [MetricKit]
    (build : ∀ {u : ParamV} (D : ActDataV u), Jets.Raw.Theory D.arena →
      (∀ M, ∃ S : SwitchV D.arena M, S.z = 0) → Nonempty (Jets.MatrixKitV D))
    (h : ∀ (X : AV) [X.Algebraic] [X.Standard] [NeZero X.g]
      (F : Amb) [NumberField F], X.Defined F →
        ∀ᶠ A in large X, F ≤ A.K → Jets.Raw.Theory A.arena) :
    Theory where
  kit X _ _ _ F _ hF := by
    obtain ⟨S, hs⟩ := (eventually_large X).mp (h X F hF)
    exact ⟨S, hs.mono fun _ hu A he hK hneed _ => build _ (hu A he hneed hK) A.idle⟩

end SAV.MX
