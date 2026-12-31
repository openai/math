module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.DynamicSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Absolute
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ScalarSky
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Backdrop.ProductBackdrop
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.PullAttained

/-!
# Absolute splitting by active-axis induction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

open scoped Build

variable [Backdrop] [TowerAPI] [SplitLevelAPI]
  [ActiveAPI] [B.Valid] [T.Valid]
  [Transverse.BaseStrongAPI] [Transverse.BaseTailsAPI] [WitnessAPI]
  [BaseDescentAPI] [ClearSplitAPI] [ClearAttainAPI]

private theorem step (eff : EffectiveTheorem.{0})
    (e : T.Active y) [e.Valid] (recovers : e.Recovers)
    (ih : (T.prod {j // j ≠ y}).AllSplit) : (T.prod J).AllSplit := by
  have := e.tower_valid
  have := e.tower.complete.attained
  apply allSplit_of_fix eff (a := T.activeFiber y)
  · exact ((ProductLaws.continuous J).comp (f := (T.here y).toMonoidHom)
      (T.here y).continuous).comp (continuous_const.prodMk continuous_id)
  · intro G _ _ _ _ _ X p hp
    exact e.sky_dynamic.splits eff recovers ih _ e.splits_activeFiber hp

theorem absolute_of_recovers (T : Tower B) [T.Valid] (eff : EffectiveTheorem.{0})
    (recovers : ∀ (J : Type) [Finite J] (y : J) (e : T.Active y) [e.Valid], e.Recovers)
    (J : Type) [Finite J] :
    (T.prod J).AllSplit := by
  induction h : Nat.card J using Nat.strong_induction_on generalizing J with
  | h n ih =>
    cases isEmpty_or_nonempty J
    · exact T.allSplit_empty J
    obtain ⟨y⟩ := ‹Nonempty J›
    refine step eff (T.active y) (recovers _ _ _) (ih _ ?_ _ rfl)
    classical
    let _ := Fintype.ofFinite J
    rw [← h, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (b := y) (by rintro ⟨⟨j,hj⟩,e⟩; exact hj e)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
