module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.Saturation
public import OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts
import OAI.NumberTheory.Langlands.LatticeModifications.Third.Matches

/-! The tier bounds hold for anchoring in third charts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts

open Filter

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {A : Badges}

abbrev program (P : AnchorCharts l y A) (r : Station I l y)
    (f : Fleet R p) (v : Viewport U) : Program f U l y :=
  ⟨r, A, ⊤, v, P.tier r, P.mono r⟩

lemma bounds {P : AnchorCharts l y A} {r : Station I l y}
    {f : Fleet R p} {v : Viewport U}
    (hr : r.Valid U A) (hp : P.Valid r.v0) :
    TierBounds (P.program r f v) where
  lower := by
    obtain ⟨d,hd,deep⟩ := deep_fits (valid_matches hr) hp
    refine ⟨d,hd,Set.iUnion_subset fun n => ?_⟩
    obtain ⟨m,hm⟩ := deep n
    refine Set.subset_iUnion_of_subset m ?_
    rw [U.sees_subset_iff]
    exact hm.mono fun _ hi _ h => hi _ h.1 h.2
  upper := Set.iUnion_mono fun _ => U.sees_mono (fun _ h => h.1)

end OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts
