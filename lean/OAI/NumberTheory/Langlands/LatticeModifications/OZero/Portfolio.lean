module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Assurance
public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Top

/-!
# A portfolio of wage prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Filter Supply PressureRoots Emolument

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable {U : UFrame I} {T : I → Terrain l y} {q : Gears} {A : Badges}
  {z : I → Badge → ℕ} {Ω : I → ℝ}
  {α : Type*} [Fintype α] (h : α → ∀ i, (T i).venue.Pose A.slots → ℝ)

omit [GenericKit] in
theorem Capped.ciSup (width : ∀ᶠ i in U.f, 0 < Ω i)
    (cap : ∀ a, Capped U T A Ω (h a)) :
    Capped U T A Ω (fun i x => ⨆ a, h a i x) := by
  rcases isEmpty_or_nonempty α with hα|hα
  · refine ⟨1,one_pos,?_⟩
    filter_upwards [width] with i w x
    rw [Real.iSup_of_isEmpty]
    exact ⟨w.le,zero_le_one⟩
  choose H pos bd using cap
  let a := hα.some
  refine ⟨_, (pos a).trans_le (le_ciSup (Set.finite_range H).bddAbove a), ?_⟩
  filter_upwards [eventually_all.mpr bd] with i b x
  exact ⟨ciSup_le (fun a => (b a x).1),
    ciSup_le (fun a => (b a x).2.trans (le_ciSup (Set.finite_range H).bddAbove a))⟩

theorem Credited.ciSup (desk : ValidDesk U T A z Ω) (cred : ∀ a, Credited U D T q A z Ω (h a)) :
    Credited U D T q A z Ω (fun i x => ⨆ a, h a i x) := by
  refine ⟨Capped.ciSup h desk.1 (fun a => (cred a).1), ?_, ?_⟩
  · filter_upwards [eventually_all.mpr (fun a => (cred a).2.1)] with i inv x u h
    exact iSup_congr (fun a => inv a x u h)
  · choose B earns using fun a => (cred a).2.2
    exact ⟨_, fun b => ZPay.envelope_ciSup h B (fun a => earns a b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
