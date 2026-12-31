module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Assurance
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Ripple

/-!
# A coin depicting the earnings at a wide workspace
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
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape} [Serre.Available.{0}]
  {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y}
  {z : I → Badge → ℕ} {A : Badges} {q : Gears} {v : Viewport U}
  {h : ∀ i, (T i).venue.Pose A.slots → ℝ}

abbrev globe (D : Vox R p C) (T : I → Terrain l y) (t : Terrain l y)
    (q : Gears) (A : Badges) (z : I → Badge → ℕ) :=
  (Terrain.land T t z).capsule (fun _ => D) q ⊤ A

abbrev Coin (D : Vox R p C) (T : I → Terrain l y) (t : Terrain l y)
    (q : Gears) (A : Badges) (z : I → Badge → ℕ) (v : Viewport U) :=
  ((globe D T t q A z).sound v).Pic ((globe D T t q A z).bus v)

def Shines (D : Vox R p C) (T : I → Terrain l y) (t : Terrain l y)
    (q : Gears) (A : Badges) (z : I → Badge → ℕ) (v : Viewport U)
    (h : ∀ i, (T i).venue.Pose A.slots → ℝ) (a : Coin D T t q A z v) : Prop :=
  Credited U D T q A z v.W h ∧
  ∀ x, Earns U D T q A z v.W h x ↔ ((globe D T t q A z).sound v).Shows x a

/-- Such a coin is depicting strict earnings (given actual reader). -/
theorem Shines.certified {a : Coin D T t q A z v}
    (st : Shines D T t q A z v h a)
    {σ : Sampler D l y} (r : Reader σ)
    (desk : (Terrain.land T t z).Valid U A) :
    Certified U T q A z v.W σ h :=
  st.1.certified r ⟨.of_forall v.W_pos, _, desk⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
