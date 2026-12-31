module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.CropCollect
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Loads

/-!
# Cropping earns the cropped area

A wage localized to the patch only receives mixed-dyad contributions
in that patch. The underlying credit is not changed.
At any width-batch pair with revenue,
the cropped assembly at Ω is the same collector one would have had
at the cropped mask; see `CropCollect`.
Consequently the honors/no-gap tests carry over to cropped wages.
Off approved width-batch pairs there is no claim.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Cube
open scoped Ac

variable [Serre.Available.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable (C : Worth.Patch S)
variable {I : Type} {M : Machine I} {p : Lamps M} {U : UFrame I}

def Recipe.crop (r : Recipe U p (Worth.Mask S)) : Recipe U p (Worth.Mask S) where
  k x a Ω := r.k x a (C.crop Ω)

theorem Recipe.Good.crop {s : PIT.Station I} {r : Recipe s.U p (Worth.Mask S)} {W d}
    (h : Recipe.Good s r W d) :
    Recipe.Good s (r.crop C) W (fun x Ω => d x (C.crop Ω)) where
  earns pos sw := by
    cases C with
    | none => exact h.earns pos sw
    | some u => exact (h.earns pos sw).crop u
  sends h₁ h₂ h₃ h₄ h₅ h₆ f Ω := h.sends h₁ h₂ h₃ h₄ h₅ h₆ f (C.crop Ω)

theorem Recipe.Good.total_crop {s : PIT.Station I} [s.U.CI]
    {r : Recipe s.U p (Worth.Mask S)} {W d}
    (h : Recipe.Good s r W d) {x a y m c}
    (wx : W x) (sw : Swell M s x a y m c) (Ω) :
    (r.crop C).total Ω x a = r.total (C.crop Ω) x a := by
  have : LengthComplete (bowl s.U p).C :=
    inferInstanceAs (LengthComplete (plank s.U p).cat)
  cases C with
  | none => rfl
  | some u => exact (h.earns wx sw).collect_crop u Ω

namespace Wage

def crop (w : Wage U p (Worth.Mask S)) : Wage U p (Worth.Mask S) :=
  {w with recipe := w.recipe.crop C}

-- Expose the dependence on collectors without having to convert
-- collector equalities to casts on their objects.
section

variable {A : Ac} [Abel A] {Z : Type} [GeneralizedBooleanAlgebra Z]

def pot {X : A} (d : DeltaData Z X) (s : Sb X) : Sb d.obj :=
  Classical.epsilon fun p => IsLUB (Set.range (fun i => (d.β i).push s)) p

private def gapless {n : ℕ} {X : Vtx n → A}
    (d : ∀ v, DeltaData Z (X v))
    (s : ∀ v, Sb (X v))
    (f : ∀ v w, Edge v w → Mor (X v) (X w))
    (paid : Bool) :=
  NoGap (fun v => (Pocket.take paid (pot (d v) (s v))).obj)
    (fun v w e => Pocket.takeMap paid _ _
      (act (d v).β (d w).β (f v w e)))

end

private lemma Honors.crop {w : Wage U p (Worth.Mask S)} {n : ℕ}
    {B : Box M n} {x b} (h : w.Honors B x b)
    (key : ∀ i Ω, (w.recipe.crop C).total Ω (x i) (B.obj i) =
      w.recipe.total (C.crop Ω) (x i) (B.obj i)) :
    (w.crop C).Honors B x b where
  edges i j e := ⟨fun Ω => (h.edges i j e).sends (C.crop Ω), (h.edges i j e).carries⟩
  clears Ω := by
    change gapless (fun i => (w.recipe.crop C).total Ω (x i) (B.obj i))
      (fun i => w.cut (x i) (b i) (B.obj i))
      (fun i j e => mealMap U p (B.edge i j e)) w.credit.isSome
    rw [funext (fun i => key i Ω)]
    exact h.clears (C.crop Ω)

variable {s : PIT.Station I} {v : Viewer M}
  [s.U.CI]

theorem Renews.crop {r : Route M} {m} {w : Wage s.U v.lamp (Worth.Mask S)} {W d}
    (h : w.Renews s v r m) (good : Recipe.Good s w.recipe W d)
    (wide : ∀ x b, w.pose x b → W x)
    (up : ∀ y g, r.pitch y g → ∀ x, W x → W (x+y))
    (valid : ∀ y g n (φ : Flight M n), r.Works y g φ → φ.Valid s y) :
    (w.crop C).Renews s v r m := by
  intro y g n φ ok x b pose c a place
  refine (h y g n φ ok x b pose c a place).crop C ?_
  have larger (k : ℕ) : W (x+k • y) := by
    induction k with
    | zero => simpa using wide x b pose
    | succ _ ih =>
      rw [succ_nsmul, ← add_assoc]
      exact up _ _ ok.1 _ ih
  obtain ⟨_, sw⟩ := place.1
  exact fun i => good.total_crop C (larger _)
    ((valid _ _ _ _ ok).floats sw place.2.1 place.2.2 i)

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
