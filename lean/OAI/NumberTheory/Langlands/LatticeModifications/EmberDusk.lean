module

public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Silent
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.LatticeModifications.Choke

/-! Benefit minus spark, in an aperture of given depth. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open PIT

lemma gap_slack {α : Type*} [Lattice α] [Ranked α]
    {i h : α} (k : i ≤ h) (d) :
    gap h (i ⊔ d) = gap h d - gap i d := by
  rw [gap_eq,gap_eq,gap_eq,← sup_assoc,sup_eq_left.mpr k,sub_sub_sub_cancel_right]

variable {B : Bench} (s : Socket B) {X Y Z D E : B.N}

namespace Socket

def slack (m : Mor (X ⊗ₒ Y) Z) (f : Mor D (Y ⊗ₒ E)) (S : s.Jar X) (H L : s.Jar Z) :=
  gap H L - s.spark m f S L

def depth (τ : s.Watch) (Z : B.N) : s.Jar Z :=
  (τ.app (s.eye.eval Z)).push ⊤

def dusk (τ : s.Watch) (m : Mor (X ⊗ₒ Y) Z) (f : Mor D (Y ⊗ₒ E)) :=
  s.slack m f ⊤ ⊤ (s.depth τ Z)

abbrev night (τ : s.Watch) (H L : s.Jar Z) :=
  L ⊔ (τ.app (s.eye.eval Z)).push H

lemma slack_bills (m : Mor (X ⊗ₒ Y) Z)
    {c : Coin B Y} {f : Mor D (Y ⊗ₒ E)} (r : Exposes c f)
    {S : s.Jar X} {H L : s.Jar Z} (h : s.Silent S) (k : s.Silent L)
    (sends : (s.eye.map (spend m c)).push S ≤ H) :
    gap H ((s.eye.map (spend m c)).push S ⊔ L) = s.slack m f S H L := by
  rw [slack,gap_slack sends,s.silent_score m r h k]

lemma dusk_bills (m : Mor (X ⊗ₒ Y) Z)
    {c : Coin B Y} {f : Mor D (Y ⊗ₒ E)} (r : Exposes c f)
    {τ} (w : s.Whisk τ) :
    gap ⊤ ((s.eye.map (spend m c)).range ⊔ (τ.app _).range) = s.dusk τ m f := by
  rw [← Mor.push_top,← Mor.push_top]
  exact s.slack_bills m r s.silent_top (s.silent_clock w s.silent_top) le_top
end Socket

abbrev fittedDusk (p : Lamp B) (h : p.eye.Fitted) : Socket B := ⟨_,_,h⟩

lemma dusk_damage (p : Lamp B) (h : p.eye.Fitted) (w : p.Compatible p.τ)
    (m : Mor (X ⊗ₒ Y) Z)
    {c : Coin B Y} {f : Mor D (Y ⊗ₒ E)} (r : Exposes c f) :
    p.factor * (fittedDusk p h).dusk p.τ m f ≤ p.damage (spend m c) := by
  rw [← Socket.dusk_bills _ m r (fun X Y => (w X Y).symm),Lamp.damage,p.ν_gap]
  exact le_add_of_nonneg_left (p.ν_nonneg _)

lemma dusk_put {I : Type} {M : Machine I} {i : I}
    {A B C : Supply.Tokens} (e : deg A + deg B = deg C)
    (p : Lamp (M.bench i)) (h : p.eye.Fitted) (w : p.Compatible p.τ)
    {c : EntryCoin M i B} {D E : M.N i}
    {f : Mor D (M.V i B ⊗ₒ E)} (r : Exposes c f) :
    p.factor * (fittedDusk p h).dusk p.τ ((M.R i).mul e) f ≤ p.damage (put M i A B C c) := by
  rw [← M.mul_grade i e]
  exact dusk_damage p h w _ r

end OAI.NumberTheory.Langlands.LatticeModifications
