module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
Exact recovery under same revenue.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Revenue
open Mask OrderDual

variable {C : Ac} [Abel C] [Measured C] {X Y : C}
 {M : Type*} [GeneralizedBooleanAlgebra M]
 {K : M → Sb X} {L : M → Sb Y} {μ : M → ℝ} {f : Mor X Y}

theorem push_tight (a : Revenue K μ) (b : Revenue L μ)
    (i : f.IsIso) (h : ∀ m, f.push (K m) ≤ L m) (m : M) :
    f.push (K m) = L m := by
  obtain ⟨s, r⟩ := (revenue_iff b.mass).mp b
  have t : Split (toDual ∘ f.push ∘ K) μ := by
    apply split_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · change f.push (K ⊥) = ⊤
      rw [a.bot, Mor.push_top, i.epic.range]
    · intro p q
      change f.push (K (p⊔q)) = f.push (K p) ⊓ f.push (K q)
      rw [a.sup, i.monic.push_inf]
    · intro p
      dsimp only [Function.comp_apply]
      rw [rk_flip]
      apply le_trans _ (a.bound p)
      apply le_of_add_le_add_left (a := (len C).sb (f.push (K p)))
      rw [Length.sb_add_quot, Length.sb_push_monic _ i.monic, Length.sb_add_quot]
      exact ((len C).iso i.iso).ge
  have e := r.recovery s.mono h t
  exact congrFun e.symm m

end Revenue

namespace Cuisine
open PIT

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
 {s : Station I} {p : Lamps M}
 {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe s.U p Z} {wide : Qty → Prop} {fee : Qty → Z → ℝ}

theorem Recipe.Good.sends_exact (g : r.Good s wide fee) {x a y m b y' m' c}
    (w : wide x) (u : Swell M s x a y m c) (v : Swell M s x b y' m' c)
    (yr : ∀ᶠ i in s.U.f, y i ≤ y' i)
    (f : Tape M a b) (h : (mealMap s.U p f).IsIso) (z : Z) :
    (mealMap s.U p f).push (r.k x a z) = r.k x b z :=
  Revenue.push_tight (g.earns w u) (g.earns w v) h (g.sends w u w v le_rfl yr f) z

end Cuisine

end OAI.NumberTheory.Langlands.LatticeModifications
