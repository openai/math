module

public import OAI.NumberTheory.Langlands.LatticeModifications.Surface

/-!
# Prices

Insertion API, Paper 4 (§§40, 51 and contact). Compare a surface to the
surface of a reservation. E.g., the source uses worker signals as well
as reserve signals, and may come with a mask. We assume length units
chosen so the removed masses cancel in the comparison of gains.

This file indeed *defines* a price by its ability to compare marginal
length gains. We can thus speak of prices before knowing the actual
displacement calculus (or the format of the array budgets).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

variable {X A B : Type*} [TopologicalSpace X]
    [Lattice A] [Ranked A] [Lowers A]
    [Lattice B] [Ranked B] [Lowers B]

/-- An envelope through allowable prices (with a ceiling `H`). -/
structure Bid (P : Surface X A) (a : A) (D : Set X) (f : X → ℝ) (H : ℝ) : Prop where
  soft : Soft D f
  forms : P.Forms a D f
  bounded : ∀ x ∈ D, f x ≤ H

/-- The price guarantee through ceiling `H`. Think of removing workers
from source `P`, leaving surface `Q`. Any old bid on a subset `U` of `D`
must be consumable at the low price, and any new bid delivers its excess
at the high price. More precisely, take a reserve bid `g₀` high enough to
cover all old offers after taking off the low price, and another bid `g₁`.
If wherever the latter is giving more, it is on `U` and covered by the new
offers even at the high price, the gain from `g₀` to `g₁` is no larger than
the gain from old to new (gains measured as gaps).
-/
def Pricing (P : Surface X A) (Q : Surface X B) (D : Set X) (H : ℝ) (low high : X → ℝ) : Prop :=
  ∀ ⦃U E⦄, U ⊆ D → U ⊆ E → ∀ ⦃a₀ a₁ b₀ b₁ f₀ f₁ g₀ g₁⦄,
    Bid P a₀ U f₀ H → Bid P a₁ U f₁ H → Bid Q b₀ E g₀ H → Bid Q b₁ E g₁ H →
    (∀ x ∈ U, 0 < f₀ x → f₀ x - low x ≤ max 0 (g₀ x)) →
    (∀ x ∈ E, max 0 (g₀ x) < g₁ x → x ∈ U ∧ g₁ x + high x ≤ f₁ x) →
    gap b₁ b₀ ≤ gap a₁ a₀

variable {P : Surface X A} {Q : Surface X B} {a b : A} {D U : Set X}
  {f g low high : X → ℝ} {H K : ℝ}

namespace Bid

lemma mono (c : Bid P a D f H) (h : H ≤ K) : Bid P a D f K :=
  ⟨c.soft, c.forms, fun x hx => (c.bounded x hx).trans h⟩

lemma sub_const (c : Bid P a D f H) {s : ℝ} (h : 0 ≤ s) :
    Bid P (lower s a) D (fun x => f x - s) H :=
  ⟨c.soft.sub_const h, c.forms.lower h, fun x hx =>
    (sub_le_self _ h).trans (c.bounded x hx)⟩

open Classical in
lemma annex (c : Bid P a D f H) (d : Bid P b U g H)
    (s : U ⊆ D) :
    Bid P (a ⊔ b) D (fun x => if x ∈ U then max (f x) (g x) else f x) H := by
  let w x := if x ∈ U then max (f x) (g x) else f x
  have h : ∀ x ∈ D, w x ≤ H := by
    intro x hx
    dsimp only [w]
    split
    · exact max_le (c.bounded x hx) (d.bounded x ‹_›)
    · exact c.bounded x hx
  change Bid _ _ _ w _
  refine ⟨⟨⟨_, h⟩, fun z hz => ?_⟩, ?_, h⟩
  · convert (c.soft.isOpen z hz).union (d.soft.isOpen z hz) using 1
    ext x
    by_cases hx : x ∈ U
    · simp [w, hx, s hx]
    · simp [w, hx]
  · intro t ht z
    rw [lower_sup, sup_le_iff, c.forms _ ht, d.forms _ ht]
    constructor
    · rintro ⟨l, r⟩ x hx
      dsimp only [w]
      split
      · rw [← max_sub_sub_right, Surface.bears_max]
        exact ⟨l _ hx, r _ ‹_›⟩
      · exact l _ hx
    · intro k
      constructor
      · intro x hx; refine (k _ hx).down (sub_le_sub_right ?_ _)
        unfold w
        split
        · exact le_max_left ..
        · exact le_rfl
      · intro x hx; refine (k _ (s hx)).down (sub_le_sub_right ?_ _)
        simpa only [w, ite_eq_left hx] using le_max_right ..

lemma env [OrderBot A] (r : P.Rich D)
    (s : Soft D f) (h : ∀ x ∈ D, f x ≤ H) :
    Bid P (P.env D f) D f H :=
  ⟨s, r.forms s, h⟩

end Bid

namespace Pricing

/-- Price zero, doing nothing. -/
lemma identity (P : Surface X A) (D : Set X) (H : ℝ) :
    Pricing P P D H (fun _ => 0) (fun _ => 0) := by
  intro U E _ h a₀ a₁ b₀ b₁ f₀ f₁ g₀ g₁ old new l r lo hi
  simp only [sub_zero] at lo; simp only [add_zero] at hi
  have ho : a₀ ≤ b₀ := by
    apply old.forms.le
    intro x hx
    rcases le_or_gt (f₀ x) 0 with p|p
    · exact P.bears_free p
    · exact (l.forms.covers _ (h hx)).down ((le_max_iff.mp (lo _ hx p)).resolve_left p.not_ge)
  have hn : b₁ ≤ a₁ ⊔ b₀ := by
    apply r.forms.le
    intro x hx
    rcases le_or_gt (g₁ x) (max 0 (g₀ x)) with p|p
    · exact ((Surface.bears_max.mpr ⟨P.zero' .., l.forms.covers _ hx⟩).down p).up le_sup_right
    · obtain ⟨hx,p⟩ := hi x hx p
      exact ((new.forms.covers _ hx).down p).up le_sup_left
  apply (gap_mono_left hn _).trans
  apply le_trans _ (gap_anti_right ho _)
  rw [gap_eq, gap_eq, sup_assoc, sup_idem]

lemma restrict (p : Pricing P Q D H low high) (s : U ⊆ D) (h : K ≤ H) :
    Pricing P Q U K low high :=
  fun _ _ t v _ _ _ _ _ _ _ _ a b c d =>
    p (t.trans s) v (a.mono h) (b.mono h) (c.mono h) (d.mono h)

lemma weaken (p : Pricing P Q D H low high)
    {low' high' : X → ℝ} (l : ∀ x ∈ D, low' x ≤ low x)
    (u : ∀ x ∈ D, high x ≤ high' x) :
    Pricing P Q D H low' high' :=
  fun _ _ t v _ _ _ _ _ _ _ _ a b c d lo hi => p t v a b c d
    (fun _ hx h => (sub_le_sub_left (l _ (t hx)) _).trans (lo _ hx h))
    (fun _ hx h => have z := hi _ hx h; ⟨z.1, (add_le_add le_rfl (u _ (t z.1))).trans z.2⟩)

lemma shift (p : Pricing P Q D H low high) {s : ℝ} (h : 0 ≤ s) :
    Pricing P Q D H (fun x => low x + s) (fun x => high x + s) := by
  intro U E t v a₀ a₁ b₀ b₁ f₀ f₁ g₀ g₁ a b c d lo hi
  refine le_trans (p t v (a.sub_const h) (b.sub_const h) c d ?_ ?_) (gap_lower_le ..)
  · intro x hx fx
    rw [← sub_add_eq_sub_sub, add_comm s]
    exact lo x hx (fx.trans_le (sub_le_self _ h))
  · intro x hx gx
    rw [le_sub_iff_add_le, add_assoc]
    exact hi x hx gx

end Pricing
end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
