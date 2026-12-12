module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ProductStates

/-!
# Finite products, with peeling

After OAI.NumberTheory.Transcendence.Schanuel.Pad.Pile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit BundleLabels

/-- Pile distance price. -/
lemma Bond.fan_est {κ : Type} [Fintype κ] {d : ℝ} {g : κ → ℝ} {a : Bond} {n : ℕ}
    (sq : d ^ 2 = ∑ i, g i ^ 2) (nn : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ a.fee n) :
    d ≤ (a.fan κ).fee n := by
  refine le_of_sq_le_sq ?_ (Bond.fee_nonneg _ _)
  rw [sq]
  refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (nn i) (h i) 2)).trans ?_
  unfold Bond.fee
  simp [Bond.fan, Nat.card_eq_fintype_card, mul_pow]
  ring_nf; exact le_rfl

namespace DigitBand
variable {ι κ : Type}

def peel (ι : Type) (i : κ) : (ι ⊕ ({j // j ≠ i} × ι)) ≃ κ × ι :=
  Equiv.ofBijective (Sum.elim (Prod.mk i) fun p => (p.1.1,p.2)) (by
    constructor
    · rintro (x|⟨⟨j,hj⟩,x⟩) (y|⟨⟨k,hk⟩,y⟩) h
      · cases h; rfl
      · exact (hk (congrArg Prod.fst h).symm).elim
      · exact (hj (congrArg Prod.fst h)).elim
      · cases h; rfl
    · rintro ⟨j,x⟩
      by_cases h : j = i
      · subst j; exact ⟨.inl x,rfl⟩
      · exact ⟨.inr (⟨j,h⟩,x),rfl⟩)

abbrev block (B : DigitBand (κ × ι)) (i : κ) := B.pull (Prod.mk i)
abbrev rest (B : DigitBand (κ × ι)) (i : κ) := (B.pull (peel ι i)).pull Sum.inr

variable [Digit] {A : Arena} (B : DigitBand (κ × ι))

lemma label_pile [Fintype κ] {Ω : Type} (f : Ω → Labels B)
    (x : (i : κ) → A (Labels (B.block i))) :
    label f (B.pile x) =
      ∏ i, label (fun ω j => f ω (i,j)) (x i) := by
  rw [pile, label_run, label_packPi]
  rfl

lemma sq_pile [Fintype κ] (x y : (i : κ) → A (Labels (B.block i))) :
    dist (B.pile x) (B.pile y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [pile, pile, dist_run, Arena.sq_packPi]

variable [Finite κ]

lemma pile_peel (i : κ) (x : (j : κ) → A (Labels (B.block j))) :
    B.pile x = run (B.relabel (peel ι i)).toEquiv
      ((B.pull (peel ι i)).stitch (x i)
        ((B.rest i).pile (fun j => x j.1))) := by
  classical
  let := Fintype.ofFinite κ
  apply label_injective
  erw [label_pile, label_run, stitch, label_run, label_pack, label_pile,
    Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rfl

lemma caps_pile [Arena.Facts] {l u : ℝ} (hle : l ≤ u)
    {x : (j : κ) → A (Labels (B.block j))} (h : ∀ j, Arena.Caps l u (x j)) :
    Arena.Caps l u (B.pile x) :=
  (((Arena.caps_packPi _ _ _).mpr ⟨hle,h⟩).run B.rows.symm)

section Split
variable {B L H : DigitBand (κ × ι)}

omit [Digit] [Finite κ] in
lemma Parts.block (p : B.Parts L H) (i : κ) :
    (B.block i).Parts (L.block i) (H.block i) := fun j => p (i,j)

lemma Parts.splice_pile (p : B.Parts L H) (x : (j : κ) → A (Labels (L.block j)))
    (y : (j : κ) → A (Labels (H.block j))) :
    p.splice (L.pile x) (H.pile y) =
      B.pile (fun j => (p.block j).splice (x j) (y j)) := by
  let := Fintype.ofFinite κ
  apply label_injective
  rw [splice, label_run, label_pack, label_pile, label_pile, label_pile,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [splice, label_run, label_pack]; rfl

variable [Finite ι]

lemma pile_anchor (B : DigitBand (κ × ι)) (s : ℝ) :
    B.pile (fun _ => A.anchor _ s) = A.anchor _ s := by
  rw [pile, ← Arena.anchor_pi, A.run_anchor]

lemma Parts.splits_pile (p : B.Parts L H) {t : Therm} {s : Tail} {a : Bond} {n : ℕ}
    {x : (j : κ) → A (Labels (B.block j))}
    (h : ∀ j, (p.block j).Splits t s (x j) (a.fee n)) :
    p.Splits t s (B.pile x) ((a.fan κ).fee n) := by
  let := Fintype.ofFinite κ
  cases s <;> choose y d using h
  · refine ⟨H.pile y, ?_⟩
    rw [← pile_anchor, p.splice_pile]
    exact Bond.fan_est (sq_pile ..) (fun _ => dist_nonneg) d
  · refine ⟨L.pile y, ?_⟩
    rw [← pile_anchor, p.splice_pile]
    exact Bond.fan_est (sq_pile ..) (fun _ => dist_nonneg) d

end Split
end DigitBand
end OAI.NumberTheory.Transcendence.PeriodBounds
