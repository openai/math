module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal
public import OAI.NumberTheory.Langlands.LatticeModifications.SnapSplit.Split
public import Mathlib.Tactic.Linarith

/-!
# Thin tangent screens

These screens, like crystal density criteria, are on the evaluation side.
Cost thus takes the rank of a projection **off the complementary mask**.
All widths and prices here belong to the ambient microscopic system;
we do not quotient or put in coordinates on the windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal


open MeasureTheory
open scoped Pointwise ENNReal

/-- Boolean masks with prescribed spectral gaps, on a finite-width
layer in valuation space (i.e., after valuation cuts and trim). -/
structure Screen (I : Type*) [Fintype I] {C : Ac} [Abel C] [EMeasured C] (X : C) where
  B : ℝ
  B_pos : 0 < B
  u : ℝ
  u_pos : 0 < u
  mask : Set (I → ℝ) → Sb X
  eGap {s t} : MeasurableSet s → MeasurableSet t →
    (elen C).eGap (mask s) (mask t) =
      ENNReal.ofReal (u * volume.real ((s \ t) ∩ simplex 1 B))

variable {I : Type*} [Fintype I]

namespace Screen

section one

variable {C : Ac} [Abel C] [EMeasured C] {X : C} (x : Screen I X)

abbrev region : Set (I → ℝ) := simplex 1 x.B
def lo : Sb X := x.mask ∅
def hi : Sb X := x.mask Set.univ
def size (s : Set (I → ℝ)) := x.u * volume.real (s ∩ x.region)

/-- Cost fraction on projection to s (value is zero if empty denominator). -/
def cost (a : Sb X) (s : Set (I → ℝ)) : ℝ :=
  ((elen C).eGap a (x.mask sᶜ)).toReal / x.size s

variable {s t : Set (I → ℝ)}

lemma mono (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    x.mask s ≤ x.mask t := by
  rw [← (elen_faithful C).eGap_eq_zero, x.eGap hs ht, Set.sdiff_eq_empty.mpr h]
  simp

lemma union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    x.mask (s ∪ t) = x.mask s ⊔ x.mask t := by
  have hu := hs.union ht
  have h := sup_le (x.mono hs hu Set.subset_union_left)
    (x.mono ht hu Set.subset_union_right)
  refine le_antisymm ((elen_faithful C).eGap_eq_zero.mp ?_) h
  have e := (elen C).eGap_chain h le_sup_right
  rw [(elen C).eGap_sup_left _ le_rfl, x.eGap hs ht, x.eGap hu ht,
    show (s ∪ t) \ t = s \ t by ext; simp] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (e.trans (zero_add _).symm)

lemma inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    x.mask (s ∩ t) = x.mask s ⊓ x.mask t := by
  have hi := hs.inter ht
  have h := le_inf (x.mono hi hs Set.inter_subset_left)
    (x.mono hi ht Set.inter_subset_right)
  refine le_antisymm h ((elen_faithful C).eGap_eq_zero.mp ?_)
  have e := (elen C).eGap_chain inf_le_right h
  rw [(elen C).eGap_inf_right _ le_rfl, x.eGap ht hs, x.eGap ht hi,
    show t \ (s ∩ t) = t \ s by ext; simp] at e
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (e.trans (add_zero _).symm)

lemma lo_le (hs : MeasurableSet s) : x.lo ≤ x.mask s :=
  x.mono MeasurableSet.empty hs (Set.empty_subset _)

lemma le_hi (hs : MeasurableSet s) : x.mask s ≤ x.hi :=
  x.mono hs MeasurableSet.univ (Set.subset_univ _)

lemma lo_le_hi : x.lo ≤ x.hi := x.lo_le MeasurableSet.univ

lemma size_nonneg (s) : 0 ≤ x.size s := mul_nonneg x.u_pos.le measureReal_nonneg

lemma cost_nonneg (a s) : 0 ≤ x.cost a s := div_nonneg ENNReal.toReal_nonneg (x.size_nonneg _)

lemma eGap_mask (hs : MeasurableSet s) :
    (elen C).eGap (x.mask s) x.lo = ENNReal.ofReal (x.size s) := by
  simpa using! x.eGap hs MeasurableSet.empty

lemma eGap_compl (hs : MeasurableSet s) :
    (elen C).eGap x.hi (x.mask sᶜ) = ENNReal.ofReal (x.size s) := by
  simpa using! x.eGap MeasurableSet.univ hs.compl

lemma eGap_lt {a b} (ha : a ≤ x.hi) (hb : x.lo ≤ b) : (elen C).eGap a b < ⊤ :=
  ((elen C).eGap_mono_left ha b).trans_lt
    (((elen C).eGap_anti_right _ hb).trans_lt
      ((x.eGap_mask MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top))

lemma cost_le_one {a} (ha : a ≤ x.hi) (hs : MeasurableSet s) : x.cost a s ≤ 1 := by
  by_cases h : x.size s = 0
  · simp [cost, h]
  rw [cost, div_le_one (lt_of_le_of_ne (x.size_nonneg _) (Ne.symm h))]
  refine (ENNReal.toReal_mono (x.eGap_lt le_rfl (x.lo_le hs.compl)).ne
    ((elen C).eGap_mono_left ha _)).trans ?_
  rw [x.eGap_compl hs, ENNReal.toReal_ofReal (x.size_nonneg _)]

end one

variable {C₁ C₂ C₃ : Ac} [Abel C₁] [Abel C₂] [Abel C₃]
  [EMeasured C₁] [EMeasured C₂] [EMeasured C₃]
  {X : C₁} {Y : C₂} {Z : C₃}
  (x : Screen I X) (y : Screen I Y) (z : Screen I Z)
  (R : RAM (Sb X)ᵒᵈ (Sb Y)ᵒᵈ (Sb Z)ᵒᵈ)

/-- Spectral support form of the product law. -/
structure Splits : Prop where
  total : z.B = x.B + y.B
  support {a b c : Set (I → ℝ)} :
    MeasurableSet a → MeasurableSet b → MeasurableSet c → Disjoint (a + b) c →
      R.rel (x.mask aᶜ) (y.mask bᶜ) (z.mask c)

/-- Packet estimate at a given tolerance (single split). -/
def Single (Q : Aperture I) (T : Tolerance) : Prop :=
  ∀ (p q : I → ℝ) (a b : ℝ), 0 < a → 0 < b → b < T.δ * a →
    Q.packet p a ⊆ interior x.region → Q.packet q b ⊆ interior y.region →
    ∀ (u : Sb X) (v : Sb Y) (w : Sb Z),
      u ∈ Set.Icc x.lo x.hi → v ∈ Set.Icc y.lo y.hi → w ∈ Set.Icc z.lo z.hi →
      R.rel u v w →
      y.cost v (Q.packet q b) ≤ T.δ →
      z.cost w (Q.packet (p+q) (a+b)) ≤ x.cost u (Q.packet p a) + T.ε

namespace Splits

variable {x y z R} (h : Splits x y z R)

include h

lemma layer : R.rel x.lo y.lo z.lo := by
  simpa using! h.support MeasurableSet.univ MeasurableSet.univ MeasurableSet.empty (by simp)

lemma left : R.rel x.hi y.lo z.hi := by
  simpa using! h.support MeasurableSet.empty MeasurableSet.univ MeasurableSet.univ (by simp)

lemma right : R.rel x.lo y.hi z.hi := by
  simpa using! h.support MeasurableSet.univ MeasurableSet.empty MeasurableSet.univ (by simp)

end Splits

end Screen

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal
