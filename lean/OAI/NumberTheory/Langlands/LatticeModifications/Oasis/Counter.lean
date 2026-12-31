module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner.Invoice
public import OAI.NumberTheory.Langlands.Revenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Effective
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Store

@[expose] public section

set_option autoImplicit false

noncomputable section

/-!
# Propagating colength formulas through joins

Transfer the pricing and richness of a campaign, from the width-sales side
(`X`, FG reduction) to the payment side (`Y`, opposite order for kernel
prices). Only need equality for finite joins of rational coupons that are
valid for a common plaque.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Filter _root_.Topology Almanac

variable {M A X Y : Type*}
  [Lattice X] [OrderBot X] [Ranked X] [MetricSpace X] [RankMetric X] [CompleteSpace X]
  [Lattice Y] [OrderBot Y] [Ranked Y] [MetricSpace Y] [RankMetric Y] [CompleteSpace Y]

lemma subauction_tends {q : A → X} {s : Set A} {b : X} (h : IsLUB (q '' s) b) :
    Tendsto (fun t : Finset s => t.sup (fun i => q i)) atTop (𝓝 b) := by
  have bound (i : s) : q i ≤ b := h.1 ⟨_,i.property,rfl⟩
  have st := Stores.of_bound bound (le_refl _)
  have e := le_antisymm (st.least bound)
    (h.2 (by rintro _ ⟨i,hi,rfl⟩; exact st.upper ⟨i,hi⟩))
  rw [← e]
  exact st.tends

lemma subauction {p : A → X} {q : A → Y} {s : Set A} {a : X} {b : Y} {c : ℝ}
    (left : IsLUB (p '' s) a) (right : IsLUB (q '' s) b)
    (sales : ∀ t : Finset A, (∀ i ∈ t, i ∈ s) → rk (t.sup q) = c * rk (t.sup p)) :
    rk b = c * rk a := by
  classical
  refine tendsto_nhds_unique (continuous_rk.continuousAt.tendsto.comp (subauction_tends right))
    ((tendsto_const_nhds.mul
      (continuous_rk.continuousAt.tendsto.comp (subauction_tends left))).congr fun t => ?_)
  have h := sales (t.image Subtype.val) (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property)
  rw [Finset.sup_image,Finset.sup_image] at h
  exact h.symm

variable [GeneralizedBooleanAlgebra M]

structure Footing (s : M → Set A) (p : A → X) (q : A → Y) (x : M → X) (y : M → Y) (c : ℝ) :
    Prop where
  mono : Monotone s
  left i : IsLUB (p '' s i) (x i)
  right i : IsLUB (q '' s i) (y i)
  sales (i) (t : Finset A) : (∀ j ∈ t, j ∈ s i) → rk (t.sup q) = c * rk (t.sup p)

namespace Footing

variable {s : M → Set A} {p : A → X} {q : A → Y} {x : M → X} {y : M → Y} {c : ℝ}
  (h : Footing s p q x y c)
include h

lemma rk_eq (i) : rk (y i) = c * rk (x i) :=
  subauction (h.left i) (h.right i) (h.sales i)

lemma rk_sup (i j) : rk (y i ⊔ y j) = c * rk (x i ⊔ x j) := by
  refine subauction (p := p) (q := q) (s := s i ∪ s j) ?_ ?_ ?_
  · rw [Set.image_union]
    exact (h.left i).union (h.left j)
  · rw [Set.image_union]
    exact (h.right i).union (h.right j)
  · intro t ht
    exact h.sales (i ⊔ j) t fun a ha =>
      Set.union_subset (h.mono le_sup_left) (h.mono le_sup_right) (ht a ha)

variable {μ : M → ℝ}

lemma split (cn : 0 ≤ c) (l : Mask.Split x μ) :
    Mask.Split y (fun i => c * μ i) := by
  have ym : Monotone y := fun i j ij =>
    (h.right i).2 fun _ ha => (h.right j).1 (Set.image_mono (h.mono ij) ha)
  obtain ⟨z,g,b⟩ := Mask.split_iff.mp l
  refine Mask.split_iff.mpr ⟨?_, fun i j => ?_,
    fun i => (h.rk_eq i).le.trans (mul_le_mul_of_nonneg_left (b i) cn)⟩
  · by_contra ne
    have lt := rk_strictMono (lt_of_le_of_ne bot_le (Ne.symm ne))
    have e := h.sales ⊥ ∅ (by simp)
    rw [Finset.sup_empty, Finset.sup_empty, ← z, ← h.rk_eq] at e
    exact lt.ne e
  · by_contra ne
    have lt := rk_strictMono (lt_of_le_of_ne (sup_le (ym le_sup_left) (ym le_sup_right)) (Ne.symm ne))
    rw [h.rk_sup, h.rk_eq, g] at lt
    exact lt.false

lemma rich (cn : 0 ≤ c) (l : Mask.Rich x μ) :
    Mask.Rich y (fun i => c * μ i) := by
  intro Ω ε pos
  have bill (r : Finpartition Ω) :
      Mask.deficit y (fun i => c * μ i) r = c * Mask.deficit x μ r := by
    simp only [Mask.deficit,h.rk_eq,Finset.mul_sum,mul_sub]
  rcases cn.eq_or_lt with z|posc
  · obtain ⟨r,_⟩ := l Ω ε pos
    exact ⟨r, by rw [bill, ← z, zero_mul]; exact pos⟩
  · obtain ⟨r,hr⟩ := l Ω (ε / c) (div_pos pos posc)
    exact ⟨r, (bill r).trans_lt ((lt_div_iff₀' posc).mp hr)⟩

end Footing

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis

/-!
# Selling on an Era contact counter

From finite intersections of rational orders to kernels of full year
subdivision and revenue. Width-fare layer; coupons in the bounded
tariff space.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Almanac Anchor Filter OrderDual

variable [GenericKit.{0}] {B : Backdrop} {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
  {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

def Quorum (U : UFrame I) (P : Placard o b T s) (W : I → ℝ) : Prop :=
  ∀ {Ω} {d : b.Plaint (venues T)}, d.Good U Ω →
    ∃ t : b.Invoice (venues T), t.Good U Ω ∧ P.couponW U W d ≤ P.couponW U W t.plaint

variable {C : Ac} [Abel C] [Measured C] {V : C}

/-- Exact pricing on a finite counter with ratio `c`. -/
structure Counter (U : UFrame I) (P : Placard o b T s) (W : I → ℝ) (c : ℝ)
    (K : b.Invoice (venues T) → Sb V) : Prop where
  nonneg : 0 ≤ c
  quoteCost (Ω) (t : Finset (b.Invoice (venues T))) : (∀ d ∈ t, d.Good U Ω) →
    len C (t.inf K).quot = c * rk (t.sup fun d => P.couponW U W d.plaint)

section
variable {p : Nat.Primes} {l : S.Scope p} {b : Banner l a} {v : I → Venue l fun _ => a}
  {X : Type*} [CompleteLattice X]

def sweep (U : UFrame I) (K : b.Invoice v → X) (Ω : Plaque S) : X :=
  ⨅ d, ⨅ (_ : d.Good U Ω), K d

omit [GenericKit] in
lemma sweep_le {U} {d : b.Invoice v} {K : b.Invoice v → X} {Ω}
    (h : d.Good U Ω) : sweep U K Ω ≤ K d :=
  iInf₂_le d h

end

namespace Counter

variable [LengthComplete C] {U : UFrame I} [U.CI] {P : Placard o b T s}
  {W : I → ℝ} {c μ : ℝ} {K : b.Invoice (venues T) → Sb V}
  (h : Counter U P W c K)
  (dep : P.Deploys U μ W) (qu : Quorum U P W)
include h dep qu

lemma foot :
    Footing (fun Ω => {d : b.Invoice (venues T) | d.Good U Ω})
      (fun d => P.couponW U W d.plaint) (toDual ∘ K) (P.giftW U W)
      (toDual ∘ sweep U K) c where
  mono := fun _ _ i _ good => Banner.Plaint.Good.mono good i
  left Ω := by
    constructor
    · rintro _ ⟨d,gd,rfl⟩; exact dep.upper gd
    · intro y hy
      refine dep.least fun d gd => ?_
      obtain ⟨t,gt,le⟩ := qu gd
      exact le.trans (hy ⟨t,gt,rfl⟩)
  right Ω := by
    constructor
    · rintro _ ⟨d,gd,rfl⟩; exact sweep_le (K := K) gd
    · intro y hy
      change ofDual y ≤ sweep U K Ω
      exact le_iInf₂ fun d gd => hy ⟨d,gd,rfl⟩
  sales Ω t g := (rk_flip (t.inf K)).trans (h.quoteCost Ω t g)

lemma gross (Ω) : len C (sweep U K Ω).quot = c * rk (P.giftW U W Ω) := by
  have : CompleteSpace (Sb V)ᵒᵈ := inferInstanceAs (CompleteSpace (Sb V))
  exact (rk_flip _).symm.trans ((h.foot dep qu).rk_eq Ω)

lemma revenue (p : CompletePay (P.giftW U W) (budget μ)) :
    Revenue (sweep U K) (fun Ω => c * budget μ Ω) := by
  have ar : Mask.Add (area (S := S)) := Jordan.maskAdd_real _
  have paid : Mask.Add (fun Ω : Plaque S => c * budget μ Ω) :=
    ⟨by rw [budget,ar.bot,mul_zero,mul_zero], by
      intro x y d
      simp only [budget,ar.add d,mul_add]⟩
  have : CompleteSpace (Sb V)ᵒᵈ := inferInstanceAs (CompleteSpace (Sb V))
  have g := h.foot dep qu
  exact (revenue_iff paid).mpr ⟨g.split h.nonneg p.toSplit,
    g.rich h.nonneg (fun i ε h => (p.rich i ε h).exists)⟩

end Counter
end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
