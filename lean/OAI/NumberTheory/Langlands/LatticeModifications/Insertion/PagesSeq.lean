module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.OrderPrice

/-!
# Multi-stage prices
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open Filter Set

/-- A menu `claim` pays two others in sequence. -/
def Funds (claim c d : ℝ → ℝ → Prop) : Prop :=
  ∀ l u, claim l u → ∃ a b r s, c a b ∧ d r s ∧
    max l 0 ≤ max a 0 + max r 0 ∧ max b 0 + max s 0 ≤ max u 0

private lemma connect {p₀ p₁ r₀ r₁ : ℝ} (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁) (k : 0 ≤ r₀)
    (claim c d : ℝ → ℝ → Prop) :
    ∃ q₀ ∈ Icc 0 p₀, ∃ q₁ ∈ Icc 0 p₁, Funds claim c d →
      Handles claim p₀ p₁ r₀ r₁ →
        Handles c p₀ p₁ q₀ q₁ ∧ Handles d q₀ q₁ r₀ r₁ := by
  by_cases h : Funds claim c d ∧ Handles claim p₀ p₁ r₀ r₁
  swap
  · exact ⟨0,⟨le_rfl,h₀⟩,0,⟨le_rfl,h₁⟩,fun f g => (h ⟨f,g⟩).elim⟩
  rcases h.2 with ⟨e,f,g⟩|⟨l,u,v,m,n⟩
  · exact ⟨0,⟨le_rfl,h₀⟩,0,⟨le_rfl,h₁⟩,fun _ _ => ⟨.inl ⟨e,f,le_rfl⟩,.inl ⟨rfl,rfl,g⟩⟩⟩
  obtain ⟨a,b,r,s,y,z,lo,hi⟩ := h.1 _ _ v
  refine ⟨max (p₀ - max a 0) 0, ⟨le_max_right ..,
    max_le (sub_le_self _ (le_max_right ..)) h₀⟩,
    max (p₁ - max b 0) 0, ⟨le_max_right ..,
    max_le (sub_le_self _ (le_max_right ..)) h₁⟩, fun _ _ =>
    ⟨.inr ⟨_,_,y,le_max_left ..,?_⟩, .inr ⟨_,_,z,?_,?_⟩⟩⟩
  · rcases le_total (p₁ - max b 0) 0 with e|e
    · left; rw [max_eq_right e]; exact le_max_right ..
    · right; rw [max_eq_left e, sub_add_cancel]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) (add_nonneg k (le_max_right ..))
  · exact n.imp_right fun x => le_trans (by linarith) (le_max_left ..)

variable {I : Type*} {U : UFrame I} {S : I → Type*}
    {A B C : Type*}
    [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    [Lattice B] [Ranked B] [Lowers B] [OrderBot B]
    [Lattice C] [Ranked C] [Lowers C] [OrderBot C]
    {P : OrderSheet U S A} {Q : OrderSheet U S B} {R : OrderSheet U S C}
    {H : ℝ} {claim c d : (Σ i, S i) → ℝ → ℝ → Prop}

lemma Page.weaken {p q} (h : Page P H p) (w : P.writes = Q.writes)
    (k : ∀ y, q y ∈ Icc 0 (p y)) : Page Q H q where
  pos := by rw [← w]; exact h.pos.subset fun y hy => lt_of_lt_of_le hy (k y).2
  bound y := ⟨(k y).1,(k y).2.trans (h.bound y).2⟩

lemma PaysPages.trans (f : PaysPages P Q H c) (g : PaysPages Q R H d)
    (w : ∀ᶠ y in U.sites S, Funds (claim y) (c y) (d y)) :
    PaysPages P R H claim := by
  refine ⟨f.same.trans g.same, ?_⟩
  intro p₀ p₁ r₀ r₁ a b x z h
  choose q₀ low q₁ high t using fun y => connect (r₁ := r₁ y)
    (a.bound y).1 (b.bound y).1 (x.bound y).1 (claim y) (c y) (d y)
  have l := a.weaken f.same low
  have u := b.weaken f.same high

  exact (g.gap_le l u x z ((w.and h).mono fun y e => (t y e.1 e.2).2)).trans
    (f.gap_le a b l u ((w.and h).mono fun y e => (t y e.1 e.2).1))

lemma PaysPages.refl (h : ∀ᶠ y in U.sites S, ∀ l u, claim y l u → l ≤ 0) :
    PaysPages P P H claim := by
  refine ⟨rfl, ?_⟩
  intro p₀ p₁ q₀ q₁ a b r s k
  have old : P.take p₀ ≤ P.take q₀ := by
    apply a.files.take_mono r.files
    filter_upwards [h,k] with y h k t
    obtain ⟨l,u,w,m,-⟩ := k.resolve_left (fun e => t.ne' e.1)
    simpa only [max_eq_right (h l u w),sub_zero] using m
  refine le_trans ?_ (gap_anti_right old _)
  rw [gap_eq, gap_eq]
  refine sub_le_sub (rk_mono (sup_le ?_ le_sup_right)) le_rfl
  rw [← b.files.take_max r.files]
  apply s.files.take_mono (b.files.max r.files)
  filter_upwards [k] with y k _
  rcases k with ⟨_,_,m⟩|⟨l,u,_,_,m|m⟩
  · exact m.trans (le_max_right ..)
  · exact m.trans (le_max_right ..)
  · exact ((le_add_of_nonneg_right (le_max_right ..)).trans m).trans (le_max_left ..)

variable {J : Type*}

/-- Funding a finite set of charges jointly. -/
def Bills (s : Finset J) (unit : J → ℝ → ℝ → Prop) (l u : ℝ) : Prop :=
  ∃ a b : J → ℝ, (∀ i ∈ s, unit i (a i) (b i)) ∧
    l ≤ ∑ i ∈ s, max (a i) 0 ∧ ∑ i ∈ s, max (b i) 0 ≤ max u 0


/-- Compose from a finite family of blocks.

`book s` has the charges `s` left to pay. In particular, `book t` is
the source. `book ∅` is the reserve. -/
lemma payBills [DecidableEq J] (unit : J → (Σ i, S i) → ℝ → ℝ → Prop)
    {Z : Finset J → Type*} [∀ s, Lattice (Z s)] [∀ s, Ranked (Z s)] [∀ s, Lowers (Z s)]
    [∀ s, OrderBot (Z s)]
    (book : ∀ s, OrderSheet U S (Z s)) (t : Finset J)
    (pay : ∀ s j, j ∉ s → insert j s ⊆ t →
      PaysPages (book (insert j s)) (book s) H (unit j))
    (h : ∀ᶠ y in U.sites S, ∀ l u, claim y l u → Bills t (fun j => unit j y) l u) :
    PaysPages (book t) (book ∅) H claim := by
  induction t using Finset.induction_on generalizing claim with
  | empty =>
    apply PaysPages.refl
    filter_upwards [h] with y h l u w
    obtain ⟨_,_,_,m,-⟩ := h l u w
    simpa using m
  | @insert i t hi ih =>
    refine (pay t i hi le_rfl).trans
      (ih (claim := fun y => Bills t (fun j => unit j y))
        (fun s j a b => pay s j a (b.trans (Finset.subset_insert ..)))
        (.of_forall fun _ _ _ w => w)) ?_
    filter_upwards [h] with y h l u w
    obtain ⟨a,b,p,m,n⟩ := h l u w

    rw [Finset.sum_insert hi] at m n
    refine ⟨a i, b i, ∑ j ∈ t, max (a j) 0, ∑ j ∈ t, max (b j) 0,
      p i (by simp),
      ⟨a, b, fun j z => p j (by simp [z]), le_rfl, le_max_left ..⟩,
      max_le (m.trans (add_le_add le_rfl (le_max_left ..)))
        (add_nonneg (le_max_right ..) (le_max_right ..)), ?_⟩
    rw [max_eq_left (Finset.sum_nonneg fun _ _ => le_max_right ..)]
    exact n

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion

