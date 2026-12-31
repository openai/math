module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Arrays

/-!
# Join of finite families of envelopes

If the same arrays can be used for two surveys, and we combine
the offers by taking the sup on each pose, the resulting earnings
envelope is the join of the two earnings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open Combinatorics.Langlands

open Emolument Filter

variable {I : Type} {U : UFrame I} {m : Emolument.Micro U} {X : I → Type*}
  {p : Offers m X}

/-- Bands can always be combined, staying in a single region. -/
def Consolidated (p : Offers m X) : Prop :=
  ∀ a b, ∃ c, ∀ᶠ i in U.f, p.band a i ∪ p.band b i ⊆ p.band c i

lemma Consolidated.union (hp : Consolidated p) {s t} (hs : p.Sparse s) (ht : p.Sparse t)
    [∀ i, DecidableEq (p.Pose i)] :
    p.Sparse (fun i => s i ∪ t i) := by
  obtain ⟨a,K,hs⟩ := hs
  obtain ⟨b,L,ht⟩ := ht
  obtain ⟨c,hc⟩ := hp a b
  refine ⟨c,K+L,?_⟩
  filter_upwards [hs,ht,hc] with i hs ht hc
  refine ⟨fun x hx => hc ((Finset.mem_union.mp hx).imp (hs.1 x) (ht.1 x)),?_⟩
  rw [add_mul]
  refine LE.le.trans ?_ (add_le_add hs.2 ht.2)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_union_le ..) (m.mass_pos i).le

/-- Change the readings for the same poses and bands. -/
def pay (p : Offers m X) (f : ∀ i, p.Pose i → X i) : Offers m X :=
  { p with offer := f }

variable [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, OrderBot (X i)]

theorem consolidated_join (p : Offers m X) (hp : Consolidated p)
    {A B : ∀ i, X i} {f g h : ∀ i, p.Pose i → X i}
    (ha : (pay p f).Envelope A) (hb : (pay p g).Envelope B)
    (hc : ∀ᶠ i in U.f, ∀ x, h i x = f i x ⊔ g i x) :
    (pay p h).Envelope (fun i => A i ⊔ B i) where
  covers s hs ε he := by
    filter_upwards [hc, ha.covers s hs _ (half_pos he), hb.covers s hs _ (half_pos he)]
      with i hi a b
    have le : (pay p h).join s i ≤ (pay p f).join s i ⊔ (pay p g).join s i := by
      refine Finset.sup_le fun x hx => ?_
      change h i x ≤ _
      erw [hi]
      exact sup_le_sup (Finset.le_sup hx) (Finset.le_sup hx)
    refine (gap_mono_left le _).trans ((gap_sup₂ ..).trans ?_)
    exact (add_le_add a b).trans (by rw [← add_mul, add_halves])
  approaches ε he := by
    classical
    obtain ⟨s,hs,a⟩ := ha.approaches _ (half_pos he)
    obtain ⟨t,ht,b⟩ := hb.approaches _ (half_pos he)
    let u : p.Array := fun i => s i ∪ t i
    refine ⟨u,hp.union hs ht,?_⟩
    filter_upwards [hc,a,b] with i hi a b
    have le : (pay p f).join s i ⊔ (pay p g).join t i ≤ (pay p h).join u i := by
      apply sup_le
      · refine Finset.sup_le fun x hx => LE.le.trans ?_ (Finset.le_sup (Finset.mem_union_left _ hx))
        change f i x ≤ h i x
        erw [hi]
        exact le_sup_left
      · refine Finset.sup_le fun x hx => LE.le.trans ?_ (Finset.le_sup (Finset.mem_union_right _ hx))
        change g i x ≤ h i x
        erw [hi]
        exact le_sup_right
    refine (gap_anti_right le _).trans ((gap_sup₂ ..).trans ?_)
    exact (add_le_add a b).trans (by rw [← add_mul, add_halves])

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
