module

public import OAI.NumberTheory.RankCircuits.Bose.JetMove

/-! # Comparing fine digits and coarse digits -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose
open Polynomial OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Device hiding X

variable {S K I : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) [Fintype I]

lemma Device.bill_pi_le {A : Type} [CommSemiring A] [Algebra K A]
    (r : Reader S K A)
    (D E : I → Device S A) (c : I → ℝ) (h : ∀ i, Le P (D i) ((E i).bonus (c i))) :
    bill P r (pi D) ≤ bill P r (pi E) + (↑(∑ i, c i) : EReal) := by
  rw [← bill_bonus]
  refine ((pi_le_pi h).test r).trans_eq (Same.test ?_ _)
  exact same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl)
    (fun _ => Finset.sum_add_distrib)

namespace Jet

variable (row : S) (site : I → S)

def thin (d : ℝ) (a : I → ℝ) :=
  bill P (fine row (-d) (lcoeff K))
    (pi fun i => fine (site i) (a i) (fun n => X ^ n))

def thick (d : ℝ) (a : I → ℝ) :=
  bill P (coarse row (-d) Jet.read)
    (pi fun i => coarse (site i) (a i) (pulse (K:=K)))


private lemma deg {B : Type} {L : Layout S B} {u t : B → K} {w d : B → ℝ}
    (hd : L.IsScore d) (he : ∀ b, d b ≤ 0 → u b = t b)
    (hz : ∀ b, d b ≠ 0 → u b = 0) :
    P.sector L w u ≤ P.sector L w t :=
  P.sector_le_deg_zero hd w (fun b h => (he b h.le).symm.trans (hz b h.ne))
    (fun b h => he b h.le) (fun b h => not_not.mp (mt (hz b) h))

lemma thick_le (a : I → ℝ) (ha : ∀ i, a i ≤ 0) :
    thick P row site 0 a ≤ thin P row site 0 a + (↑(∑ i, -a i) : EReal) := by
  unfold thick thin
  rw [neg_zero]
  have h := Device.bill_pi_le P (fine row 0 (lcoeff K)) _ _ _
    (fun i => encode_le P (site i) (ha i))
  refine le_trans ?_ ((bill_pair_le P row _).trans h)
  unfold bill price
  refine deg P ((Layout.isScore_atom row (fun r : Slot => (r.1:ℝ))).prod
    (.pi (fun i => Layout.isScore_atom (site i) (fun r : Slot => -(r.1:ℝ))))) ?_ ?_

  · rintro ⟨r,b⟩ d
    rw [Finset.sum_neg_distrib,← sub_eq_add_neg,sub_nonpos] at d
    exact (prod_pulse b r).trans (prod_encode b r (by exact_mod_cast d)).symm
  · rintro ⟨r,b⟩ d
    rw [Finset.sum_neg_distrib,← sub_eq_add_neg,Ne,sub_eq_zero] at d
    exact (prod_pulse b r).trans (ite_eq_right (by exact_mod_cast d))

lemma thin_le (d : ℝ) (a : I → ℝ) (hd : 0 ≤ d) (ha : ∀ i, 0 ≤ a i) :
    thin P row site d a ≤ thick P row site d a + (↑(∑ i, a i) : EReal) := by
  obtain ⟨r,he,hr⟩ := bill_radix P row (neg_nonpos.mpr hd)
  have h := Device.bill_pi_le P (fine row (-d) r) _ _ _
    (fun i => radix_le P (site i) (ha i))
  refine le_trans ?_ (h.trans (add_le_add (hr _) le_rfl))
  unfold thin bill price
  refine deg P ((Layout.isScore_atom row (fun r : ℕ => -(r:ℝ))).prod
    (.pi (fun i => Layout.isScore_atom (site i) (fun r : ℕ => (r:ℝ))))) ?_ ?_
  · rintro ⟨e,n⟩ hv
    rw [neg_add_eq_sub,sub_nonpos] at hv
    have hv' : ∑ i, n i ≤ e := by exact_mod_cast hv
    change (∏ i, X ^ n i).coeff e = r e (∏ i, atPair (radix (n i)))
    rw [← map_prod,he _ _ (by rwa [prod_radix_degree]),
      prod_radix_coeff _ hv', Finset.prod_pow_eq_pow_sum, coeff_X_pow]

  · rintro ⟨e,n⟩ hv
    rw [neg_add_eq_sub,Ne,sub_eq_zero] at hv
    have he : ∑ i, n i ≠ e := by exact_mod_cast hv
    change (∏ i, X ^ n i : K[X]).coeff e = 0
    rw [Finset.prod_pow_eq_pow_sum, coeff_X_pow, ite_eq_right he.symm]


open scoped Classical

private abbrev bit (row : S) (site : I → S) : Device S K where
  X := Bool × (I → Bool)
  loc := (Layout.atom row Bool).prod (.pi (fun i => .atom (site i) Bool))
  w := fun _ => 0
  isScore := .const _ _
  val := ∑ b, fun p => if p = (b,fun _ => b) then 1 else 0

private lemma bit_val (b : Bool) (u : I → Bool) :
    (bit (K:=K) row site).val (b,u) = ∏ i, (if u i = b then 1 else 0) := by
  unfold bit
  dsimp
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · by_cases h : u = fun _ => b
    · simp [h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
      simp [h]
  · intro c _ h; simp [Ne.symm h]
  · simp

private lemma bit_cost :
    (bit row site).price P =
      (↑(W (insert row (Finset.univ.image site)) * Real.log 2) : EReal) := by
  have hn : (bit (K:=K) row site).val ≠ 0 := fun h => by
    have := congrFun h (true,fun _ => true)
    rw [bit_val] at this
    simp at this
  unfold price
  rw [show (bit (K:=K) row site).w = fun _ => 0 from rfl, P.sector_zero_score _ hn]

  unfold FlexPrice.real
  dsimp only [bit]
  rw [P.val_label_soft (s:=insert row (Finset.univ.image site)) (by simp),soft_const]
  · simp
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
        (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))))
  · intro s hs b c h
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact h.1 rfl
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hs
    exact h.2 i rfl

lemma thick_eq (d : ℝ) (a : I → ℝ) :
    thick P row site d a = thin P row site (2*d) (fun i => 2*a i) +
      (↑(W (insert row (Finset.univ.image site)) * Real.log 2) : EReal) := by
  unfold thick thin bill
  rw [← bit_cost P, ← price_prod]
  let e : Slot × (I → Slot) ≃ (ℕ × (I → ℕ)) × (Bool × (I → Bool)) :=
    { toFun := fun p => ((p.1.1,fun i => (p.2 i).1),p.1.2,fun i => (p.2 i).2)
      invFun := fun p => ((p.1.1,p.2.1),fun i => (p.1.2 i,p.2.2 i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply price_eq P e
  · exact fun _ _ _ h => ⟨⟨fun g => (congrArg (fun p : Slot => p.1)) (h.1 g),
      fun i g => (congrArg (fun p : Slot => p.1)) (h.2 i g)⟩, ⟨fun g => (congrArg (fun p : Slot => p.2)) (h.1 g),
      fun i g => (congrArg (fun p : Slot => p.2)) (h.2 i g)⟩⟩
  · rintro ⟨r,b⟩
    change Jet.read r (∏ i, pulse (b i)) =
      (∏ i, X^(b i).1).coeff r.1 * (bit row site).val (r.2,fun i => (b i).2)
    rw [prod_pulse, Finset.prod_pow_eq_pow_sum,coeff_X_pow,bit_val]
    split <;> simp
  · rintro ⟨r,b⟩
    change 2 * -d * r.1 + _ = (-(2*d) * r.1 + _) + 0
    rw [mul_neg,add_zero]
    rfl
