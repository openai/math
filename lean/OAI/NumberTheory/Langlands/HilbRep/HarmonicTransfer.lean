module

public import OAI.NumberTheory.Langlands.HarmonicInduction

/-!
# Restriction and transfer

Paper 02 fc:flow:transfer. Transfer is the sum with the **left** action over left cosets;
equivalently use the pullback (right) action on the inverses, a system of right cosets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Function TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
    {A B : OpenSubgroup K} (V : HilbRep (TimeGroup A)) (h : B ≤ A)

abbrev fieldRes : HilbRep (TimeGroup B) where
  V := V
  ρ := V.ρ.comp (subincl h).toMonoidHom
  continuous_ρ x := (V.continuous_ρ x).comp (subincl h).continuous

def restrictField : V.flow →ₗᵢ[ℂ] (V.fieldRes h).flow where
  toFun x := ⟨x.val, fun k => x.prop (openIncl h k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

lemma restrictField_flow (t) :
    Semiconj (V.restrictField h) (V.flow.ρ t) ((V.fieldRes h).flow.ρ t) :=
  fun _ => rfl

abbrev relGroup := (openIncl h).toMonoidHom.range

lemma res_fixed (x : (V.fieldRes h).flow) {k} (hk : k ∈ relGroup h) :
    V.ρ (1,k) x.val = x.val := by
  obtain ⟨k,rfl⟩ := hk
  exact x.prop k

private lemma kmul (k j : A) (x) :
    V.ρ (1,k*j) x = V.ρ (1,k) (V.ρ (1,j) x) := by
  rw [← mul_apply_eq_comp, ← map_mul]
  simp

private lemma ktime (k : A) (t : Multiplicative ℝ) (x) :
    V.ρ (1,k) (V.ρ (t,1) x) = V.ρ (t,1) (V.ρ (1,k) x) := by
  simp [← mul_apply_eq_comp, ← map_mul]

lemma coset_indep (x : (V.fieldRes h).flow) (k j : A) (he : k⁻¹ * j ∈ relGroup h) :
    V.ρ (1,k) x.val = V.ρ (1,j) x.val := by
  calc V.ρ (1,k) x.val = V.ρ (1,k) (V.ρ (1,k⁻¹*j) x.val) := by rw [res_fixed V h x he]
       _ = _ := by rw [← kmul, mul_inv_cancel_left]

def coset (x : (V.fieldRes h).flow) (g : A ⧸ relGroup h) : V := V.ρ (1,g.out) x.val

lemma coset_eq (x : (V.fieldRes h).flow) (k : A) :
    V.coset h x k = V.ρ (1,k) x.val :=
  V.coset_indep h x _ k (QuotientGroup.eq.mp (Quotient.out_eq _))

lemma coset_action (x : (V.fieldRes h).flow) (k : A) (g) :
    V.ρ (1,k) (V.coset h x g) = V.coset h x (k • g) := by
  induction g using QuotientGroup.induction_on with
  | _ j =>
    change _ = V.coset h x (k * j)
    rw [coset_eq, coset_eq, kmul]

section

variable [IsTopologicalGroup K] [CompactSpace K]

local instance relFintype : Fintype (A ⧸ relGroup h) := Fintype.ofFinite _

private def sumCLM : (V.fieldRes h).flow →L[ℂ] V :=
  ∑ g : A ⧸ relGroup h, (V.ρ (1,g.out)).comp (V.fieldRes h).field.subtypeL

private lemma sumCLM_apply (x) :
    V.sumCLM h x = ∑ g, V.coset h x g := by
  rw [sumCLM, sum_apply]
  rfl

@[no_expose] def transfer : (V.fieldRes h).flow →L[ℂ] V.flow :=
  (V.sumCLM h).codRestrict V.field fun x k => by
    rw [sumCLM_apply, map_sum]
    simp only [coset_action]
    exact Equiv.sum_comp (MulAction.toPerm k) (V.coset h x)

theorem transfer_apply (x) :
    (V.transfer h x).val = ∑ g, V.coset h x g :=
  V.sumCLM_apply h x

lemma transfer_flow (t) :
    Semiconj (V.transfer h) ((V.fieldRes h).flow.ρ t) (V.flow.ρ t) := by
  intro x
  apply Subtype.ext
  rw [flow_apply, transfer_apply, transfer_apply, map_sum]
  exact Finset.sum_congr rfl fun g _ => V.ktime _ _ _

lemma transfer_restrict (x) :
    V.transfer h (V.restrictField h x) = (relGroup h).index • x := by
  apply Subtype.ext
  change _ = _ • x.val
  have he g : V.coset h (V.restrictField h x) g = x.val := x.prop _
  simp [transfer_apply, he, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- Projection formula. Take for f the product with a fixed-over-A class. -/
lemma transfer_proj (W : HilbRep (TimeGroup A)) (f : V →ₗ[ℂ] W)
    (hf : ∀ k, Semiconj f (V.ρ (1,k)) (W.ρ (1,k)))
    (x : (V.fieldRes h).flow) :
    f (V.transfer h x).val =
      (W.transfer h ⟨f x.val, fun k => by
        change W.ρ (1,openIncl h k) (f _) = _
        rw [← hf _ _, res_fixed V h x (show openIncl h k ∈ relGroup h from ⟨k,rfl⟩)]⟩).val := by
  rw [transfer_apply, transfer_apply, map_sum]
  exact Finset.sum_congr rfl fun g _ => hf _ _

lemma transfer_integral (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ k x, f (V.ρ (1,k) x) = f x)
    (x : (V.fieldRes h).flow) :
    f (V.transfer h x).val = (relGroup h).index * f x.val := by
  rw [transfer_apply, map_sum]
  simp [coset, hf, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end

variable {Δ : Type*} [Group Δ] {π : A →* Δ}
    (he : π.ker = relGroup h) (hs : Surjective π)

private def deckBase (g : Δ) : (V.fieldRes h).flow →L[ℂ] (V.fieldRes h).flow :=
  let k := (hs g).choose
  ((V.ρ (1,k)).comp (V.fieldRes h).field.subtypeL).codRestrict _ (fun x j => by
    change V.ρ (1,openIncl h j) (V.ρ (1,k) x.val) = _
    rw [← kmul]
    apply V.coset_indep h x
    have hj : π (openIncl h j) = 1 :=
      show openIncl h j ∈ π.ker from he.symm ▸ (show openIncl h j ∈ relGroup h from ⟨j,rfl⟩)
    rw [← he]
    simp [hj])

private lemma deckBase_apply (k x) :
    (V.deckBase h he hs (π k) x).val = V.ρ (1,k) x.val := by
  apply V.coset_indep h x (hs (π k)).choose k
  rw [← he]
  simp [(hs (π k)).choose_spec]

/-- Left Δ-action (right action via inverse). -/
@[no_expose] def deck :
    Δ →* ((V.fieldRes h).flow →L[ℂ] (V.fieldRes h).flow) where
  toFun := V.deckBase h he hs
  map_one' := ContinuousLinearMap.ext fun x => Subtype.ext (by
    rw [← map_one π, deckBase_apply]
    rw [show ((1,1) : TimeGroup A) = 1 from rfl, map_one]
    rfl)
  map_mul' := by
    rintro g d
    obtain ⟨k,rfl⟩ := hs g
    obtain ⟨j,rfl⟩ := hs d
    exact ContinuousLinearMap.ext fun x => Subtype.ext (by
      rw [← map_mul, deckBase_apply, mul_apply_eq_comp, deckBase_apply, deckBase_apply, kmul])

lemma deck_apply (k x) : (V.deck h he hs (π k) x).val = V.ρ (1,k) x.val :=
  V.deckBase_apply h he hs k x

lemma deck_flow (g t) :
    Function.Commute (V.deck h he hs g) ((V.fieldRes h).flow.ρ t) := by
  obtain ⟨k,rfl⟩ := hs g
  intro x
  apply Subtype.ext
  rw [deck_apply, flow_apply, flow_apply, deck_apply]
  exact V.ktime _ _ _

lemma range_restrict (x : (V.fieldRes h).flow) :
    x ∈ Set.range (V.restrictField h) ↔ ∀ g, V.deck h he hs g x = x := by
  constructor
  · rintro ⟨y,rfl⟩ g
    obtain ⟨k,rfl⟩ := hs g
    apply Subtype.ext
    rw [deck_apply]
    exact y.prop _
  · exact fun hx => ⟨⟨x.val, fun k => by rw [← V.deck_apply h he hs k x, hx]⟩, rfl⟩

end OAI.NumberTheory.Langlands.HilbRep
