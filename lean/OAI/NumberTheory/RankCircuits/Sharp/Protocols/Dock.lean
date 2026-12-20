module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Sealed
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

variable {I : Type} [Laws P]

theorem joint_cap [Fintype I] (x : Desk P α) (f : I → α → A) :
    x.H (fun a i => f i a) ≤ ∑ i, x.H (f i) := by
  have h := cold_sum x 0 Finset.univ (d := fun _ => 1) (fun _ => zero_le_one) f
  simp only [zero_add,cold_zero,one_mul] at h
  change cold x (Test.exact 1 _) ≤ _
  apply le_trans _ h
  refine cold_mono x (Test.exact_le.mpr fun _ _ t => funext fun i => ?_)
  exact t.eq (Test.le_sum (T := fun j => Test.exact 1 (f j)) (Finset.mem_univ i))

variable [Spectrum.WAPI] [IsGalois ℚ K]

open NumberField

theorem dock (ι : K →+* F) (x : Desk P α) (t : Finset I)
    (f : I → α → 𝓞 K) (b : I → Band) :
    ∃ y : Desk P α, y.Dom id x id ∧ x.Carries id y id ∧
      x.e ≤ y.e + ∑ i ∈ t, (b i).ell ∧
      ∀ i ∈ t, PowerTag ι (b i) 1 y (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨x,.refl _ _,.refl _ _, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨y,d,c,e,m⟩ := ih
    obtain ⟨z,h⟩ := Sensors.sensor y (b i) (RingOfIntegers.mapRingHom ι ∘ f i)
    refine ⟨z,h.dom.trans d,c.trans h.carry,?_,?_⟩
    · rw [Finset.sum_insert hi,←add_assoc]; cash only [e,h.loss]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|in_t
      · exact PowerTag.one_iff.mpr h.tag
      exact (m j in_t).carry (h.carry.comp (f j))

theorem land [Fintype N] (ι : K →+* F) (x : Desk P α) (t : Finset I)
    (f : I → α → N → 𝓞 K) (b : I → Band) (r : ∀ i, (b i).b ≤ 2*(b i).a)
    {ε : ℝ} (p : 0 < ε) :
    ∃ (c : I → Band) (y : Desk P α), (∀ i, b i ⊆ c i ∧ 2*(c i).a < (c i).b) ∧
      y.Dom id x id ∧ x.Carries id y id ∧
      x.e ≤ y.e + lanes N * (t.card * log 2 + ε) ∧
      ∀ i ∈ t, Mark ι (c i) 1 y (f i) := by
  let δ := ε / (t.card + 1 : ℝ)
  have q : 0 < δ := by unfold δ; positivity
  have big (a : ℝ) (h : 0 < a) : 2*a < 2*a*exp δ := by lcash -zeta only [h,q]
  let c : I → Band := fun i => ⟨(b i).a,2*(b i).a*exp δ,(b i).pos,
    (lt_of_lt_of_le ((b i).lt) (r i)).trans (big _ (b i).pos)⟩
  have w (i) : (c i).ell = log 2 + δ := by
    simp only [Band.ell,c]; lcash -zeta only [(b i).pos]
  obtain ⟨y,d,e,h,m⟩ := dock ι x (t ×ˢ (Finset.univ : Finset N))
    (fun j a => f j.1 a j.2) (fun j => c j.1)
  refine ⟨c,y,?_,d,e,h.trans ?_,fun i hi l =>
    m (i,l) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)⟩
  · exact fun i => ⟨Band.subset_iff.mpr ⟨le_rfl, (r i).trans (big _ (b i).pos).le⟩,
      big _ (b i).pos⟩
  · simp only [w,Finset.sum_const,Finset.card_product,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul]
    have lo : t.card * δ ≤ ε := by lcash only [p]
    cash -zeta only [lo]

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
