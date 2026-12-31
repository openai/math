module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermSuffix

/-!
# Invariant distributions with eigenproperties

Preserve previous central eigenproperties when forming differences with a
new translation or averaging translates. This is for diagonalizing additional
suffix scalings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

/-- Eigenproperty under the suffix scalings indicated by `S`. -/
structure State (π : HilbRep G) (s : Blocks n ι) (S : Set (ι → Bool))
    (L : π.ASmooth →ₗ[ℂ] ℂ) : Prop where
  inv : Invariant π s L
  eigen : ∀ r ∈ S, ∃ χ : Idele F →ₜ* ℂ, ∀ z v,
    L (π.aρ (suffix s r z) v) = χ z * L v

variable {S : Set (ι → Bool)} {r : ι → Bool}

lemma shift_eigen {g : G} {a : ℂ} (h : ∀ v, L (π.aρ g v) = a * L v)
    {k : G} (hk : Commute k g) (v) :
    L (π.aρ k (π.aρ g v)) = a * L (π.aρ k v) := by
  rw [← π.aρ_mul, hk.eq, π.aρ_mul, h]

lemma State.inherit (h : State π s S L) (r : ι → Bool)
    {L' : π.ASmooth →ₗ[ℂ] ℂ} (hb : ∃ d, Bounded π d L')
    (he : ∀ v w (c : ℂ),
      (∀ z, L (π.aρ (suffix s r z) v) = c * L (π.aρ (suffix s r z) w)) →
      L' v = c * L' w) :
    State π s S L' := by
  have heq v w (e : ∀ z, L (π.aρ (suffix s r z) v) = L (π.aρ (suffix s r z) w)) :
      L' v = L' w := by
    simpa only [one_mul] using he v w 1 (by simpa only [one_mul])
  refine ⟨⟨?_, ?_, hb⟩, ?_⟩
  · exact fun u hu v => heq _ _ (fun z => h.inv.unip_after (scales s r z) hu v)
  · intro γ v
    rw [rat_block]
    refine heq _ _ (fun z => ?_)
    rw [← π.aρ_mul, (suffix_commute s r z _).eq, π.aρ_mul, h.inv.block]
  · intro q hq
    obtain ⟨χ, hχ⟩ := h.eigen q hq
    exact ⟨χ, fun x v => he _ _ _ (fun z =>
      shift_eigen (hχ x) (suffix_commute s r z (scales s q x)) v)⟩

variable [NeZero n] [HaveAutoGrowth]

lemma State.change (h : State π s S L) (hu : π.Unitary) (r : ι → Bool) (x : Idele F) (a : ℂ) :
    ∃ L', State π s S L' ∧ ∀ v, L' v = L (π.aρ (suffix s r x) v) - a * L v := by
  obtain ⟨d, hd⟩ := h.inv.bounded
  refine ⟨_, h.inherit r ⟨d, (hd.translate hu (suffix s r x)).add (hd.smul (-a))⟩ ?_, ?_⟩
  · intro v w c e
    have e₀ := e 1
    rw [map_one, π.aρ_one, π.aρ_one] at e₀
    change L (π.aρ _ _) + (-a) * L v = c * (L (π.aρ _ _) + (-a) * L w)
    rw [e₀, e, mul_add, mul_left_comm (-a)]
  · intro v
    change _ + (-a) * L v = _
    rw [neg_mul]
    rfl

lemma State.project (h : State π s S L) (hu : π.Unitary)
    {Γ : Subgroup (Idele F)} {μ : Measure (Idele F)} (hμ : IsPeriod Γ μ)
    (c : Idele F →ₜ* ℂ)
    (hp : ∀ v, LeftPeriodic Γ (fun z => c z * L (π.aρ (suffix s r z) v))) :
    ∃ L', State π s (insert r S) L' ∧
      ∀ v, L' v = ∫ z, c z * L (π.aρ (suffix s r z) v) ∂μ := by
  obtain ⟨d, hd⟩ := h.inv.bounded
  obtain ⟨L', hd', he⟩ := hd.average hu hμ c.continuous (continuous_suffix s r) hp
  have hs' : State π s S L' := by
    refine h.inherit r ⟨d, hd'⟩ ?_
    intro v w a e
    rw [he, he, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [e, mul_left_comm]
  refine ⟨L', ⟨hs'.inv, ?_⟩, he⟩
  intro q hq
  rcases hq with e|hq
  swap
  · exact hs'.eigen q hq
  subst q
  let χ : Idele F →ₜ* ℂ :=
    { toFun := fun x => c x⁻¹
      map_one' := by simp
      map_mul' := fun x y => by rw [mul_inv, map_mul]
      continuous_toFun := c.continuous.comp continuous_inv }
  refine ⟨χ, fun x v => ?_⟩
  have eq := hμ.invariant
    (c.continuous.mul ((h.inv.continuous v).comp (continuous_suffix s r))) (hp v) x
  simp only [Pi.mul_apply, Function.comp_apply] at eq
  rw [he, he, ← eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change _ = c x⁻¹ * (c (z * x) * L (π.aρ (suffix s r (z * x)) v))
  rw [← mul_assoc, ← map_mul c, mul_comm z x, inv_mul_cancel_left, mul_comm x z,
    map_mul, π.aρ_mul]
  rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
