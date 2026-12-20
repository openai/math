module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Letter
public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace SignalLab


/-- Evaluating an integral representative against the class of a K-value. -/
lemma eval_iff (i : Node K J) (r : P.T) (x : K) :
    P.eval i r = v (i.2 x) ↔
      P.atX (P.β i) (P.ι r) = P.atX (P.β i) (P.κ x) := by
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  change x * (b.val : K) = (a : K) at e
  have hb : (b.val : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.property
  have ne : v (i.2 (b.val : K)) ≠ 0 := by simp
  have hu := ((isUnit_iff_ne_zero.mpr hb).map P.κ).map (P.atX (P.β i))
  rw [← mul_left_inj' ne,← hu.mul_left_inj,
    ← map_mul v (i.2 x),← map_mul,e,← P.eval_ofR,← P.eval_ofR,
    ← map_mul,← sub_eq_zero,← map_sub,← P.beta_dvd,
    ← map_mul (P.atX _),← map_mul (P.atX _),← map_mul P.κ,e,
    P.κ_of,P.κ_of,← map_mul,P.atX_ι (P.clean_beta i)]


lemma unit_of_code (j : Shift J) (r : P.T)
    (h : ∀ σ, ‖P.eval (j,σ) r‖ = 1) : IsUnit r := by
  by_contra ne
  obtain ⟨M,hM,l⟩ := Ideal.exists_le_maximal (Ideal.span {r})
    (mt Ideal.span_singleton_eq_top.mp ne)
  have xi : P.X j ∈ M := by
    change P.Xi j ∈ M.under P.R
    rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under P.R M),P.maximal]
    obtain ⟨a,b,_,_,e⟩ := P.Xi_eq j
    rw [e]
    exact sub_mem
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (dvd_pow_self _ (P.e_pos j).ne')
        (Ideal.subset_span (by simp))))
  have c : IsCoprime (P.X j) r := by
    rw [P.X_prod]
    exact IsCoprime.prod_left (fun σ _ => P.cop_beta_unit (h σ))
  obtain ⟨a,b,e⟩ := c
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (e ▸
    add_mem (M.mul_mem_left a xi) (M.mul_mem_left b (l (Ideal.subset_span (by simp))))))

variable (j : Shift J)
def cable : Subring (Gal(K/ℚ) → K) where
  carrier := {f | ∃ r : P.T, ∀ σ, P.eval (j,σ) r = v (σ (f σ))}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,k⟩; exact ⟨a+b,by simp [h,k]⟩
  mul_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,k⟩; exact ⟨a*b,by simp [h,k]⟩
  neg_mem' := by
    rintro _ ⟨a,h⟩; exact ⟨-a, by simp [h]⟩

lemma cable_lift [PrismAPI] {f : Gal(K/ℚ) → K} (h : TensorLift p f) :
    f ∈ cable P j := by
  apply h; intro x hx
  constructor
  · obtain ⟨r,e⟩ := P.interpolate (s := Finset.univ) (g := fun σ => (j,σ)) (y := fun _ => x)
      (fun _ _ _ _ e => congrArg Prod.snd e) (fun σ _ => hx (PrismRaw.changeColor v σ))
      (fun _ _ _ _ _ => rfl) (fun _ => 1)
    refine ⟨r,fun σ => (eval_iff ..).mpr ?_⟩
    have := e σ (by simp)
    rwa [pow_one] at this
  · obtain ⟨r,e⟩ := P.ζ_lifts j x (hx v)
    exact ⟨Over.ofL K r,by simp [e]⟩

def liftUnit (f : Gal(K/ℚ) → K) : P.Tˣ :=
  Classical.epsilon (fun u => ∀ σ, P.eval (j,σ) u = v (σ (f σ)))

lemma lift_at [PrismAPI] {f : Gal(K/ℚ) → K} (h : TensorUnit p f) (σ) :
    P.atX (P.β (j,σ)) (P.ι (liftUnit P j f)) = P.atX (P.β (j,σ)) (P.κ (f σ)) := by
  rw [← eval_iff]
  apply Classical.epsilon_spec (p := fun u : P.Tˣ => ∀ σ, P.eval (j,σ) u = v (σ (f σ)))
  obtain ⟨r,e⟩ := cable_lift P j h.1
  obtain ⟨u,rfl⟩ := unit_of_code P j r (fun τ => by
    rw [e]; exact h.2 _ (PrismRaw.changeColor v τ))
  exact ⟨u,e⟩

end SignalLab
end OAI.NumberTheory.RankCircuits.Square
