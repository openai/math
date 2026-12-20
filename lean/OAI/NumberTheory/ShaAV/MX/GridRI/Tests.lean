module

public import OAI.NumberTheory.ShaAV.MX.GridRI.Separator
public import OAI.NumberTheory.ShaAV.MX.RI.Short
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole
public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.Torus.API

/-!
# Arithmetic of separator coefficients

For a rational grid it is enough to use the tests over rational
nonzero two-torsion points. We choose their linear forms independently
of the grid and the varying field of definition. Thus as these data
vary all possible tests come from a single finite family with algebraic
coefficients. For the separator there is no need to quantify the
coefficient height (it may depend on level and dynamics), but the
exceptional primes for integrality must be uniform.
-/

noncomputable section
namespace SAV.MX.GridRI

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits EC Filter

@[expose] public section

abbrev Tests (X : AV) (K : Amb) :=
  {τ : X // τ ≠ 0 ∧ (2 : ℕ) • τ = 0 ∧ X.Rat K τ}

lemma finite_tests [TorusKit] (X : AV) (K : Amb) : Finite (Tests X K) :=
  Finite.of_injective (fun t => (⟨t.val, t.property.2.1⟩ : X.torsion 2))
    (fun _ _ h => Subtype.ext (congrArg (fun x : X.torsion 2 => x.val) h))

end

private def integers (K : Amb) (S : Set Nat.Primes) : Subring ℂ where
  carrier := {x | ∃ c, Short K S c x}
  zero_mem' := ⟨0, .zero⟩
  one_mem' := ⟨0, .one⟩
  neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_, h.neg⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, h'⟩; exact ⟨_, h.mul h'⟩
  add_mem' := by
    rintro _ _ ⟨_, h⟩ ⟨_, h'⟩
    exact ⟨_, (h.mono (le_max_left ..)).add (h'.mono (le_max_right ..))⟩

private lemma integers_mem {K : Amb} [NumberField K] {S : Set Nat.Primes}
    {x : ℂ} (hx : x ∈ K)
    (h : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x ≤ 1) :
    x ∈ integers K S := by
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v (le_alg K hx)
  refine ⟨Real.log c.bound, hx, fun e hp => h _ hp e, fun w => ?_⟩
  rw [Real.exp_log c.bound_pos]
  exact (hc w).trans (c.le_bound w)

private lemma integers_uniform {K : Amb} {S : Set Nat.Primes}
    {ι : Type*} [Finite ι] {f : ι → ℂ} (h : ∀ i, f i ∈ integers K S) :
    ∃ c, ∀ i, Short K S c (f i) := by
  change ∀ i, ∃ c, Short K S c (f i) at h
  choose d hd using h
  obtain ⟨c, hc⟩ := (Set.finite_range d).bddAbove
  exact ⟨c, fun i => (hd i).mono (hc ⟨i, rfl⟩)⟩

variable (X : AV)

private lemma linear (x : X) (hx : x ≠ 0) :
    ∃ L : X.ι → ℂ, L ⬝ᵥ X.coord 0 = 1 ∧ L ⬝ᵥ X.coord x = 0 ∧
      ∀ K, X.Defined K → X.Rat K x → ∀ i, L i ∈ K := by
  have h : ∃ i j, X.coord 0 i * X.coord x j ≠ X.coord 0 j * X.coord x i := by
    by_contra! e
    exact hx.symm (X.toPV.ext e)
  obtain ⟨i, j, hij⟩ := h
  let d := X.coord x j * X.coord 0 i - X.coord x i * X.coord 0 j
  have hd : d ≠ 0 := by
    unfold d
    rw [sub_ne_zero, mul_comm, mul_comm (X.coord x i)]
    exact hij
  refine ⟨d⁻¹ • (Pi.single i (X.coord x j) - Pi.single j (X.coord x i)), ?_, ?_, ?_⟩
  · simpa [smul_dotProduct, sub_dotProduct] using inv_mul_cancel₀ hd
  · simp [smul_dotProduct, sub_dotProduct, mul_comm]
  · intro K hX hx k
    refine K.mul_mem (K.inv_mem (K.sub_mem (K.mul_mem (hx j) (hX.rat_zero i))
      (K.mul_mem (hx i) (hX.rat_zero j)))) (K.sub_mem ?_ ?_)
    · rw [Pi.single_apply]; split; exact hx _; exact K.zero_mem
    · rw [Pi.single_apply]; split; exact hx _; exact K.zero_mem

variable [TorusKit] [MetricKit] [X.Standard] [X.Algebraic]

/-- Uniform arithmetic properties in the separator expansion.
The cost of coefficients can depend on all preceding data. -/
public theorem expansion_short (R : Type*) [CommRing R] [Algebra ℂ R] :
    ∃ S : Set Nat.Primes, S.Finite ∧
      ∀ (K : Amb) [NumberField K] [Fintype (Tests X K)] (b : X.ι → ℂ),
      X.Defined K → Pole X K b →
      ∀ l m : ℕ, m = Fintype.card (Fin l × Tests X K) →
      ∃ L : Tests X K → X.ι → ℂ,
        (∀ t, L t ⬝ᵥ X.coord 0 = 1) ∧
        (∀ t, L t ⬝ᵥ X.coord t.val = 0) ∧
        ∃ c, Expansion X R l m b L c ∧
          ∃ d, ∀ a t, Short K S d (c a t) := by
  have hX : X.Defined alg := by
    obtain ⟨F, _, hF⟩ := AV.Algebraic.exists_defined (X := X)
    exact hF.mono (le_alg F)
  choose L L0 Lt Lmem using fun t : Tests X alg => linear X t.val t.property.1
  let good (p : Nat.Primes) :=
    (∀ e : ℂ ≃+* Cp p, X.slack (.fin e) = 1) ∧
      ∀ t i (e : ℂ ≃+* Cp p), (World.fin e).v (L t i) ≤ 1
  let S := {p | ¬good p}
  refine ⟨S, eventually_cofinite.mp ?_, ?_⟩
  · haveI := finite_tests X alg
    refine X.slack.cofinite.and (eventually_all.mpr fun t => eventually_all.mpr fun i => ?_)
    exact cofinite_v_le_one (Lmem t alg hX t.property.2.2 i)
  intro K _ _ b hK hb l m hm
  let atAlg (t : Tests X K) : Tests X alg :=
    ⟨t.val, t.property.1, t.property.2.1, t.property.2.2.mono (le_alg K)⟩
  refine ⟨fun t => L (atAlg t), fun _ => L0 _, fun t => Lt (atAlg t), ?_⟩
  have gp (p) (hp : p ∉ S) : good p := not_not.mp hp
  obtain ⟨c, he, hc⟩ := expansion X R (integers K S) l m hm b (fun t => L (atAlg t))
    (fun i d => integers_mem (hK.dup_coeff_mem ..) (fun p hp e =>
      (X.dup_coeff_le _ i d).trans_eq ((gp p hp).1 e)))
    (fun i j d => integers_mem (hK.addPoly_coeff_mem ..) (fun p hp e =>
      (X.addPoly_coeff_le _ i j d).trans_eq ((gp p hp).1 e)))
    (fun i => integers_mem (hb.mem i) (fun p hp e => by
      refine (hb.bound _ _).trans ?_
      simpa [(gp p hp).1 e] using X.weight_upper (.fin e) 0))
    (fun t i => integers_mem (Lmem (atAlg t) K hK t.property.2.2 i)
      (fun p hp e => (gp p hp).2 _ _ e))
  obtain ⟨d, hd⟩ := integers_uniform (f := Function.uncurry c) (fun _ => hc ..)
  exact ⟨c, he, d, fun a t => hd (a,t)⟩

end SAV.MX.GridRI
