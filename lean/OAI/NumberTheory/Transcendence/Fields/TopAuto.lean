module

public import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import OAI.NumberTheory.Transcendence.Arith.Galois
import Mathlib.Analysis.Polynomial.CauchyBound

/-! # Automorphisms of the complex field

The orbit of a transcendental remains uncountable if one restricts to
automorphisms close to the identity (pointwise complex topology).

Proof strategy: by fixing all other transcendence-basis elements we reduce to
transcendence degree one. Given transcendental yₙ → x, choose automorphisms σₙ
sending x to yₙ. The σₙ tend to the identity on F(x); a root bound implies they
converge on its algebraic closure along an ultrafilter, to an automorphism τ.
Thus σₙ τ⁻¹ still send x to yₙ and approach the identity as required. We do not
need a countability assumption even on the base F.

Also, absolute Galois elements lift.
-/

@[expose] public section
noncomputable section

open Set Function IntermediateField Filter Polynomial
open scoped Topology

namespace OAI.NumberTheory.Transcendence


theorem Fields.exists_extend_qbar (σ : GQ) :
    ∃ τ : Gal(ℂ/ℚ), ∀ x : qbar, τ x = σ x := by
  apply Fields.exists_extend (qbar.val.comp σ.toAlgHom)
  left
  rw [trdeg_eq_zero]
  exact Cardinal.aleph0_pos

theorem galRes_surjective : Surjective galRes := by
  intro σ
  obtain ⟨τ, hτ⟩ := Fields.exists_extend_qbar σ
  refine ⟨τ, AlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [coe_galRes, hτ]

namespace Fields
section Limit

variable {F : Type*} [Field F] [Algebra F ℂ] {I : Type*} (l : Ultrafilter I)
  (σ : I → ℂ →+* ℂ)

/-- Embeddings tending to the identity on the base have convergent values on elements of
the algebraic closure, along an ultrafilter. -/
private theorem converges_isAlgebraic
    (h : ∀ x : F, Tendsto (fun i => σ i (algebraMap F ℂ x)) l (𝓝 (algebraMap F ℂ x)))
    (y : ℂ) (hy : IsAlgebraic F y) :
    ∃ z, Tendsto (fun i => σ i y) l (𝓝 z) := by
  obtain ⟨q, hq, hr⟩ := hy.isIntegral
  let p := q.map (algebraMap F ℂ)
  have hp : p.Monic := hq.map _
  have hp' : p.IsRoot y := by rw [IsRoot.def, eval_map]; exact hr
  have ht : Tendsto (fun i => (p.map (σ i)).cauchyBound) l (𝓝 p.cauchyBound) := by
    simp only [cauchyBound, hp.natDegree_map, (hp.map _).leadingCoeff, hp.leadingCoeff,
      nnnorm_one, div_one, coeff_map]
    refine (Tendsto.finset_sup_nhds_apply ?_).add tendsto_const_nhds
    intro n _
    rw [show p.coeff n = algebraMap F ℂ (q.coeff n) from coeff_map ..]
    exact (h _).nnnorm
  obtain ⟨R, hR⟩ := exists_gt p.cauchyBound

  have hb : ∀ᶠ i in (l : Filter I), σ i y ∈ Metric.closedBall (0 : ℂ) R := by
    filter_upwards [ht.eventually (gt_mem_nhds hR)] with i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    exact_mod_cast ((hp'.map (f := σ i)).norm_lt_cauchyBound (hp.map _).ne_zero).le.trans hi.le
  obtain ⟨z, _, hz⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall _ _)
    (l.map (fun i => σ i y)) hb
  exact ⟨z, hz⟩

theorem limit_equiv [Algebra.IsAlgebraic F ℂ]
    (h : ∀ x : F, Tendsto (fun i => σ i (algebraMap F ℂ x)) l (𝓝 (algebraMap F ℂ x))) :
    ∃ τ : ℂ ≃ₐ[F] ℂ, ∀ y, Tendsto (fun i => σ i y) l (𝓝 (τ y)) := by
  choose f hf using fun y => converges_isAlgebraic l σ h y (Algebra.IsAlgebraic.isAlgebraic y)
  let g : ℂ →ₐ[F] ℂ :=
    { toFun := f
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (.of_forall fun _ => map_zero _)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (.of_forall fun _ => map_one _)
      map_add' := fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).add (hf y))
        (.of_forall fun _ => map_add ..)
      map_mul' := fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y))
        (.of_forall fun _ => map_mul ..)
      commutes' := fun x => tendsto_nhds_unique (hf _) (h x) }
  exact ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), hf⟩

end Limit

variable {F : Type*} [Field F] [Algebra F ℂ] {x : ℂ}

private theorem lift_near (hx : Transcendental F x) [Algebra.IsAlgebraic F⟮x⟯ ℂ]
    (U : Set (ℂ → ℂ)) (hU : U ∈ 𝓝 id)
    (y : ℕ → ℂ) (hy : Tendsto y atTop (𝓝 x)) (ht : ∀ n, Transcendental F (y n)) :
    ∃ n, ∃ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) ∈ U ∧ σ x = y n := by
  choose σ hσ using fun n => exists_auto_transcendental hx (ht n)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hlim (a : ℂ) (ha : a ∈ F⟮x⟯) : Tendsto (fun n => σ n a) l (𝓝 a) := by
    induction ha using adjoin_induction with
    | mem a ha =>
      rcases mem_singleton_iff.mp ha with rfl
      simp_rw [hσ]
      exact hy.mono_left (Ultrafilter.of_le _)
    | algebraMap a => simp
    | add _ _ _ _ ih jh => simp_rw [map_add]; exact ih.add jh
    | mul _ _ _ _ ih jh => simp_rw [map_mul]; exact ih.mul jh
    | inv a _ ih =>
      by_cases h : a = 0
      · simp [h]
      simp_rw [map_inv₀]
      exact ih.inv₀ h
  obtain ⟨τ, hτ⟩ := limit_equiv (F := F⟮x⟯) l
    (fun n => (σ n).toRingEquiv.toRingHom) (fun a => hlim _ a.2)
  have he : Tendsto (fun n y => σ n (τ.symm y)) l (𝓝 id) := by
    refine tendsto_pi_nhds.mpr fun y => ?_
    have h := hτ (τ.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨n, hn⟩ := (he.eventually hU).exists
  refine ⟨n, (τ.symm.restrictScalars F).trans (σ n), hn, ?_⟩
  change σ n (τ.symm x) = _
  have h : τ.symm x = x := τ.symm.commutes ⟨x, mem_adjoin_simple_self _ _⟩
  rw [h, hσ]

private theorem exists_complement (hx : Transcendental F x) :
    ∃ K : IntermediateField F ℂ, Transcendental K x ∧ Algebra.IsAlgebraic K⟮x⟯ ℂ := by
  let a : Unit → ℂ := fun _ => x
  have ha : AlgebraicIndependent F a := (algebraicIndependent_singleton_iff ()).mpr hx
  obtain ⟨t, ht⟩ := exists_tb_sum ha
  let b := ((↑) : t → ℂ)
  let K := adjoin F (range b)
  have hx' : AlgebraicIndependent K a := (ai_sum_iff.mp (ai_sum_comm.mp ht.1)).2
  refine ⟨K, (algebraicIndependent_singleton_iff ()).mp hx', ?_⟩
  have he : ((K⟮x⟯).restrictScalars F).acl = ⊤ := by
    rw [← (tb_iff.mp ht).2, Set.Sum.elim_range]
    change ((adjoin F (range b))⟮x⟯ |>.restrictScalars F).acl =
      (adjoin F (range a ∪ range b)).acl
    rw [adjoin_adjoin_left, union_comm, show range a = {x} by simp [a]]
  exact ⟨fun z => mem_acl.mp (show z ∈ ((K⟮x⟯).restrictScalars F).acl by rw [he]; trivial)⟩

/-- Countably many possible values under automorphisms close to one implies algebraic. -/
theorem isAlgebraic_of_countable_orbit_nhds (s : Set ℂ) (hs : s.Countable)
    (h : ∀ᶠ f in 𝓝 (id : ℂ → ℂ), ∀ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) = f → σ x ∈ s) :
    IsAlgebraic F x := by
  by_contra hx
  obtain ⟨K, hx', hK⟩ := exists_complement hx
  let S := ⋃ n : ℕ, (fun y => (y - x) * (n + 1 : ℂ)) '' s
  have hS : S.Countable := countable_iUnion fun _ => hs.image _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  apply not_countable_univ (α := ℂ)
  refine (hS.union (hS.image Neg.neg)).mono ?_
  intro z _
  have hex (w : ℂ) : ∃ y, Transcendental K y ∧ (y - x = w ∨ y - x = -w) := by
    by_cases hp : IsAlgebraic K (x + w)
    · refine ⟨x - w, fun hm => hx' ?_, Or.inr (by ring)⟩
      apply mem_acl.mp
      rw [show x = ((x + w) + (x - w))/2 by ring]
      exact K.acl.div_mem (mem_acl.mpr (hp.add hm)) (by simp)
    · exact ⟨x + w, hp, Or.inl (by ring)⟩
  choose y ht hy using fun n : ℕ => hex (z / (n + 1 : ℂ))
  have hlim : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : (fun n => ‖y n - x‖) = fun n : ℕ => ‖z / (n + 1 : ℂ)‖ := by
      ext n
      rcases hy n with e | e <;> simp only [e, norm_neg]
    rw [e]
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul z).norm
  let U := { f | ∀ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) = f → σ x ∈ s }
  obtain ⟨n, σ, hσ, he⟩ := lift_near hx' U h y hlim ht
  have hm : y n ∈ s := by
    rw [← he]
    exact hσ (σ.restrictScalars F) rfl
  have hz : (y n - x) * (n + 1 : ℂ) ∈ S := mem_iUnion.mpr ⟨n, _, hm, rfl⟩
  have dne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases hy n with e | e
  · left; rwa [e, div_mul_cancel₀ _ dne] at hz
  · right
    rw [e, neg_mul, div_mul_cancel₀ _ dne] at hz
    exact ⟨-z, hz, neg_neg z⟩

end Fields
end OAI.NumberTheory.Transcendence
