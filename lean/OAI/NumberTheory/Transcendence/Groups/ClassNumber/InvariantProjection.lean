module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.Structure.Levi
public import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants

/-!
# Rational projections for reductive matrix groups

An invariant affine space of intertwiners admits a rational point. Applying
this to projections onto invariant lines realizes the group as a tensor
stabilizer. The same argument provides a rational generalized inverse for
the differential of the orbit map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.ClassNumber

open Matrix

variable {n i j : Type} [Fintype n] [DecidableEq n] [Fintype i] [Fintype j]
  {G : Subgroup (GL n ℂ)} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [HasSigma V]

/-- Rational vector action. -/
structure RationalRepresentation (ρ : Representation ℂ G V) : Prop where
  regular : CoeffRegular ρ
  twist_map (σ : GalC) (g g' : G) (hg : twist σ g.val = g'.val) (v : V) :
    twist σ (ρ g v) = ρ g' (twist σ v)

theorem exists_rational_intertwiner
    {ρ : Representation ℂ G (i → ℂ)} {τ : Representation ℂ G V}
    (e : (j → ℂ) ≃ₗ[ℂ] V) (he : ∀ σ x, twist σ (e x) = e (twist σ x))
    (hd : DefinedOver ℚ (G : Set (GL n ℂ))) (hr : Reductive G)
    (hρ : RationalRepresentation ρ) (hτ : RationalRepresentation τ)
    (s : AffineSubspace ℂ ((i → ℂ) →ₗ[ℂ] V))
    (hs : s.carrier.Nonempty)
    (hm : ∀ g, Set.MapsTo (ρ.linHom τ g) s s)
    (ht : ∀ σ p p', (∀ v, twist σ (p v) = p' (twist σ v)) → p ∈ s → p' ∈ s) :
    ∃ p ∈ s, (∀ g v, p (ρ g v) = τ g (p v)) ∧
      ∀ σ v, twist σ (p v) = p (twist σ v) := by
  classical
  let E : Matrix j i ℂ ≃ₗ[ℂ] ((i → ℂ) →ₗ[ℂ] V) :=
    toLin'.trans ((LinearEquiv.refl ..).arrowCongr e)
  have Et (σ p v) : twist σ (E p v) = E (twist σ p) (twist σ v) := by
    change twist σ (e (p *ᵥ v)) = e _
    rw [he, twist_matrix_mulVec]

    rfl
  let fixed : AffineSubspace ℂ ((i → ℂ) →ₗ[ℂ] V) :=
    ⟨{p | ∀ g, ρ.linHom τ g p = p}, by
      intro c p q r hp hq hr g
      rw [vadd_eq_add, vsub_eq_sub, map_add, map_smul, map_sub, hp, hq, hr]⟩
  let t := (s ⊓ fixed).comap E.toLinearMap.toAffineMap
  have ht' : DefinedOver ℚ (t : Set (Matrix j i ℂ)) := by
    intro σ hσ p hp
    refine ⟨ht σ _ _ (Et σ p) hp.1, fun g' => (linHom_fixed ..).mpr ?_⟩
    intro v
    obtain ⟨g,hg⟩ : ∃ g : G, twist σ g.val = g'.val :=
      ⟨⟨_,hd _ hσ.symm g'.prop⟩, twist_twist_symm _ _⟩
    have he := (linHom_fixed (E p) g).mp (hp.2 g)
    change E (twist σ p) _ = τ g' (E (twist σ p) _)
    obtain ⟨v,rfl⟩ := twist_surjective σ v
    rw [← hρ.twist_map _ _ _ hg, ← Et, he, hτ.twist_map _ _ _ hg, Et]
  obtain ⟨y,hy,hy'⟩ := hr.exists_fixed_mem (hρ.regular.linHom hτ.regular) s hs hm
  obtain ⟨p,rfl⟩ := E.surjective y
  obtain ⟨p,hp,hq⟩ := ht'.exists_affine_matrix ⟨p,hy,hy'⟩
  exact ⟨E p, hp.1, fun g => (linHom_fixed ..).mp (hp.2 g),
    fun σ v => by rw [Et, hq σ (.rat _)]⟩

theorem exists_equivariant_generalized_inverse
    {ρ : Representation ℂ G (i → ℂ)} {τ : Representation ℂ G V}
    (e : (j → ℂ) ≃ₗ[ℂ] V) (he : ∀ σ x, twist σ (e x) = e (twist σ x))
    (hd : DefinedOver ℚ (G : Set (GL n ℂ))) (hr : Reductive G)
    (hρ : RationalRepresentation ρ) (hτ : RationalRepresentation τ)
    (f : V →ₗ[ℂ] (i → ℂ))
    (hf : ∀ g x, f (τ g x) = ρ g (f x))
    (ht : ∀ σ x, twist σ (f x) = f (twist σ x)) :
    ∃ p : (i → ℂ) →ₗ[ℂ] V, (∀ x, f (p (f x)) = f x) ∧
      (∀ g v, p (ρ g v) = τ g (p v)) ∧
      ∀ σ v, twist σ (p v) = p (twist σ v) := by
  let s : AffineSubspace ℂ ((i → ℂ) →ₗ[ℂ] V) :=
    ⟨{p | ∀ x, f (p (f x)) = f x}, by
      intro c p q r hp hq hr x
      simp [vadd_eq_add, vsub_eq_sub, hp x, hq x, hr x]⟩
  refine exists_rational_intertwiner e he hd hr hρ hτ s ?_ ?_ ?_
  · obtain ⟨q,hq⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (by simp)
    obtain ⟨p,rfl⟩ := q.exists_extend
    exact ⟨p, fun x => congrArg Subtype.val (DFunLike.congr_fun hq (f.rangeRestrict x))⟩
  · intro g p hp x
    change f (τ g (p (ρ g⁻¹ (f x)))) = _
    rw [hf, ← hf g⁻¹, hp, hf]
    simp
  · intro σ p p' h hp x
    obtain ⟨x,rfl⟩ := twist_surjective σ x
    rw [← ht, ← h, ← ht, hp]

lemma exists_rational_projection
    {ρ : Representation ℂ G (i → ℂ)}
    (hd : DefinedOver ℚ (G : Set (GL n ℂ))) (hr : Reductive G)
    (hρ : RationalRepresentation ρ)
    {P : Submodule ℂ (i → ℂ)} (hp : RepStable ρ P)
    (hq : DefinedOver ℚ (P : Set (i → ℂ))) :
    ∃ A : Matrix i i ℂ, IsRationalPoint ℚ A ∧
      (∀ g v, A *ᵥ ρ g v = ρ g (A *ᵥ v)) ∧
      (∀ v, A *ᵥ v ∈ P) ∧ ∀ v ∈ P, A *ᵥ v = v := by
  classical
  obtain ⟨p,h,hg,ht⟩ := exists_rational_intertwiner (LinearEquiv.refl ..)
    (fun _ _ => rfl) hd hr hρ hρ (projAffine P) (projAffine_nonempty _)
    hp.mapsTo_projAffine (by
      intro σ p p' h hp
      constructor
      · intro v
        obtain ⟨v,rfl⟩ := twist_surjective σ v
        rw [← h]
        exact hq σ (.rat _) (hp.map_mem _)
      · intro v hv
        rw [← twist_twist_symm σ v, ← h, hp.map_id _ (hq _ (.rat _) hv)])

  obtain ⟨A,rfl⟩ := toLin'.surjective p
  refine ⟨A, fun σ _ => toLin'.injective (LinearMap.ext fun v => ?_), hg, h.map_mem, h.map_id⟩
  obtain ⟨v,rfl⟩ := twist_surjective σ v
  simp only [toLin'_apply] at ht ⊢
  rw [← twist_matrix_mulVec, ht]

lemma twist_rep (e : TensorExpr) (σ : GalC) (g : GL n ℂ) (v) :
    twist σ (toRep e.eval g v) = toRep e.eval (twist σ g) (twist σ v) := by
  rw [toRep_apply, twist_matrix_mulVec, toRep_apply, ← e.twist_eval]; rfl

lemma rationalRepresentation_eval (G : Subgroup (GL n ℂ)) (e : TensorExpr) :
    RationalRepresentation ((toRep e.eval).comp G.subtype) where
  regular := e.regular_eval.coeff_toRep.comp regular_subtype_val
  twist_map σ g g' hg v := (twist_rep e σ g.val v).trans (by rw [hg]; rfl)

theorem exists_rational_tensor_stabilizer [Chevalley]
    (hz : ZClosed (G : Set (GL n ℂ)))
    (hd : DefinedOver ℚ (G : Set (GL n ℂ))) (hr : Reductive G) :
    RSys.VectorChevalley G := by
  obtain ⟨e,v,hq,h0,h⟩ := Chevalley.line ℚ G hz hd
  obtain ⟨A,hA,he,hm,hi⟩ := exists_rational_projection hd hr (rationalRepresentation_eval G e) (by
    intro g w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul]
    exact Submodule.smul_mem _ _ ((h _).mp g.prop))
    hq.definedOver_span
  have hv := hi v (Submodule.mem_span_singleton_self v)
  refine ⟨e.dual.tens e, A.vec, (isRationalPoint_matrix_vec_iff _).mpr hA, ?_, fun g =>
    Iff.trans ?_ (glTens_dual_vec_iff (e.eval g) (e.eval g) A A).symm⟩
  · intro ha
    have : A = 0 := Matrix.ext (fun i j => congrFun ha (j,i))
    rw [this, zero_mulVec] at hv
    exact h0 hv.symm
  · constructor
    · intro hg
      refine ext_of_mulVec_single fun i => ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact he ⟨g,hg⟩ _
    · intro ha
      apply (h g).mpr
      have hw := hm ((e.eval g).val *ᵥ v)
      rwa [mulVec_mulVec, ha, ← mulVec_mulVec, hv] at hw

end OAI.NumberTheory.Transcendence.Groups.ClassNumber
