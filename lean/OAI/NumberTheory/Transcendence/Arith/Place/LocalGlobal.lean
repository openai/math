module

public import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-! # Local-global decompositions and stabilizers -/

@[expose] public section
noncomputable section

open NumberField Function
open scoped Classical TensorProduct

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : Place K}

section

variable [Algebra K L]

-- Only used locally: never use when completions alias on both sides.
abbrev Above.algebra (w : Above (algebraMap K L) v) :
    NormedAlgebra v.Completion w.val.Completion :=
  mapAlgebra _ w.property

attribute [local instance] Above.algebra

lemma Above.finite (w : Above (algebraMap K L) v) :
    FiniteDimensional v.Completion w.val.Completion := mapAlgebra_finite _ w.property

attribute [local instance] Above.finite

def Above.tensorMap (w : Above (algebraMap K L) v) :
    v.Completion ⊗[K] L →ₐ[v.Completion] w.val.Completion :=
  letI := w.val.subAlgebra K
  haveI := w.val.subAlgebra_tower K
  haveI := mapAlgebra_tower w.property
  Algebra.TensorProduct.lift (Algebra.ofId ..) (IsScalarTower.toAlgHom ..)
    (fun _ _ => Commute.all ..)

variable (L v)

def tensorMap : v.Completion ⊗[K] L →ₐ[v.Completion]
    ((w : Above (algebraMap K L) v) → w.val.Completion) :=
  AlgHom.pi <| fun w => w.tensorMap

lemma tensorMap_tmul (x : v.Completion) (y : L) (w : Above (algebraMap K L) v) :
    tensorMap L v (x ⊗ₜ[K] y) w =
      map _ w.property x * algebraMap L w.val.Completion y := by
  change w.tensorMap (x ⊗ₜ[K] y) = _
  let := w.val.subAlgebra K
  have := w.val.subAlgebra_tower K
  have := mapAlgebra_tower w.property
  unfold Above.tensorMap
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

lemma span_diagonal (S : Submodule v.Completion
    ((w : Above (algebraMap K L) v) → w.val.Completion))
    (h : ∀ x : L, algebraMap L _ x ∈ S) (y) : y ∈ S :=
  (denseRange_algebraMap_pi Subtype.val_injective).induction_on y
    S.closed_of_finiteDimensional h

lemma tensorMap_bijective : Bijective (tensorMap L v) := by
  let f := (tensorMap L v).toLinearMap
  have surj : Surjective f := by
    apply span_diagonal L v (LinearMap.range f)
    intro x
    refine ⟨1 ⊗ₜ[K] x, funext fun w => ?_⟩
    exact (tensorMap_tmul ..).trans (by rw [map_one, one_mul]; rfl)
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) ?_).mpr surj, surj⟩
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (finrank_eq w.property).symm

/-- Decomposition over places lying over v. -/
def tensorEquiv : v.Completion ⊗[K] L ≃ₐ[v.Completion]
    ((w : Above (algebraMap K L) v) → w.val.Completion) :=
  AlgEquiv.ofBijective _ (tensorMap_bijective L v)

@[simp] lemma tensorEquiv_tmul (x : v.Completion) (y : L) (w : Above (algebraMap K L) v) :
    tensorEquiv L v (x ⊗ₜ[K] y) w =
      map _ w.property x * algebraMap L w.val.Completion y := tensorMap_tmul ..

variable (F : Type*) [Field F] [Algebra K F] [Algebra v.Completion F]
  [IsScalarTower K v.Completion F]

/-- Restrict a completion embedding to L. -/
def resEmb : (Σ w : Above (algebraMap K L) v, w.val.Completion →ₐ[v.Completion] F) →
    (L →ₐ[K] F)
  | ⟨w, σ⟩ =>
    letI := w.val.subAlgebra K
    haveI := w.val.subAlgebra_tower K
    haveI := mapAlgebra_tower w.property
    (σ.restrictScalars K).comp (IsScalarTower.toAlgHom ..)

@[simp] lemma resEmb_apply (w : Above (algebraMap K L) v)
    (σ : w.val.Completion →ₐ[v.Completion] F) (x : L) :
    resEmb L v F ⟨w,σ⟩ x = σ (algebraMap L w.val.Completion x) := rfl

lemma resEmb_injective : Injective (resEmb L v F) := by
  rintro ⟨w, σ⟩ ⟨z, τ⟩ h
  have he (y : (i : Above (algebraMap K L) v) → i.val.Completion) : σ (y w) = τ (y z) :=
    span_diagonal L v
      (LinearMap.eqLocus (σ.toLinearMap.comp (LinearMap.proj w))
        (τ.toLinearMap.comp (LinearMap.proj z))) (fun x => DFunLike.congr_fun h x) y
  have hw : z = w := by
    by_contra hne
    simpa [hne] using he (Pi.single w 1)
  subst z
  congr 1
  ext y
  simpa using he (Pi.single w y)

lemma resEmb_bijective [IsAlgClosed F] : Bijective (resEmb L v F) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨resEmb_injective .., ?_⟩
  rw [Fintype.card_sigma, AlgHom.card, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (AlgHom.card ..).trans (finrank_eq w.property)

variable {L}

lemma prod_norm (x : L) :
    ∏ w : Above (algebraMap K L) v,
      Algebra.norm v.Completion (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.norm K x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings K]
  simp_rw [Algebra.norm_eq_prod_embeddings v.Completion E]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)

lemma sum_trace (x : L) :
    ∑ w : Above (algebraMap K L) v,
      Algebra.trace v.Completion _ (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.trace K L x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_sum, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings E]
  simp_rw [trace_eq_sum_embeddings E]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)

lemma prod_normMap (x : Lˣ) :
    ∏ w : Above (algebraMap K L) v, normMap w.property (w.val.algebraUnits x) =
    v.algebraUnits (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [Units.coe_prod]
  exact prod_norm v x.val

end

variable [Algebra K L]

section
attribute [local instance] Above.algebra Above.finite

variable [IsGalois K L]

lemma map_prod_norm (w : Above (algebraMap K L) v)
    (x : (z : Above (algebraMap K L) v) → z.val.Completion) :
    map _ w.property (∏ z, Algebra.norm v.Completion (x z)) =
      ∏ g : Gal(L/K), map (v := (g⁻¹ • w).val) (g : L →+* L) (w := w.val) rfl (x (g⁻¹ • w)) := by
  refine (denseRange_algebraMap_pi Subtype.val_injective).induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (continuous_map _ _).comp (continuous_finsetProd _ fun z _ =>
      (continuous_algebraNorm _).comp (continuous_apply z))
  · exact continuous_finsetProd _ fun _ _ =>
      (continuous_map _ _).comp (continuous_apply _)
  · intro y
    simp only [Pi.algebraMap_apply, prod_norm, map_algebraMap, Algebra.norm_eq_prod_automorphisms,
      map_prod]
    refine Finset.prod_congr rfl fun g _ => ?_
    exact (map_algebraMap (g : L →+* L) (v := (g⁻¹ • w).val) (w := w.val) rfl y).symm

lemma mapUnits_prod_normMap (w : Above (algebraMap K L) v)
    (x : (z : Above (algebraMap K L) v) → z.val.Completionˣ) :
    mapUnits w.property (∏ z, normMap z.property (x z)) =
      ∏ g : Gal(L/K), mapUnits
        (show w.val.comap (g : L →+* L) = (g⁻¹ • w).val from rfl) (x (g⁻¹ • w)) := by
  apply Units.ext
  rw [coe_mapUnits, Units.coe_prod, Units.coe_prod]
  exact map_prod_norm w fun z => (x z).val

lemma card_smul (w z : Above (algebraMap K L) v) :
    Nat.card {g : Gal(L/K) // g • z.val = w.val} = z.val.relDeg (algebraMap K L) := by
  have H := map_prod_norm w (fun y => if y = z then ((2:ℕ):_) else 1)
  simp only [apply_ite (Algebra.norm v.Completion), Algebra.norm_natCast, map_one,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, finrank_eq z.property, map_pow, map_natCast] at H
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  apply (Nat.cast_injective (R := w.val.Completion))
  rw [Nat.cast_pow, Nat.cast_pow, H, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro g _
  have he : g • z.val = w.val ↔ g⁻¹ • w = z :=
    (show (g • z).val = w.val ↔ _ from
      Subtype.val_injective.eq_iff.trans (eq_comm.trans inv_smul_eq_iff.symm))
  simp only [he]
  split <;> simp only [map_natCast, map_one]

instance : MulAction.IsPretransitive Gal(L/K) (Above (algebraMap K L) v) where
  exists_smul_eq z w := by
    have hpos : 0 < Nat.card {g : Gal(L/K) // g • z.val = w.val} :=
      (card_smul w z).symm ▸ relDeg_pos ..
    obtain ⟨⟨g,hg⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨g, Subtype.ext hg⟩

lemma exists_smul {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  let v := z.comap (algebraMap K L)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq Gal(L/K)
    (⟨y,h⟩ : Above (algebraMap K L) v) ⟨z,rfl⟩
  exact ⟨g, congrArg Subtype.val hg⟩

lemma relDeg_eq {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    y.relDeg (algebraMap K L) = z.relDeg (algebraMap K L) := by
  obtain ⟨g,rfl⟩ := exists_smul h
  simp

lemma card_above_mul_relDeg {z : Place L} (h : z.comap (algebraMap K L) = v) :
    Fintype.card (Above (algebraMap K L) v) * z.relDeg (algebraMap K L) =
    Module.finrank K L := by
  rw [← sum_relDeg K L v, ← Finset.card_univ, ← Finset.sum_const_nat]
  intro y _
  exact relDeg_eq (y.property.trans h.symm)

lemma range_normMap_eq {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v) :
    (normMap hy).range = (normMap hz).range := by
  suffices ∀ (u w : Place L) (hu : u.comap (algebraMap K L) = v)
      (hw : w.comap (algebraMap K L) = v), (normMap hu).range ≤ (normMap hw).range from
    le_antisymm (this ..) (this ..)
  intro u w hu hw
  obtain ⟨g,rfl⟩ := exists_smul (hu.trans hw.symm)
  rintro _ ⟨x,rfl⟩
  exact ⟨_, normMap_gal g hu hw (comap_smul_self ..) x⟩

end

open MulAction

variable {w : Place L} (h : w.comap (algebraMap K L) = v)

omit [NumberField K] in
lemma stabilizer_comap (g : stabilizer Gal(L/K) w) :
    w.comap (g.val : L →+* L) = w := (smul_eq_iff ..).mp g.property

def stabilizerAlgEquiv (g : stabilizer Gal(L/K) w) :
    letI := mapAlgebra _ h
    Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  { mapEquiv g.val.toRingEquiv (stabilizer_comap g) with
    commutes' x := by
      change map _ (stabilizer_comap g) (map _ h x) = map _ h x
      rw [← map_comp_apply]
      have he : (g.val : L →+* L).comp (algebraMap K L) = algebraMap K L :=
        RingHom.ext g.val.commutes
      simp only [he] }

lemma stabilizerAlgEquiv_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerAlgEquiv h g x = map _ (stabilizer_comap g) x := rfl

def stabilizerHom :
    letI := mapAlgebra _ h
    stabilizer Gal(L/K) w →* Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  { toFun := stabilizerAlgEquiv h
    map_one' := AlgEquiv.ext (fun x => by
      rw [stabilizerAlgEquiv_apply]
      change map _ w.comap_id x = x
      rw [map_id]; rfl)
    map_mul' g k := AlgEquiv.ext (map_comp_apply _ _ (stabilizer_comap k) (stabilizer_comap g)) }

lemma stabilizerHom_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerHom h g x = map _ (stabilizer_comap g) x := rfl

lemma stabilizerHom_injective :
    letI := mapAlgebra _ h
    Injective (stabilizerHom h) := by
  let := mapAlgebra _ h
  intro g k he
  refine Subtype.ext (AlgEquiv.ext fun x => ?_)
  have hx := DFunLike.congr_fun he (algebraMap L w.Completion x)
  rw [stabilizerHom_apply, stabilizerHom_apply, map_algebraMap, map_algebraMap] at hx
  exact (algebraMap L w.Completion).injective hx

variable [IsGalois K L]

lemma card_stabilizer (K : Type*) [Field K] [NumberField K]
    [Algebra K L] [IsGalois K L] (w : Place L) :
    Nat.card (stabilizer Gal(L/K) w) = w.relDeg (algebraMap K L) :=
  card_smul (K := K) ⟨w,rfl⟩ ⟨w,rfl⟩

lemma mapAlgebra_isGalois :
    letI := mapAlgebra _ h
    IsGalois v.Completion w.Completion := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  refine IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm ?_ ?_)
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [finrank_eq h, ← card_stabilizer]
    exact Nat.card_le_card_of_injective _ (stabilizerHom_injective h)

lemma stabilizerHom_bijective :
    letI := mapAlgebra _ h
    Bijective (stabilizerHom h) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨stabilizerHom_injective h, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_stabilizer,
    IsGalois.card_aut_eq_finrank, finrank_eq h]

/-- Stabilizer of a place as local Galois group. -/
def stabilizerEquiv :
    letI := mapAlgebra _ h
    stabilizer Gal(L/K) w ≃* Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  MulEquiv.ofBijective _ (stabilizerHom_bijective h)

lemma stabilizerEquiv_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerEquiv h g x = map _ (stabilizer_comap g) x := rfl

lemma mapUnits_normMap (x : w.Completionˣ) :
    mapUnits h (normMap h x) =
      ∏ g : stabilizer Gal(L/K) w, mapUnits (stabilizer_comap g) x := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  apply Units.ext
  rw [Units.coe_prod]
  change algebraMap v.Completion w.Completion (Algebra.norm _ _) = _
  rw [Algebra.norm_eq_prod_automorphisms]
  exact (Fintype.prod_equiv (stabilizerEquiv h).toEquiv _ _ (fun _ => rfl)).symm

lemma mem_range_map (x : w.Completion) :
    x ∈ Set.range (map _ h) ↔ ∀ g : stabilizer Gal(L/K) w, map _ (stabilizer_comap g) x = x := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).trans (stabilizerEquiv h).surjective.forall

lemma mem_range_mapUnits (x : w.Completionˣ) :
    x ∈ (mapUnits h).range ↔ ∀ g : stabilizer Gal(L/K) w,
      mapUnits (stabilizer_comap g) x = x := by
  simp only [Units.ext_iff, coe_mapUnits, ← mem_range_map h]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨Units.mk0 y (fun h0 => x.ne_zero (by rw [← hy, h0, map_zero])), Units.ext hy⟩

end OAI.NumberTheory.Transcendence.Arith.Place

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
open Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

lemma exists_smul {y z : FinPlace L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  have hp : (fin y).comap _ = (fin z).comap _ := over h
  obtain ⟨g,hg⟩ := Place.exists_smul hp
  exact ⟨g, Place.fin.inj hg⟩

lemma card_above_mul_relDeg {w : FinPlace L} {v : FinPlace K}
    (h : w.comap (algebraMap K L) = v) :
    Fintype.card (Above (algebraMap K L) v) * (fin w).relDeg (algebraMap K L) =
    Module.finrank K L := by
  rw [Fintype.card_congr (aboveEquiv ..), Place.card_above_mul_relDeg (over h)]

end OAI.NumberTheory.Transcendence.Arith.FinPlace
