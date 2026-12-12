module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Differential
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent

/-!
# Extending coefficients in Lie algebras
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H : AGp S}
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {s : S.pt R} {s' : S.pt R'} {s'' : S.pt R''}

lemma map_zero_val (G : AGp S) (φ : R →+* R') (h : s.map φ = s') :
    (0 : G.pt s).val.map φ = (0 : G.pt s').val := by
  rw [← val_map φ h, map_zero]

variable [IsLocalRing R] [IsLocalRing R'] [IsLocalRing R'']

instance [IsNoetherianRing R] : Module.Finite R (G.Lie s) :=
  Module.Finite.equiv (Lie.tanEquiv G s).symm

/-- Extend coefficients Lie-algebraically along a map of local rings
(not required to be local). -/
def lieMap (G : AGp S) (φ : R →+* R') (h : s.map φ = s') :
    G.Lie s →ₛₗ[φ] G.Lie s' :=
  (Lie.tanEquiv G s').symm.toLinearMap.comp <|
    (G.alg.π.tangentMap φ (G.map_zero_val φ h)).comp (Lie.tanEquiv G s).toLinearMap

lemma tan_lieMap (φ : R →+* R') (h : s.map φ = s') (v : G.Lie s) :
    (G.lieMap φ h v).tan = G.alg.π.tangentMap φ (G.map_zero_val φ h) v.tan := rfl

lemma lieMap_raw_of_reg (φ : R →+* R') (h : s.map φ = s') (v : G.Lie s) (x : G.alg.X.Raw)
    (hx : G.alg.X.RegAt (0 : G.pt s).val.support x) :
    (G.lieMap φ h v).tan.raw x = φ (v.tan.raw x) := by
  rw [tan_lieMap, Scheme.Hom.tangentMap_raw_of_reg _ _ _ _ hx]

lemma lieMap_raw (φ : R →+* R') (h : s.map φ = s') [IsLocalHom φ]
    (v : G.Lie s) (x : G.alg.X.Raw) :
    (G.lieMap φ h v).tan.raw x = φ (v.tan.raw x) := by
  rw [tan_lieMap, Scheme.Hom.tangentMap_raw]

@[simp] lemma lieMap_id (v : G.Lie s) : G.lieMap (.id R) s.map_id v = v :=
  Lie.ext (Scheme.Hom.tangentMap_id v.tan)

@[simp] lemma lieMap_lieMap (φ : R →+* R') (h : s.map φ = s')
    (ψ : R' →+* R'') (h' : s'.map ψ = s'') (v : G.Lie s) :
    G.lieMap ψ h' (G.lieMap φ h v) =
      G.lieMap (ψ.comp φ) (by rw [← s.map_map, h, h']) v :=
  Lie.ext (Scheme.Hom.tangentMap_tangentMap φ (G.map_zero_val φ h)
    ψ (G.map_zero_val ψ h') v.tan)

lemma lieMap_congr {φ ψ : R →+* R'} {h : s.map φ = s'} {h' : s.map ψ = s'}
    (w : φ = ψ) (v : G.Lie s) : G.lieMap φ h v = G.lieMap ψ h' v := by
  subst ψ; rfl

lemma lieMap_injective (φ : R →+* R') (hφ : Function.Injective φ) (h : s.map φ = s') :
    Function.Injective (G.lieMap φ h) :=
  fun _ _ e => Lie.ext (Scheme.Hom.tangentMap_injective φ hφ (G.map_zero_val φ h)
    (congrArg Lie.tan e))

lemma lieMap_bijective (e : R ≃+* R') (h : s.map (e : R →+* R') = s') :
    Function.Bijective (G.lieMap (e : R →+* R') h) := by
  refine ⟨lieMap_injective _ e.injective h, fun v => ?_⟩
  exact ⟨G.lieMap (e.symm : R' →+* R) (by rw [← h]; simp) v, by
    rw [lieMap_lieMap]
    exact (lieMap_congr (ψ := RingHom.id R') (h' := s'.map_id) (by simp) v).trans (lieMap_id v)⟩

@[simp] lemma d_lieMap (f : G ⟶ H) (φ : R →+* R') (h : s.map φ = s') (v : G.Lie s) :
    f.d s' (G.lieMap φ h v) = H.lieMap φ h (f.d s v) := by
  ext1
  rw [tan_d, tan_lieMap, Scheme.Hom.dPt_tangentMap _ _ _ (alg_zero f s), tan_lieMap, tan_d]

variable {k : Type} [Field k] {p : S.pt k} {ι : Type*}

lemma lieMap_injective_of_field (φ : k →+* R) (h : p.map φ = s) :
    Function.Injective (G.lieMap φ h) :=
  lieMap_injective φ φ.injective h

section Basis
variable (φ : k →+* R) (h : p.map φ = s)

lemma basis_lieMap (b : Module.Basis ι k (G.Lie p)) :
    ∃ b' : Module.Basis ι R (G.Lie s), ∀ i, b' i = G.lieMap φ h (b i) := by
  obtain ⟨b',hb'⟩ := Scheme.Hom.tangentMap_basis φ (G.map_zero_val φ h)
    (b.map (Lie.tanEquiv G p))
  refine ⟨b'.map (Lie.tanEquiv G s).symm, fun i => Lie.ext ?_⟩
  rw [Module.Basis.map_apply, Lie.tan_symm_tanEquiv, hb', Module.Basis.map_apply,
    Lie.tanEquiv_apply, tan_lieMap]

def lieMapBasis (b : Module.Basis ι k (G.Lie p)) : Module.Basis ι R (G.Lie s) :=
  (basis_lieMap φ h b).choose

@[simp] lemma lieMapBasis_apply (b : Module.Basis ι k (G.Lie p)) (i : ι) :
    lieMapBasis φ h b i = G.lieMap φ h (b i) :=
  (basis_lieMap φ h b).choose_spec i

include h in
lemma finrank_lieMap : Module.finrank R (G.Lie s) = Module.finrank k (G.Lie p) := by
  rw [Module.finrank_eq_card_basis (lieMapBasis φ h (Module.finBasis _ _)), Fintype.card_fin]

lemma span_lieMap : Submodule.span R (Set.range (G.lieMap φ h)) = ⊤ := by
  apply top_unique
  rw [← (lieMapBasis φ h (Module.finBasis k (G.Lie p))).span_eq]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun _ =>
    ⟨_, (lieMapBasis_apply ..).symm⟩)

@[simp] lemma repr_lieMap (b : Module.Basis ι k (G.Lie p)) (v : G.Lie p) (i : ι) :
    (lieMapBasis φ h b).repr (G.lieMap φ h v) i = φ (b.repr v i) := by
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  have eq : (lieMapBasis φ h b).equivFun (G.lieMap φ h v) = fun i => φ (b.repr v i) := by
    rw [← LinearEquiv.eq_symm_apply, Module.Basis.equivFun_symm_apply]
    conv => lhs; rw [← b.sum_repr v]
    simp only [map_sum, map_smulₛₗ, lieMapBasis_apply]
  exact congrFun eq i

@[simp] lemma equivFun_lieMap [Finite ι] (b : Module.Basis ι k (G.Lie p)) (v : G.Lie p) (i : ι) :
    (lieMapBasis φ h b).equivFun (G.lieMap φ h v) i = φ (b.equivFun v i) :=
  repr_lieMap ..

include h in
lemma d_eq_iff_lieMap (f g : G ⟶ H) :
    f.d s = g.d s ↔ f.d p = g.d p := by
  constructor
  · intro e
    exact LinearMap.ext fun _ => lieMap_injective_of_field φ h
      (by rw [← d_lieMap, ← d_lieMap, e])
  · intro e
    apply LinearMap.ext_on_range (span_lieMap φ h)
    intro; rw [d_lieMap, d_lieMap, e]

end Basis

/-! ### Rational Lie algebra and extension to a ring via a point -/
section Rational

variable {A B : AGp (Sp k)} {q : (Sp k).pt R}

/-- Scalar extension of rational Lie algebra elements. -/
def extend (A : AGp (Sp k)) (q : (Sp k).pt R) :
    A.ratLie →ₛₗ[q.toRingHom] A.Lie q :=
  A.lieMap q.toRingHom (by simp)

lemma extend_injective (A : AGp (Sp k)) (q : (Sp k).pt R) :
    Function.Injective (A.extend q) :=
  lieMap_injective_of_field ..

lemma extend_sp (ι : k →+* R) (v : A.ratLie) :
    A.extend (Sp.pt ι) v = A.lieMap ι (by simp) v :=
  lieMap_congr (Sp.toRingHom_pt ι) v

@[simp] lemma extend_id (v : A.ratLie) :
    A.extend (Sp.pt (.id k)) v = v := by rw [extend_sp, lieMap_id]

lemma extend_sp_smul (ι : k →+* R) (a : k) (v : A.ratLie) :
    A.extend (Sp.pt ι) (a • v) = ι a • A.extend (Sp.pt ι) v := by
  simp

lemma extend_raw (q : (Sp k).pt R) (v : A.ratLie) (x : A.alg.X.Raw) :
    (A.extend q v).tan.raw x = q.toRingHom (v.tan.raw x) :=
  lieMap_raw ..

@[simp] lemma lieMap_extend {q' : (Sp k).pt R'} (φ : R →+* R') (h : q.map φ = q')
    (v : A.ratLie) :
    A.lieMap φ h (A.extend q v) = A.extend q' v := by
  rw [extend, lieMap_lieMap, extend]
  exact lieMap_congr (by rw [← h]; simp) _

@[simp] lemma d_extend (f : A ⟶ B) (q : (Sp k).pt R) (v : A.ratLie) :
    f.d q (A.extend q v) = B.extend q (f.d _ v) :=
  d_lieMap ..

lemma span_extend (A : AGp (Sp k)) (q : (Sp k).pt R) :
    Submodule.span R (Set.range (A.extend q)) = ⊤ :=
  span_lieMap ..

lemma finrank_lie_eq (A : AGp (Sp k)) (q : (Sp k).pt R) :
    Module.finrank R (A.Lie q) = A.dim :=
  finrank_lieMap q.toRingHom (by simp)

/-- Extend a basis of the rational Lie algebra to a basis over another field. -/
def extendBasis (q : (Sp k).pt R) (b : Module.Basis ι k A.ratLie) :
    Module.Basis ι R (A.Lie q) :=
  lieMapBasis q.toRingHom (by simp) b

@[simp] lemma extendBasis_apply (q : (Sp k).pt R) (b : Module.Basis ι k A.ratLie) (i : ι) :
    extendBasis q b i = A.extend q (b i) :=
  lieMapBasis_apply ..

@[simp] lemma extendBasis_id (b : Module.Basis ι k A.ratLie) :
    extendBasis (Sp.pt (.id k)) b = b := by ext1; simp

@[simp] lemma repr_extend (b : Module.Basis ι k A.ratLie) (v : A.ratLie) (i : ι) :
    (extendBasis q b).repr (A.extend q v) i = q.toRingHom (b.repr v i) :=
  repr_lieMap ..

@[simp] lemma equivFun_extend [Finite ι] (b : Module.Basis ι k A.ratLie) (v : A.ratLie) (i : ι) :
    (extendBasis q b).equivFun (A.extend q v) i = q.toRingHom (b.equivFun v i) :=
  repr_extend ..

end Rational

end OAI.NumberTheory.Transcendence.AGp
