module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath
public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthBasic
import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthLayers
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Full ℓ-adic image by connected specialization of a finite cover

Suppose M is a continuous representation of the fundamental group,
on a finite free ℤℓ-module, of a connected affine. Then there is
a connected finite étale cover X such that if a K-point (over any
subfield of ℂ) has connected X-fiber, the specialization
representation of Aut(ℂ/K) has the full image. See `cover`.

Uses depth theory (One/J) to reduce this to a finite continuous
quotient.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GaloisSpecialization

open Site

/-! ## Connectedness via solutions -/

variable {R : Type} [CommRing R]

section
variable [ConnectedSpace (PrimeSpectrum R)] {x : (Sp R).GeomPt}
variable {A : Type} [CommRing A] [Algebra R A]
  [Module.Finite R A] [Algebra.Etale R A]

private def switch (a : A) (ha : IsIdempotentElem a) : (Bool → A) →ₐ[R] A where
  toFun f := f false + a * (f true - f false)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp only [Pi.add_apply]; ring
  map_mul' f g := by
    simp only [Pi.mul_apply]
    linear_combination -(f true - f false) * (g true - g false) * ha.eq
  commutes' _ := by simp

private lemma idemp_unique (s : Sol x.rv A)
    (orbit : ∀ t, ∃ g : EtPath x x, FPath.trSol g s = t)
    {a b : A} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (e : s a = s b) : a = b := by
  have h : switch (R := R) a ha = switch b hb := by
    apply EtSite.faithful (x := x)
    intro t
    obtain ⟨g,rfl⟩ := orbit t
    rw [← FPath.trSol_comp, ← FPath.trSol_comp]
    congr 1
    refine Sol.ext fun f => ?_
    simp [switch, e]
  simpa [switch] using DFunLike.congr_fun h (fun i => if i then 1 else 0)

lemma connected_cover (s : Sol x.rv A)
    (orbit : ∀ t, ∃ g : EtPath x x, FPath.trSol g s = t) :
    ConnectedSpace (Sp A) := by
  have := s.toRingHom.domain_nontrivial
  suffices PreconnectedSpace (PrimeSpectrum A) from
    (show ConnectedSpace (PrimeSpectrum A) from ⟨inferInstance⟩)
  refine preconnectedSpace_iff_clopen.mpr fun u hu => ?_
  let e := (PrimeSpectrum.isIdempotentElemEquivClopens (R := A)).symm
  have k (v) (h : s (e ⟨u,hu⟩) = s (e v)) : u = v :=
    congrArg SetLike.coe (e.injective (Subtype.ext (idemp_unique s orbit
      (e _).prop (e v).prop h)))
  by_cases z : s (e ⟨u,hu⟩) = 0
  · left
    apply k ⊥
    rw [z]
    rw [map_bot]; exact (map_zero s).symm
  · right
    apply k ⊤
    rw [(mul_eq_left₀ z).mp (IsIdempotentElem.map (e ⟨u,hu⟩).prop s)]
    rw [map_top]; exact (map_one s).symm

end

variable {Ω K : Type} [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra K Ω]

lemma transitive_alg {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B]
    [ConnectedSpace (PrimeSpectrum B)] (s t : B →ₐ[K] Ω) :
    ∃ σ : Gal(Ω/K), ∀ b : B, σ (s b) = t b := by
  let L := s.range.toIntermediateField (fun x hx => by
    obtain ⟨b,rfl⟩ := hx
    exact s.range.inv_mem_of_algebraic (x := s.rangeRestrict b)
      ((Algebra.IsAlgebraic.isAlgebraic b).algHom s))
  let f : B →ₐ[K] L := s.rangeRestrict
  have surj : Surjective f := s.rangeRestrict_surjective
  have := IsArtinianRing.of_finite K B
  have sub : Subsingleton (PrimeSpectrum B) :=
    ⟨fun _ _ => isPreconnected_univ.subsingleton trivial trivial⟩
  have ker := congrArg PrimeSpectrum.asIdeal (sub.allEq
    ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩ ⟨RingHom.ker t.toRingHom, RingHom.ker_isPrime _⟩)
  have := Module.Finite.of_surjective f.toLinearMap surj
  obtain ⟨σ,h⟩ := Fields.exists_extend (f.liftOfSurjective surj t ker.le) (.inl (by
    rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  exact ⟨σ, fun b => (h (f b)).trans (f.liftOfSurjective_apply ..)⟩

section
open scoped TensorProduct
variable {A : Type} [CommRing A] [Algebra R A] [Module.Finite R A]

lemma transitive_sol (φ : R →+* K)
    (c : ConnectedSpace (pullback (Sp.map φ) (Sp.map (algebraMap R A)) : Scheme))
    {ψ : R →+* Ω} (e : (algebraMap K Ω).comp φ = ψ) (s t : Sol ψ A) :
    ∃ σ : Gal(Ω/K), ∀ a, σ (s a) = t a := by
  subst ψ
  let := φ.toAlgebra
  have : ConnectedSpace (PrimeSpectrum (K ⊗[R] A)) :=
    (pullbackSpecIso R K A).hom.homeomorph.connectedSpace_iff.mp c
  obtain ⟨s,rfl⟩ := Sol.tensorEquiv.surjective s
  obtain ⟨t,rfl⟩ := Sol.tensorEquiv.surjective t
  obtain ⟨σ,h⟩ := transitive_alg (Sol.equivAlgHom s) (Sol.equivAlgHom t)
  exact ⟨σ, fun a => h (1 ⊗ₜ a)⟩

omit [IsAlgClosed Ω] in
lemma algebraic_sol (φ : R →+* K)
    {ψ : R →+* Ω} (e : (algebraMap K Ω).comp φ = ψ) (s : Sol ψ A) (a : A) :
    IsAlgebraic K (s a) := by
  subst ψ
  let := φ.toAlgebra
  obtain ⟨s,rfl⟩ := Sol.tensorEquiv.surjective s
  exact (Algebra.IsAlgebraic.isAlgebraic (1 ⊗ₜ a)).algHom (Sol.equivAlgHom s)

end

open Filter Topology

lemma limit_gal {I : Type*} (u : Ultrafilter I) (s : I → Gal(Ω/K)) :
    ∃ τ : Gal(Ω/K), ∀ x, IsAlgebraic K x → ∀ᶠ i in u, s i x = τ x := by
  have h (x : algebraicClosure K Ω) : ∃ y, ∀ᶠ i in u, s i x = y := by
    have n : minpoly K (x : Ω) ≠ 0 :=
      minpoly.ne_zero ((mem_algebraicClosure_iff.mp x.prop).isIntegral)
    have : ∀ᶠ i in u, ∃ y ∈ (minpoly K (x : Ω)).rootSet Ω, s i x = y :=
      Eventually.of_forall fun i => ⟨_, (Polynomial.mem_rootSet_of_ne n).mpr (by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]), rfl⟩
    obtain ⟨y,-,e⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Polynomial.rootSet_finite ..)).mp this
    exact ⟨_,e⟩
  choose y e using h
  have eq (a : K) : y (algebraMap K _ a) = algebraMap K Ω a := by
    obtain ⟨i,h⟩ := (e (algebraMap K _ a)).exists
    rw [← h]
    exact (s i).commutes a
  let f : algebraicClosure K Ω →ₐ[K] Ω :=
    { toFun := y
      commutes' := eq
      map_zero' := by simpa using eq 0
      map_one' := by simpa using eq 1
      map_add' := fun a b => by
        obtain ⟨_,ha,hb,h⟩ := ((e a).and ((e b).and (e (a+b)))).exists
        rw [← h, ← ha, ← hb]; exact map_add _ _ _
      map_mul' := fun a b => by
        obtain ⟨_,ha,hb,h⟩ := ((e a).and ((e b).and (e (a*b)))).exists
        rw [← h, ← ha, ← hb]; exact map_mul _ _ _ }
  obtain ⟨τ,hτ⟩ := Fields.exists_extend f (.inl (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  refine ⟨τ, fun x h => ?_⟩
  let z : algebraicClosure K Ω := ⟨x, mem_algebraicClosure_iff.mpr h⟩
  exact (e z).mono fun i hi => hi.trans (hτ z).symm

/-! ## Galois paths -/

section
variable {y : (Sp R).GeomPt} [Algebra K y.Ω] {φ : R →+* K}
  (e : (algebraMap K y.Ω).comp φ = y.rv)

def emb (σ : Gal(y.Ω/K)) : EtEmbedding y y :=
  .ofRing σ.toRingHom (by rw [← e]; ext a; exact σ.commutes _)

def galPath : Gal(y.Ω/K) →* EtPath y y where
  toFun σ := (emb e σ).path
  map_one' := EtEmbedding.id_path
  map_mul' σ τ := EtEmbedding.comp_path (emb e τ) (emb e σ)

variable [ConnectedSpace (PrimeSpectrum R)]

lemma galPath_trSol {A : Type} [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.Etale R A]
    (σ) (s : Sol y.rv A) (a) :
    (galPath e σ).trSol s a = σ (s a) :=
  (emb e σ).path_trSol s a

lemma compact_galPath : IsCompact (Set.range (galPath e)) := by
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun u hu => ?_
  let s := invFun (galPath e)
  have sec : ∀ᶠ i in u, galPath e (s i) = i :=
    (show ∀ᶠ i in u, i ∈ Set.range (galPath e) from hu).mono fun _ hi => invFun_eq hi
  obtain ⟨τ,hτ⟩ := limit_gal u s
  refine ⟨_, Set.mem_range_self τ, fun V hV => ?_⟩
  obtain ⟨A,_,_,_,_,t,m⟩ := FPath.nhds_basis_sol _ hV
  have : Finite (Sol y.rv A) := (EtSite.lisse_sol (A := A)).finite y
  obtain ⟨r,hr⟩ : ∃ r, ∀ᶠ i : EtPath y y in u, i.trSol t = r :=
    (Ultrafilter.eventually_exists_iff (P := fun r (i : EtPath y y) => i.trSol t = r)).mp (Eventually.of_forall fun i => ⟨_, rfl⟩)
  have eq : r = (galPath e τ).trSol t := by
    refine Sol.ext fun a => ?_
    obtain ⟨i,hi,hi',v⟩ := (hr.and (sec.and (hτ _ (algebraic_sol φ e t a)))).exists
    conv => lhs; rw [← hi, ← hi']
    simpa only [galPath_trSol]
  exact hr.mono fun i h => m i (h.trans eq)

end

variable {S : Scheme.{0}} {x y : S.GeomPt}

-- cf. One/H/FT/Monodromy (repeat here to limit imports)
def based (p : EtPath x y) :
    EtPath y y →* EtPath x x where
  toFun g := (p.trans g).trans p.symm
  map_one' := by simp [FPath.one_def]
  map_mul' g h := by
    simp only [FPath.mul_def, FPath.trans_assoc]
    rw [← FPath.trans_assoc p.symm, FPath.symm_trans, FPath.refl_trans]

lemma continuous_based (p : EtPath x y) :
    Continuous (based p) := FPath.continuous_trans.comp
      ((FPath.continuous_trans.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)

lemma based_trans (p : EtPath x y) (g) :
    (based p g).trans p = p.trans g := by
  change ((p.trans g).trans p.symm).trans p = _
  rw [FPath.trans_assoc, FPath.symm_trans, FPath.trans_refl]

section
variable [ConnectedSpace (PrimeSpectrum R)] {x : (Sp R).GeomPt}

/-- Galois paths, transported to x, recovering every value of M. -/
def Full {G : Type*} [Group G] (M : EtPath x x →* G)
    {K : Type} [Field K] {y : (Sp R).GeomPt} [Algebra K y.Ω] {φ : R →+* K}
    (e : (algebraMap K y.Ω).comp φ = y.rv) (q : EtPath x y) : Prop :=
  ∀ g, ∃ σ, M (based q (galPath e σ)) = M g

def HasCover {G : Type*} [Group G] (M : EtPath x x →* G) : Prop :=
  ∃ (X : Scheme) (f : X ⟶ Sp R),
    ConnectedSpace X ∧ IsFinite f ∧ Etale f ∧
    ∀ {K : Type} [Field K] (φ : R →+* K),
      ConnectedSpace (pullback (Sp.map φ) f : Scheme) →
      ∀ {y : (Sp R).GeomPt} [Algebra K y.Ω]
        (e : (algebraMap K y.Ω).comp φ = y.rv) (q : EtPath x y), Full M e q

lemma cover_finite {G : Type} [Group G] [Finite G]
    (M : EtPath x x →* G) (m : IsLocallyConstant M) : HasCover M := by
  have l : IsLocallyConstant M.rangeRestrict :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
      (m.eventually_eq g).mono fun _ h => Subtype.ext h
  let t := MulAction.toPermHom M.range M.range
  obtain ⟨A,_,_,_,_,v,tr⟩ := EtSite.realize (t.comp M.rangeRestrict) (l.comp t)
  have step g : FPath.trSol g (v 1) = v (M.rangeRestrict g) := by
    rw [tr]
    change v (M.rangeRestrict g * 1) = _
    rw [mul_one]
  refine ⟨_, Sp.map (algebraMap R A), connected_cover (v 1) ?_,
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance), ?_⟩
  · intro s
    obtain ⟨⟨_,g,rfl⟩,rfl⟩ := v.surjective s
    exact ⟨g,step g⟩
  intro K _ φ conn y _ e q g
  obtain ⟨σ,hσ⟩ := transitive_sol φ conn e (q.trSol (v 1)) (q.trSol (v (M.rangeRestrict g)))
  suffices M.rangeRestrict (based q (galPath e σ)) = M.rangeRestrict g from
    ⟨σ, congrArg Subtype.val this⟩
  apply v.injective
  apply q.trSol.injective
  rw [← step, ← Equiv.trans_apply, ← FPath.trSol_trans, based_trans, FPath.trSol_trans]
  exact Sol.ext fun a => (galPath_trSol e σ _ _).trans (hσ a)

end

/-! ## Finite detection and ℓ-adic specialization -/
open Matrix MumfordTate.J MumfordTate.J.Depth

variable (p : Nat.Primes) {n : Type} [DecidableEq n] [Fintype n]

lemma finite_detect (H : Subgroup (GL n ℤ_[p])) :
    ∃ b, ∀ H' : Subgroup (GL n ℤ_[p]), IsClosed (SetLike.coe H') → H' ≤ H →
      (∀ x ∈ H, ∃ y ∈ H', redPow p b y = redPow p b x) → H' = H := by
  obtain ⟨a,ha,eq⟩ := ((eventually_ge_atTop 2).and (layerIndex_eventually p H)).exists
  refine ⟨a+1, fun H' c h s => ?_⟩
  have diff {x y} (e : redPow p (a+1) y = redPow p (a+1) x) :
      y⁻¹ * x ∈ depth p n a := by
    apply depth_anti p n (Nat.le_succ a)
    rw [mem_depth, map_mul, map_inv, e, inv_mul_cancel]
  have full : H ⊓ depth p n a ≤ H' := by
    apply depth_full p (deep p ha) c h
    rw [← eq, layerIndex_eq, layerIndex_eq]
    apply Subgroup.card_le_of_le
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    obtain ⟨y,hy,e⟩ := s x hx
    refine ⟨y,⟨hy, ?_⟩,e⟩
    simpa using (depth p n a).mul_mem hx' ((depth p n a).inv_mem (diff e))
  refine le_antisymm h fun x hx => ?_
  obtain ⟨y,hy,e⟩ := s x hx
  simpa using H'.mul_mem hy (full ⟨H.mul_mem (H.inv_mem (h hy)) hx, diff e⟩)

variable [ConnectedSpace (PrimeSpectrum R)] {x : (Sp R).GeomPt}

/-- There is a connected finite étale cover guaranteeing full image of a
continuous ℓ-adic monodromy representation under Galois specialization
(over any field, using automorphisms of any algebraically closed
extension). -/
theorem cover (M : EtPath x x →* GL n ℤ_[p]) (m : Continuous M) : HasCover M := by
  obtain ⟨b,d⟩ := finite_detect p M.range
  have l : IsLocallyConstant ((redPow p b).comp M) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    have h := (m.mul (continuous_const (y := (M g)⁻¹))).continuousAt (x := g)
    filter_upwards [h.eventually ((depth_isOpen p n b).mem_nhds (by
      simp))] with u hu
    change M u * (M g)⁻¹ ∈ depth p n b at hu
    rw [mem_depth, map_mul, map_inv, mul_inv_eq_one] at hu
    exact hu
  obtain ⟨X,f,c,fnt,et,h⟩ := cover_finite _ l
  refine ⟨X,f,c,fnt,et,?_⟩
  intro K _ φ conn y _ e q g
  have eq : ((M.comp (based q)).comp (galPath e)).range = M.range := by
    apply d
    · rw [MonoidHom.coe_range, MonoidHom.coe_comp, Set.range_comp]
      exact ((compact_galPath e).image (m.comp (continuous_based q))).isClosed
    · rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩
    · rintro _ ⟨t,rfl⟩
      obtain ⟨σ,u⟩ := h φ conn e q t
      exact ⟨_, ⟨σ,rfl⟩, u⟩
  exact eq.ge ⟨g,rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.GaloisSpecialization
