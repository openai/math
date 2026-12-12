module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Groups.Tangent.Radical

public section

open IsLocalRing

section Cotangent

open KaehlerDifferential

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

lemma Algebra.FormallySmooth.split_kerCotangentToTensor
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra.FormallySmooth R B] (h : Function.Surjective (algebraMap A B)) :
    ∃ l, l ∘ₗ kerCotangentToTensor R A B = LinearMap.id := by
  let f := IsScalarTower.toAlgHom R A B
  have hs : Function.Surjective f.kerSquareLift := by
    intro b
    obtain ⟨a,rfl⟩ := h b
    exact ⟨_, f.kerSquareLift_mk a⟩
  have hn : IsNilpotent (RingHom.ker f.kerSquareLift.toRingHom) :=
    ⟨2,by rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]; rfl⟩
  rw [← nonempty_subtype, (retractionKerCotangentToTensorEquivSection h).nonempty_congr]
  exact ⟨⟨_, Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id R B) _ hs hn⟩⟩

lemma RingHom.exists_tangent_ker {f : R →+* A}
    [Algebra A B] (hs : Function.Surjective (algebraMap A B))
    (h : ((algebraMap A B).comp f).FormallySmooth)
    {I : Ideal A} (hI : I = ker (algebraMap A B))
    (d : I.Cotangent →ₗ[A] B) :
    ∃ v : f.Tangent (algebraMap A B), ∀ x : I, v x = d (I.toCotangent x) := by
  subst I
  let := f.toAlgebra
  let := ((algebraMap A B).comp f).toAlgebra
  have : Algebra.FormallySmooth R B := h
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨l,hl⟩ := Algebra.FormallySmooth.split_kerCotangentToTensor (R := R) hs
  exact ⟨Tangent.cotangentEquiv R A B (d ∘ₗ l ∘ₗ TensorProduct.mk A _ _ 1), fun x =>
    congrArg d (LinearMap.congr_fun hl (Ideal.toCotangent _ x))⟩

lemma RingHom.exists_tangent_residue {f : R →+* A} [IsLocalRing A]
    (h : ((residue A).comp f).FormallySmooth)
    (d : CotangentSpace A →ₗ[ResidueField A] ResidueField A) :
    ∃ v : f.Tangent (residue A), ∀ x : maximalIdeal A, v x = d (jet A x) :=
  exists_tangent_ker residue_surjective h ker_residue.symm (d.restrictScalars A)

end Cotangent

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

lemma mapsTo_span (D : Derivation R A A) {s : Set A} (h : ∀ x ∈ s, D x ∈ Ideal.span s) :
    Set.MapsTo D (Ideal.span s) (Ideal.span s) := by
  intro x hx
  change D x ∈ Ideal.span s
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact (map_zero D).symm ▸ (Ideal.span s).zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (Ideal.span s).add_mem hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact (Ideal.span s).add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)

lemma card_le_height [Algebra ℚ A] {n : ℕ} (x : Fin n → A)
    (h : ∀ i, ∃ D : Derivation R A A, D (x i) = 1 ∧ ∀ j < i, D (x j) = 0)
    (p : Ideal A) [p.IsPrime] (hx : ∀ i, x i ∈ p) :
    (n : ℕ∞) ≤ p.height := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    let s := Set.range (x ∘ Fin.castSucc)
    let I := Ideal.span s
    have hs : I ≤ p := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun _ => hx _)
    obtain ⟨q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le hs
    have := hq.1.1
    have hlt : q < p := by
      obtain ⟨D,hD,hD'⟩ := h (Fin.last n)
      have hm : Set.MapsTo D I I := D.mapsTo_span (by
        rintro _ ⟨j,rfl⟩
        rw [Function.comp_apply,hD' _ (Fin.castSucc_lt_last _)]
        exact I.zero_mem)
      apply lt_of_le_not_ge hqp
      intro he
      exact hq.1.1.ne_top (q.eq_top_iff_one.mpr
        (hD ▸ show D _ ∈ q from D.mapsTo_minimalPrime hm hq (he (hx (Fin.last n)))))
    rw [Nat.cast_succ]
    refine (add_le_add (ih (x ∘ Fin.castSucc) ?_ q
      (fun i => hq.1.2 (Ideal.subset_span ⟨i,rfl⟩))) le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    intro i
    obtain ⟨D,hD,hD'⟩ := h i.castSucc
    exact ⟨D,hD,fun j hj => hD' _ hj⟩

end Derivation

lemma LinearMap.surjective_pi_of_residue
    {A M ι : Type*} [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M] [Finite ι]
    (f : M →ₗ[A] ι → A)
    (h : ∀ y : ι → ResidueField A, ∃ x : M, ∀ i, residue A (f x i) = y i) :
    Function.Surjective f := by
  classical
  let := Fintype.ofFinite ι
  rw [← range_eq_top, ← top_le_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge (fun z _ => ?_)
  obtain ⟨x,hx⟩ := h (fun i => residue A (z i))
  refine Submodule.mem_sup.mpr ⟨f x,⟨x,rfl⟩,z - f x, ?_, add_sub_cancel ..⟩
  let b := Pi.basisFun A ι
  rw [← b.sum_repr (z - f x)]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul ?_ (Submodule.mem_top))
  rw [← residue_eq_zero_iff]
  simp [b,hx]

lemma RingHom.regular_of_lift
    {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra ℚ A]
    (f : R →+* A) (h : ((residue A).comp f).FormallySmooth)
    (hlift : ∀ v : f.Tangent (residue A), ∃ w : f.Tangent (id A), ∀ a, residue A (w a) = v a) :
    IsRegularLocalRing A := by
  let b : Module.Basis (Fin (embeddingDim A)) (ResidueField A) (CotangentSpace A) :=
    Module.finBasis _ _
  choose x hx using show ∀ i, ∃ x, jet A x = b i from
    fun i => (maximalIdeal A).toCotangent_surjective (b i)
  have hs : Function.Surjective (Tangent.evalPi f (id A) (fun i => (x i).val)) := by
    refine LinearMap.surjective_pi_of_residue _ fun y => ?_
    obtain ⟨v,hv⟩ := exists_tangent_residue h (b.constr (ResidueField A) y)
    obtain ⟨w,hw⟩ := hlift v
    refine ⟨w, fun i => (hw _).trans ((hv (x i)).trans ?_)⟩
    rw [hx, b.constr_basis]
  let := f.toAlgebra
  refine (regular_iff A).mpr (le_antisymm (height_le_embeddingDim A)
    (Derivation.card_le_height (R := R) (fun i => (x i).val) ?_ _ (fun i => (x i).property)))
  intro i
  obtain ⟨w,hw⟩ := hs (fun j => if j = i then 1 else 0)
  exact ⟨Tangent.derivationEquiv R A A w, (congrFun hw i).trans (ite_eq_left rfl),
    fun j hj => (congrFun hw j).trans (ite_eq_right hj.ne)⟩

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

lemma SmoothAt.of_tangentMap_surjective (f : X ⟶ Sp k)
    [LocallyOfFiniteType f] [CharZero k] (x : X)
    (h : Function.Surjective (f.tangentMap (X.res x) (rfl : (X.ptOs x).map _ = _))) :
    f.SmoothAt x := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing (X.Os x) :=
    inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  let := ((f.pt (X.ptOs x)).toRingHom.comp (Rat.castHom k)).toAlgebra
  rw [smoothAt_iff_regular]
  refine RingHom.regular_of_lift (f.mapOs x) ?_ ?_
  · apply RingHom.FormallySmooth.of_comp (Sp.formallyEtale_ptOs (f x)).formallyUnramified
    rw [RingHom.comp_assoc, ← Sp.toRingHom_pt_ptOs, res_comp_affine]
    exact .of_perfectField (f.fpAt x).essFiniteType_res
  · intro v
    let e := Tangent.atEquiv (f := f) x (pt.support_ptRes x) (X.res x) (pt.evalOs'_ptRes x)
    obtain ⟨w,hw⟩ := h (e.symm v)
    refine ⟨Tangent.atEquiv x (pt.support_ptOs x) _ (pt.evalOs'_ptOs x) w, fun a => ?_⟩
    obtain ⟨s,_,rfl⟩ := X.exists_regAt a
    rw [Tangent.atEquiv_raw]
    change X.res x _ = _
    rw [← tangentMap_raw _ (ptRes_def x).symm]
    change f.tangentMap (X.res x) (ptRes_def x).symm w = _ at hw
    rw [hw, ← Tangent.atEquiv_raw x (pt.support_ptRes x) _ (pt.evalOs'_ptRes x)]
    exact congrArg (fun u => u (s x)) (e.apply_symm_apply v)

lemma SmoothAt.tangentMap_surjective {f : X ⟶ Y} {A B : Type u}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {x : X.pt A} {y : X.pt B} (h : f.SmoothAt x.support)
    {g : A →+* B} (hg : Function.Surjective g) (he : x.map g = y) :
    Function.Surjective (f.tangentMap g he) := by
  have := IsLocalHom.of_surjective g hg
  obtain ⟨z,-,hz⟩ := h.exists_chart_raw
  have hy : f.Chart y.support (fun i => z i y.support) := by rw [← he,pt.support_map]; exact hz
  intro v
  choose a ha using fun i => hg (v.raw (z i))
  obtain ⟨w,hw⟩ := hz.bijective_tangentEval.surjective a
  exact ⟨w,hy.bijective_tangentEval.injective (funext fun i =>
    (tangentMap_raw g he w (z i)).trans ((congrArg g (congrFun hw i)).trans (ha i)))⟩

lemma smoothAt_iff_tangentMap_surjective (f : X ⟶ Sp k)
    [LocallyOfFiniteType f] [CharZero k] (x : X) :
    f.SmoothAt x ↔ Function.Surjective (f.tangentMap (X.res x) (rfl : (X.ptOs x).map _ = _)) :=
  ⟨fun h => SmoothAt.tangentMap_surjective (by rwa [pt.support_ptOs]) (res_surjective x) _,
    SmoothAt.of_tangentMap_surjective f x⟩

end AlgebraicGeometry.Scheme.Hom
