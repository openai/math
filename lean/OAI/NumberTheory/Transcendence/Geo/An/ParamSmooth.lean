module

public import OAI.NumberTheory.Transcendence.Geo.An.GeometrySpec
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances

/-!
# Analytic parametrization detects algebraic smoothness

If a holomorphic parametrization from a manifold spans algebraic tangent,
a basis of the cotangent space pulls back to part of a coordinate system.
Then the flag of slices gives a prime chain proving regularity.
-/

open Function IsLocalRing

namespace RingHom.Tangent

open KaehlerDifferential

variable {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]

omit [IsLocalRing A] in
lemma extend_aux [Algebra R A] {K : Type} [CommRing K] [Algebra A K]
    [Algebra R K] [IsScalarTower R A K] [Algebra.FormallySmooth R K]
    (h : Surjective (algebraMap A K)) (I : Ideal A) (hI : I = ker (algebraMap A K))
    (d : I.Cotangent →ₗ[A] K) :
    ∃ v : (algebraMap R A).Tangent (algebraMap A K), ∀ x : I, v x = d (I.toCotangent x) := by
  subst I
  let f := IsScalarTower.toAlgHom R A K
  have hs : Surjective f.kerSquareLift := by
    intro b
    obtain ⟨a,rfl⟩ := h b
    exact ⟨_, f.kerSquareLift_mk a⟩
  have hn : IsNilpotent (ker f.kerSquareLift.toRingHom) := by
    rw [f.ker_kerSquareLift]
    exact ⟨2, Ideal.cotangentIdeal_square _⟩
  obtain ⟨l,hl⟩ := (retractionKerCotangentToTensorEquivSection (R := R) h).symm
    ⟨_, Algebra.FormallySmooth.comp_liftOfSurjective (.id R K) f.kerSquareLift hs hn⟩
  refine ⟨cotangentEquiv R A K (d.comp (l.comp (TensorProduct.mk A K _ 1))), fun x => ?_⟩
  rw [cotangentEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    ← kerCotangentToTensor_toCotangent, ← LinearMap.comp_apply (f := l), hl]
  rfl

public lemma exists_of_jetDual (f : R →+* A) (hs : ((residue A).comp f).FormallySmooth)
    (d : CotangentSpace A →ₗ[ResidueField A] ResidueField A) :
    ∃ v : f.Tangent (residue A), ∀ x : maximalIdeal A,
      v x = d ((maximalIdeal A).toCotangent x) := by
  let := f.toAlgebra
  have : Algebra.FormallySmooth R (ResidueField A) :=
    RingHom.formallySmooth_algebraMap.mp hs
  exact extend_aux (R := R) (A := A) (K := ResidueField A) residue_surjective _
    ker_residue.symm (d.restrictScalars A)

lemma eval_basis (f : R →+* A) (hs : ((residue A).comp f).FormallySmooth)
    {ι : Type} [Fintype ι] (b : Module.Basis ι (ResidueField A) (CotangentSpace A))
    (x : ι → maximalIdeal A) (hx : ∀ i, jet A (x i) = b i)
    (p : A →+* ℂ) [IsLocalHom p] (w : ι → ℂ) :
    ∃ v : f.Tangent p, ∀ i, v (x i) = w i := by
  classical
  let σ := ResidueField.lift p
  have hp : p = σ.comp (residue A) := by ext; simp [σ]
  rw [hp]
  choose v hv using fun i => exists_of_jetDual f hs (b.coord i)
  refine ⟨∑ i, w i • map σ (v i), fun j => ?_⟩
  change ∀ i _, _ = (b.coord i) (jet A _) at hv
  simp [sum_apply,hv,hx,Finsupp.single_apply,apply_ite σ]

end RingHom.Tangent

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Topology

variable {M N : Type*} [TopologicalSpace M] [Plots M]
  [TopologicalSpace N] [Plots N] {m : M} {d d' n : ℕ}

public lemma HasDim.exists_section (hm : HasDim m d)
    {f : M → N} {p : N} (hp : HasDim p d') (he : f m = p) (hf : HolAt f m)
    (hs : Surjective (dHol f m)) :
    ∃ g, HolAt g p ∧ g p = m ∧ ∀ᶠ y in 𝓝 p, f (g y) = y := by
  subst p
  obtain ⟨e,hx,h0,h⟩ := hm.exists_split_chart hp hf hs
  have he : (f m, 0) = e m := Prod.ext (h m).symm h0.symm
  have ht := e.map_source hx
  rw [← he] at ht
  let r (y : N) := (y,(0 : Cn (d - d')))
  have hr : HolAt r (f m) := regAt_id.prodMk regAt_const
  change r (f m) ∈ _ at ht
  refine ⟨_, (e.symm.regAt ht).comp hr, ?_, ?_⟩
  · change r (f m) = e m at he
    rw [Function.comp_apply, he, e.left_inv hx]
  · filter_upwards [hr.continuousAt (e.open_target.mem_nhds ht)] with y hy
    rw [← h, Function.comp_apply, e.right_inv hy]

variable {A : Type*} [CommRing A] [IsLocalRing A]

lemma height_flag (g : A →+* HolOs (0 : Fin n → ℂ))
    (x : Fin n → A) (hx : ∀ i, g (x i) = holGerm 0 (fun z => z i)) :
    ↑n ≤ (maximalIdeal A).height := by
  let proj (k : ℕ) (z : Fin n → ℂ) (i : Fin n) : ℂ := if i.val < k then 0 else z i
  have pp (k) : proj k 0 = 0 := by ext; simp [proj]
  have ph (k) : HolAt (proj k) 0 := by
    refine RegAt.pi fun i => ?_
    by_cases h : i.val < k
    · simpa only [proj, ite_eq_left h] using (regAt_const (c := (0:ℂ)) (k := .hol)
        (x := (0 : Fin n → ℂ)))
    · simp only [ite_eq_right h]
      exact regAt_apply i
  let P k := HolOs.pull' _ (ph k) (pp k)
  let I (k : ℕ) := RingHom.ker ((P k).toRingHom.comp g)
  have hprime (k) : (I k).IsPrime := by unfold I; exact RingHom.ker_isPrime _
  have mem k a u (hu : HolAt u (0 : Fin n → ℂ)) (he : g a = holGerm 0 u) :
      a ∈ I k ↔ ∀ᶠ z in 𝓝 0, u (proj k z) = 0 := by
    change HolOs.pull' _ _ _ (g a) = 0 ↔ _
    rw [he, HolOs.pull'_holGerm _ _ _ hu, holGerm_eq_zero_iff]
    · rfl
    · exact ((pp k).symm ▸ hu).comp (ph k)
  have high (k) (hk : k ≤ n) : ↑k ≤ (I k).height := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      refine (add_le_add_left (ih (by omega)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime ?_)
      constructor
      · intro a
        rw [mem _ _ _ (g a).holAt_rep (g a).holGerm_rep.symm,
            mem _ _ _ (g a).holAt_rep (g a).holGerm_rep.symm]
        intro ha
        have ht := (ph (k+1)).continuousAt.tendsto
        rw [pp] at ht
        filter_upwards [ht.eventually ha] with z hz
        rwa [show proj k (proj (k+1) z) = proj (k+1) z by
          ext i; unfold proj; split_ifs <;> first | rfl | omega] at hz
      · intro hs
        let i : Fin n := ⟨k,hk⟩
        have he (m) := mem m _ _ (regAt_apply i) (hx i)
        have hnew := hs ((he (k+1)).mpr (.of_forall fun z => by simp [proj,i]))
        have hold : ∀ᶠ z : Fin n → ℂ in 𝓝 0, z i = 0 := by
          simpa [proj,i] using (he k).mp hnew
        have hevent : ∀ᶠ z : ℂ in 𝓝 0, z = 0 :=
          ((isOpenMap_eval i).nhds_le (0 : Fin n → ℂ)) hold
        obtain ⟨z,hz,hz'⟩ := ((hevent.filter_mono (show 𝓝[≠] (0:ℂ) ≤ _ from nhdsWithin_le_nhds)).and
          self_mem_nhdsWithin).exists
        exact hz' hz
  exact (high _ le_rfl).trans (Ideal.height_mono (le_maximalIdeal (hprime _).ne_top))

open HolRing

public lemma HasDim.height_of_spanning (hm : HasDim m d)
    (g : A →+* HolOs m) (x : Fin n → A)
    (hz : ∀ i, value (g (x i)) = 0)
    (hs : ∀ w : Fin n → ℂ, ∃ v : Tg m, ∀ i, v (g (x i)) = w i) :
    ↑n ≤ (maximalIdeal A).height := by
  let f (t : M) i := (g (x i)).rep t
  have hf : HolAt f m := RegAt.pi fun i => (g (x i)).holAt_rep
  have h0 : f m = 0 := funext fun i => (g (x i)).rep_self.trans (hz i)
  have hd : Surjective (dHol f m) := by
    rw [← surjective_derHol_iff]
    intro w
    obtain ⟨v,hv⟩ := hs w
    refine ⟨v,funext fun i => ?_⟩
    rw [derHol_apply hf, derHol_scalar]
    change v (holGerm m (g _).rep) = _
    rw [HolOs.holGerm_rep,hv]
  obtain ⟨s,hsi,e,he⟩ := hm.exists_section (hasDim_cdim _) h0 hf hd
  refine height_flag ((HolOs.pull' s hsi e).toRingHom.comp g) x (fun i => ?_)
  change HolOs.pull' _ _ _ (g (x i)) = _
  rw [← (g (x i)).holGerm_rep, HolOs.pull'_holGerm _ _ _ (g (x i)).holAt_rep]
  exact holGerm_congr (he.mono fun _ h => congrFun h i)

lemma regular_param {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (a : R →+* A) (ha : ((residue A).comp a).FormallySmooth)
    (p : A →+* ℂ) [IsLocalHom p]
    (hm : HasDim m d) (g : A →+* HolOs m)
    (hv : ∀ x, value (g x) = p x)
    (hs : ∀ v : a.Tangent p, ∃ u : Tg m, ∀ x, u (g x) = v x) :
    IsRegularLocalRing A := by
  rw [regular_iff]
  let b := Module.finBasis (ResidueField A) (CotangentSpace A)
  choose x hx using fun i => (maximalIdeal A).toCotangent_surjective (b i)
  refine (height_le_embeddingDim A).antisymm
    (hm.height_of_spanning g (fun i => (x i).val) (fun i => (hv _).trans ?_) (fun w => ?_))
  · by_contra h
    exact (x i).property ((isUnit_map_iff p _).mp (isUnit_iff_ne_zero.mpr h))
  · obtain ⟨v,hv'⟩ := RingHom.Tangent.eval_basis a ha b x hx p w
    obtain ⟨u,hu⟩ := hs v
    exact ⟨u, fun i => (hu _).trans (hv' i)⟩

open CategoryTheory AlgebraicGeometry

public theorem _root_.AlgebraicGeometry.Scheme.Hom.smoothAt_of_param
    {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [LocallyOfFiniteType π] {s : (Sp k).pt ℂ} {x : π.An s}
    (hm : HasDim m d) (f : M → π.An s) (hf : HolAt f m) (e : f m = x)
    (hs : Surjective (π.tgToTangent x ∘ dHol' f e)) :
    π.SmoothAt x.val.support := by
  have : CharZero k := ⟨fun i j h => by simpa using congrArg s.toRingHom h⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [Scheme.Hom.smoothAt_iff_regular]
  let g := HolOs.pull' f hf e
  refine regular_param (π.mapOs x.val.support) ?_ x.val.evalOs hm
    (g.toRingHom.comp ((π.anHolMap s).stalk x)) (fun a => (g.value_apply _).trans
      (π.value_anHolMap x a)) (fun v => ?_)
  · apply RingHom.FormallySmooth.of_comp (Sp.formallyEtale_ptOs _).formallyUnramified
    rw [RingHom.comp_assoc, ← Sp.toRingHom_pt_ptOs, π.res_comp_affine]
    exact .of_perfectField (π.fpAt _).essFiniteType_res
  · obtain ⟨u,rfl⟩ := hs v
    exact ⟨u,fun a => (dHol'_apply hf e u ((π.anHolMap s).stalk x a)).symm⟩

public theorem ParamSmooth.assemblyStep : ParamSmooth where
  smoothAt hm f hf e hs := Scheme.Hom.smoothAt_of_param _ hm f hf e hs

end OAI.NumberTheory.Transcendence.Analytic
