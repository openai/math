module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Points
public import OAI.NumberTheory.Transcendence.Modularity.CNL.StrictTensor

/-!
# Completed tensor products of CNL objects

Here expressed by the binary coproduct property. We construct them if one
factor is strict. If also the other factor is module finite, then ordinary
tensor product suffices. We deduce specialization properties and a dimension
bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing MvPowerSeries
open Algebra.TensorProduct
open scoped TensorProduct MvPowerSeries.WithPiTopology

variable {O : Type} [CommRing O] {R S T : CNL O}

structure Binary (f : R →ₐ[O] T) (g : S →ₐ[O] T) : Prop where
  lift (B : CNL O) (a : R →ₐ[O] B) (b : S →ₐ[O] B) :
    ∃ c : T →ₐ[O] B, c.comp f = a ∧ c.comp g = b
  ext (B : CNL O) (c c' : T →ₐ[O] B) :
    c.comp f = c'.comp f → c.comp g = c'.comp g → c = c'

namespace Binary

variable {f : R →ₐ[O] T} {g : S →ₐ[O] T}

lemma map_ne_top (f : R →ₐ[O] T) {I : Ideal R} (hi : I ≠ ⊤) : I.map f ≠ ⊤ :=
  ne_top_of_le_ne_top (show maximalIdeal T ≠ ⊤ from Ideal.IsPrime.ne_top') <|
    Ideal.map_le_iff_le_comap.mpr fun _ hx => CNL.map_mem f (le_maximalIdeal hi hx)

/-- Specialize the left factor to a quotient. -/
lemma specialize {R' : CNL O} (h : Binary f g) (k : R →ₐ[O] R') (hk : Surjective k) (I : Ideal R)
    (he : RingHom.ker k = I) (hi : I.map f ≠ ⊤) :
    let B := T.quotient _ hi
    let q : T →ₐ[O] B := Ideal.Quotient.mkₐ O _
    ∃ f' : R' →ₐ[O] B, f'.comp k = q.comp f ∧ Binary f' (q.comp g) := by
  subst I
  intro B q
  have hq : Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨f',hf'⟩ : ∃ f', AlgHom.comp f' k = q.comp f :=
    ⟨_, k.liftOfSurjective_comp hk (q.comp f) fun _ hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f hx)⟩
  refine ⟨f', hf', ?_, ?_⟩
  · intro A a b
    obtain ⟨c,hc,hc'⟩ := h.lift A (a.comp k) b
    have le : (RingHom.ker k).map f ≤ RingHom.ker c := by
      refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
      change (c.comp f) x = 0
      rw [hc, AlgHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
    refine ⟨Ideal.Quotient.liftₐ _ c (fun _ hx => le hx), (AlgHom.cancel_right hk).mp ?_, hc'⟩
    rw [AlgHom.comp_assoc, hf']
    exact hc
  · intro A c c' e z
    refine (AlgHom.cancel_right hq).mp (h.ext A _ _ ?_ z)
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, ← hf', ← AlgHom.comp_assoc, e, AlgHom.comp_assoc]

lemma compare {T' : CNL O} {f' : R →ₐ[O] T'} {g' : S →ₐ[O] T'}
    (h : Binary f g) (h' : Binary f' g') :
    ∃ e : T ≃ₐ[O] T', e.toAlgHom.comp f = f' ∧ e.toAlgHom.comp g = g' := by
  obtain ⟨c,hc,hc'⟩ := h.lift T' f' g'
  obtain ⟨a,ha,ha'⟩ := h'.lift T f g
  refine ⟨AlgEquiv.ofAlgHom c a (h'.ext T' _ _ ?_ ?_) (h.ext T _ _ ?_ ?_), hc,hc'⟩
  all_goals rw [AlgHom.comp_assoc, AlgHom.id_comp]
  · rw [ha,hc]
  · rw [ha',hc']
  · rw [hc,ha]
  · rw [hc',ha']

lemma assoc {U V A : CNL O} {a : U →ₐ[O] V} {b : T →ₐ[O] V}
    {p : U →ₐ[O] A} {q : R →ₐ[O] A}
    (h : Binary f g) (hab : Binary a b) (hpq : Binary p q) :
    ∃ c : A →ₐ[O] V, Binary c (b.comp g) := by
  obtain ⟨c,cp,cq⟩ := hpq.lift V a (b.comp f)
  refine ⟨c, ?_, ?_⟩
  · intro B u v
    obtain ⟨t,tf,tg⟩ := h.lift B (u.comp q) v
    obtain ⟨s,sa,sb⟩ := hab.lift B (u.comp p) t
    refine ⟨s, hpq.ext B _ _ ?_ ?_, ?_⟩
    · rw [AlgHom.comp_assoc,cp,sa]
    · rw [AlgHom.comp_assoc,cq,← AlgHom.comp_assoc,sb,tf]
    · rw [← AlgHom.comp_assoc,sb,tg]
  · intro B s t hc hg
    refine hab.ext B s t ?_ (h.ext B _ _ ?_ hg)
    · rw [← cp, ← AlgHom.comp_assoc,hc,AlgHom.comp_assoc]
    · rw [AlgHom.comp_assoc,AlgHom.comp_assoc,← cq,← AlgHom.comp_assoc,hc,AlgHom.comp_assoc]

variable [IsLocalRing O] [IsNoetherianRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

lemma ps (σ : Type) [Finite σ] (S : CNL O) :
    ∃ (f : (base O).ps σ →ₐ[O] S.ps σ) (g : S →ₐ[O] S.ps σ), Binary f g := by
  let g := IsScalarTower.toAlgHom O S (MvPowerSeries σ S)
  obtain ⟨f,-,hf⟩ := exists_evalPS (Algebra.ofId O (MvPowerSeries σ S)) X (fun i => X_mem i)
  refine ⟨f,g,?_,?_⟩
  · intro B a b
    obtain ⟨c,hc,hx⟩ := exists_evalPS b (fun i => a (X i)) (fun i => CNL.map_mem a (X_mem i))
    refine ⟨c,ps_ext _ _ ?_ ?_,AlgHom.ext hc⟩
    · intro r
      rw [← algebraMap_ps_apply,AlgHom.commutes,AlgHom.commutes]
    · intro i
      rw [AlgHom.comp_apply,hf,hx]
  · intro B c c' e e'
    refine ps_ext _ _ (fun x => DFunLike.congr_fun e' x) ?_
    intro i
    rw [← hf]
    exact DFunLike.congr_fun e (X i)

lemma exists_binary (h : R.Strict) (S : CNL O) :
    ∃ (T : CNL O) (f : R →ₐ[O] T) (g : S →ₐ[O] T), Binary f g ∧ (S.Strict → T.Strict) := by
  obtain ⟨n,k,hk⟩ := h.presentation
  obtain ⟨f,g,hh⟩ := ps (Fin n) S
  obtain ⟨a,-,ha⟩ := hh.specialize k hk _ rfl (map_ne_top f (RingHom.ker_ne_top _))
  exact ⟨_,a,_,ha,fun hs => (hs.ps _).quotient _ _⟩

attribute [local instance] rightAlgebra

/-- With the left factor finite and the right one strict, the ordinary tensor product. -/
abbrev tensor (R : CNL O) [Module.Finite O R] (h : S.Strict) : CNL O :=
  let A := R ⊗[O] S
  let e : (S ⊗[O] R) ≃ₐ[S] A :=
    { Algebra.TensorProduct.comm O S R with commutes' := fun _ => rfl }
  letI := Module.Finite.equiv e.toLinearEquiv
  letI := moduleTopology S A
  letI := IsModuleTopology.isTopologicalRing S A
  letI := (finite_module_ch S A).1
  letI := (finite_module_ch S A).2
  letI := IsNoetherianRing.of_finite S A
  letI := h.tensor_local R
  of O A

lemma tensor_bin (R : CNL O) [Module.Finite O R] (h : S.Strict) :
    Binary (T := tensor R h) (R := R) (S := S) includeLeft includeRight := by
  constructor
  · intro B a b
    exact ⟨Algebra.TensorProduct.lift a b (fun _ _ => .all _ _), by ext; simp, by ext; simp⟩
  · intro B c c' e e'
    exact Algebra.TensorProduct.ext e e'

lemma specialize_tensor (h : Binary f g) (hs : S.Strict) (I : Ideal R) (hi : I ≠ ⊤)
    [Module.Finite O (R ⧸ I)] :
    ∃ e : (T ⧸ I.map f) ≃ₐ[O] (R ⧸ I) ⊗[O] S, ∀ x : R,
      e (Ideal.Quotient.mk _ (f x)) = algebraMap (R ⧸ I) _ (Ideal.Quotient.mk _ x) := by
  let A := R.quotient I hi
  have : Module.Finite O A := inferInstanceAs (Module.Finite O (R ⧸ I))
  let k : R →ₐ[O] A := Ideal.Quotient.mkₐ O I
  obtain ⟨a,ha,bin⟩ := h.specialize k (Ideal.Quotient.mkₐ_surjective _ _) I
    (show RingHom.ker (Ideal.Quotient.mk I) = I from Ideal.mk_ker) (map_ne_top f hi)
  obtain ⟨e,he,-⟩ := bin.compare (tensor_bin A hs)
  refine ⟨e,fun x => ?_⟩
  rw [show Ideal.Quotient.mk _ (f x) = a (k x) from DFunLike.congr_fun ha.symm x]
  exact DFunLike.congr_fun he (k x)

-- As for Geo's height_map_eq_add, retaining one inequality.
lemma dim_le_fiber (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing B] [IsNoetherianRing B]
    [IsLocalHom (algebraMap A B)] :
    ringKrullDim B ≤ ringKrullDim A + ringKrullDim (B ⧸ fiberIdeal A B) := by
  have : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(maximalIdeal_comap (algebraMap A B)).symm⟩
  let q := Ideal.Quotient.mk (fiberIdeal A B)
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  simp only [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_add, WithBot.coe_le_coe]
  refine (Ideal.height_le_height_add_of_liesOver (maximalIdeal A) (maximalIdeal B)).trans
    (add_le_add_right ?_ _)
  change ((maximalIdeal B).map q).height ≤ _
  rw [← maximalIdeal_comap q, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]

lemma dimension (h : Binary f g) (hs : S.Strict) :
    ringKrullDim T ≤ ringKrullDim R + ringKrullDim (S ⧸ fiberIdeal O S) := by
  let := f.toRingHom.toAlgebra
  have := isLocalHom (algebraMap R T)
  refine (dim_le_fiber R T).trans (add_le_add_right ?_ _)
  let k := R ⧸ maximalIdeal R
  have : Module.Finite O k := .of_finite
  obtain ⟨e,-⟩ := h.specialize_tensor hs (maximalIdeal R) Ideal.IsPrime.ne_top'
  change ringKrullDim (T ⧸ (maximalIdeal R).map f) ≤ _
  rw [e.toRingEquiv.ringKrullDim, (Algebra.TensorProduct.comm O k S).toRingEquiv.ringKrullDim]
  let A := S ⊗[O] k
  have le : fiberIdeal O S ≤ RingHom.ker (algebraMap S A) := by
    rw [fiberIdeal, Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← IsScalarTower.algebraMap_eq]
    intro x hx
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply O k,
      IsScalarTower.algebraMap_apply O R k, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (CNL.map_mem _ hx), map_zero]
  exact dim_le_of_integral (Ideal.Quotient.lift _ (algebraMap S A) (fun _ hx => le hx))
    (RingHom.IsIntegral.tower_top (Ideal.Quotient.mk _) _ Algebra.IsIntegral.isIntegral)

/-- Flatness on finite specializations gives pairwise meets. -/
lemma inf_specialize [Module.Flat O S] (h : Binary f g) (hs : S.Strict)
    (I J : Ideal R) (hi : I ≠ ⊤) [Module.Finite O (R ⧸ I)] [Module.Finite O (R ⧸ J)] :
    Module.Finite O (R ⧸ (I ⊓ J)) ∧ I.map f ⊓ J.map f ≤ (I ⊓ J).map f := by
  let K := I ⊓ J
  let u (L : Ideal R) (hle : K ≤ L) := Ideal.Quotient.factorₐ O hle
  let i := (u I inf_le_left).prod (u J inf_le_right)
  have inj : Injective i := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ⟨Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hx),
       Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hx)⟩
  have fin := Module.Finite.of_injective i.toLinearMap inj
  obtain ⟨e,he⟩ := h.specialize_tensor hs K (ne_top_of_le_ne_top hi inf_le_left)
  let m := e.toAlgHom.comp (Ideal.Quotient.mkₐ O _)
  let p (L : Ideal R) (hle : K ≤ L) := Algebra.TensorProduct.map (u L hle) (AlgHom.id O S)
  have ker (L : Ideal R) (hle : K ≤ L) : L.map f ≤ RingHom.ker ((p L hle).comp m) := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    change p L hle (e (Ideal.Quotient.mk _ (f x))) = 0
    rw [he]
    change Ideal.Quotient.mk L x ⊗ₜ[O] (1 : S) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
  let P := (p I inf_le_left).prod (p J inf_le_right)
  have pinj : Injective P := by
    let E := TensorProduct.prodLeft O O (R ⧸ I) (R ⧸ J) S
    have eq (z) : P z = E ((i.toLinearMap.rTensor S) z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ h h' => rw [map_add,h,h',map_add,map_add]
      | tmul a b => rfl
    simp_rw [Injective, eq, E.injective.eq_iff]
    exact Module.Flat.rTensor_preserves_injective_linearMap _ inj
  refine ⟨fin,fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff _ e.injective).mp ?_)⟩
  exact (map_eq_zero_iff _ pinj).mp
    (show P (m x) = 0 from Prod.ext (ker _ inf_le_left hx.1) (ker _ inf_le_right hx.2))

/-- Nonvanishing can be protected on an open subset of finite points. -/
lemma protect [Module.Flat O S] (h : Binary f g) (hs : S.Strict) {x : T} (hx : x ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ (I : Ideal R) [Module.Finite O (R ⧸ I)],
      a ∉ I → x ∉ I.map f := by
  by_contra! bad
  let U := { I : Ideal R // I ≠ ⊤ ∧ Module.Finite O (R ⧸ I) ∧ x ∈ I.map f }
  have sep (a : R) (ha : a ≠ 0) : ∃ I : U, a ∉ I.val := by
    obtain ⟨I,fin,hn,hx⟩ := bad a ha
    exact ⟨⟨I,fun e => hn (e.symm ▸ Submodule.mem_top),fin,hx⟩,hn⟩
  have : Nonempty U := ⟨(sep 1 one_ne_zero).choose⟩
  have dir : Directed (· ⊇ ·) (fun I : U => (↑I.val : Set R)) := by
    rintro ⟨I,hi,_,h1⟩ ⟨J,-,_,h2⟩
    obtain ⟨fin,le⟩ := h.inf_specialize hs I J hi
    exact ⟨⟨I ⊓ J, ne_top_of_le_ne_top hi inf_le_left,fin,le ⟨h1,h2⟩⟩,
      fun _ ha => ha.1, fun _ ha => ha.2⟩
  apply hx
  change x ∈ (⊥ : Ideal T)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal T) Ideal.IsPrime.ne_top',
    Submodule.mem_iInf]
  intro n
  obtain ⟨I,hi⟩ := directed_le_of_iInter_subset dir (fun _ => inferInstance)
    (isOpen_maximalIdeal_pow R n) (by
      intro a ha
      have : a = 0 := not_not.mp fun hn => by
        obtain ⟨J,hj⟩ := sep a hn
        exact hj (Set.mem_iInter.mp ha J)
      simp [this])
  have le : I.val.map f ≤ maximalIdeal T ^ n :=
    Ideal.map_le_iff_le_comap.mpr fun _ ha => map_mem_pow f (hi ha)
  exact le I.property.2.2

end Binary

end OAI.NumberTheory.Transcendence.Modularity.CNL
