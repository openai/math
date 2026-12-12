module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Geometry
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Hurewicz
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.WeightOne.Basic

/-!
# H₁: base change and weight one

For Paper 5 (iterated integrals).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Betti Curves
open scoped ComplexConjugate TensorProduct

attribute [local irreducible] Form

variable (Y : Curve)

/-! ## Base change and Hurewicz -/

section

variable (R S : Type) [CommRing R] [CommRing S] {x : Y.C}

lemma kr_bijective : Function.Bijective (Y.kr R) :=
  evalH1_bijective R

lemma loop_eq_hur (p : πpath x x) : Y.loop R p = hur R p := by
  let P := fun g : Additive (FundamentalGroup Y.C x) →+ Y.H R =>
    ∀ {A : Type} [AddCommGroup A] [Module R A] (a : cohom A Y.C 1) q,
      (frame Y.C).evalH R (add_neg_cancel 1) a (g q) = character x a q
  have : P (Y.loopAdd R x) :=
    Classical.epsilon_spec (p := P) ⟨AddMonoidHom.mk'
      (fun (q : Additive (FundamentalGroup Y.C x)) => hur R q.toMul.toPath)
      (fun r s => (hur_trans R s.toMul.toPath r.toMul.toPath).trans (add_comm ..)),
      fun a q => evalH_hur R a q.toMul.toPath⟩
  refine homology1_ext R (fun _ _ _ a => ?_)
  rw [loop, this, evalH_hur]

variable {Y} in
lemma hMap_hur {X : Curve} (f : Y.X ⟶ X.X) (p : πpath x x) :
    hMap R f (hur R p) = hur R (p.map (f.an MixedTate.qfiber)) :=
  chainMap_hur ..

variable {R S} in
lemma hCoe_hur (σ : R →+* S) (p : πpath x x) :
    Y.hCoe σ (hur R p) = hur S p :=
  chainPost_hur ..

lemma hConj_hur (p : πpath x x) :
    Y.hConj (hur ℂ p) = hur ℂ p :=
  Y.hCoe_hur _ _

variable [Algebra R S]

lemma hBase_hur (p : πpath x x) :
    Y.hBase R S (hur R p) = hur S p :=
  Y.hCoe_hur (algebraMap R S) p

lemma isBaseChange_hBase : IsBaseChange S (Y.hBase R S) := by
  let L := (Y.hBase R S).liftBaseChange S
  have h (a : Y.H R) : L (1 ⊗ₜ a) = Y.hBase R S a := by
    simp [L, LinearMap.liftBaseChange_tmul]
  have hb := homology1_baseChange_bijective R S L (x := Classical.arbitrary Y.C)
    (fun p => (h _).trans (Y.hBase_hur _ _ p))
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective L hb) h

def hBaseEquiv : S ⊗[R] Y.H R ≃ₗ[S] Y.H S :=
  (Y.isBaseChange_hBase R S).equiv

@[simp]
lemma hBaseEquiv_tmul (s : S) (a : Y.H R) :
    Y.hBaseEquiv R S (s ⊗ₜ a) = s • Y.hBase R S a :=
  (Y.isBaseChange_hBase R S).equiv_tmul ..

lemma span_hBase : Submodule.span S (Set.range (Y.hBase R S)) = ⊤ := by
  refine top_unique ?_
  rw [← hur_span S (Classical.arbitrary Y.C)]
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  exact ⟨_, Y.hBase_hur _ _ p⟩

lemma hBase_injective [FaithfulSMul R S] [Module.Flat R (Y.H R)] :
    Function.Injective (Y.hBase R S) := by
  intro x y h
  apply Module.Flat.tensorProduct_mk_injective R (Y.H R) S
  apply (Y.hBaseEquiv R S).injective
  simp [h]

end

lemma hCoe_injective {R S : Type} [CommRing R] [CommRing S] [Module.Flat R (Y.H R)]
    (σ : R →+* S) (hσ : Function.Injective σ) :
    Function.Injective (Y.hCoe σ) := by
  let := σ.toAlgebra
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hσ
  exact Y.hBase_injective R S

def baseBasis {I : Type*} {R : Type} [CommRing R]
    (S : Type) [CommRing S] [Algebra R S] (b : Module.Basis I R (Y.H R)) :
    Module.Basis I S (Y.H S) :=
  (b.baseChange S).map (Y.hBaseEquiv R S)

@[simp]
lemma baseBasis_apply {I : Type*} {R : Type} [CommRing R]
    (S : Type) [CommRing S] [Algebra R S] (b : Module.Basis I R (Y.H R)) (i : I) :
    Y.baseBasis S b i = Y.hBase R S (b i) := by simp [baseBasis]

lemma span_hRat : Submodule.span ℂ (Y.hRat : Set (Y.H ℂ)) = ⊤ :=
  Y.span_hBase ℚ ℂ

lemma hConj_rat {x : Y.H ℂ} (hx : x ∈ Y.hRat) : Y.hConj x = x := by
  rcases hx with ⟨x, rfl⟩
  exact Y.hConj_hBase_rat x

lemma per_injective_of_real [Hodge] (x : Y.H ℂ)
    (hr : Y.hConj x = x) (h : ∀ a, Y.per ℂ a x = 0) : x = 0 := by
  refine Y.anti_not_real ((Y.mem_antiSpace _).mpr (fun t ht => ?_)) hr
  induction ht using Submodule.span_induction with
  | mem t ht => obtain ⟨a, rfl⟩ := ht; exact h a
  | zero => rfl
  | add => simp_all only [LinearMap.add_apply, add_zero]
  | smul => simp_all only [LinearMap.smul_apply, smul_zero]

lemma per_ext_real [Hodge] (x y : Y.H ℝ)
    (h : ∀ a, Y.per ℝ a x = Y.per ℝ a y) : x = y := by
  apply sub_eq_zero.mp
  apply Y.hBase_injective ℝ ℂ
  rw [map_zero]
  refine Y.per_injective_of_real _ (Y.hConj_hBase_real _) (fun a => ?_)
  rw [per_hBase, map_sub, h, sub_self]

/-! ## Weight one -/

abbrev weightOne : WeightOne (Y.H ℂ) :=
  ⟨Y.sf ℂ, Y.hRat, Y.hConj, Y.hAnti⟩

section
variable [Hodge]

lemma holo_isotropic {x y : Y.H ℂ} (hx : x ∈ Y.holoSpace) (hy : y ∈ Y.holoSpace) :
    (Y.sf ℂ).prod x y = 0 := by
  apply (starRingEnd ℂ).injective
  rw [map_zero, ← sf_prod_hConj]
  exact Y.anti_isotropic hx hy

lemma prod_hAnti (x y : Y.H ℂ) :
    (Y.sf ℂ).prod (Y.hAnti x) y = (Y.sf ℂ).prod x (y - Y.hAnti y) := by
  have hh := Y.holo_isotropic (Y.sub_hAnti_mem x) (Y.sub_hAnti_mem y)
  rw [map_sub (Y.sf ℂ).prod, LinearMap.sub_apply, sub_eq_zero] at hh
  rw [hh, map_sub, Y.anti_isotropic (Y.hAnti_mem x) (Y.hAnti_mem y), sub_zero]

instance : Y.weightOne.Good where
  sf_good := Y.good_sf ℂ
  zero_rat := Y.hRat.zero_mem
  add_rat := Y.hRat.add_mem
  smul_rat r x hx := by
    rw [Rat.cast_smul_eq_qsmul]
    exact Y.hRat.smul_mem _ hx
  span_rat := Y.span_hRat
  prod_rat := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, Y.sf_prod_hBase _ _⟩
  conj_rat := Y.hConj_rat
  anti_idem := Y.hAnti_hAnti
  anti_conj := Y.hAnti_hConj
  prod_anti := Y.prod_hAnti
  pos x hx e := Y.anti_positive ((Y.hAnti_eq_self x).mp e) hx

lemma hol_iff (t : Module.Dual ℂ (Y.H ℂ)) :
    Y.weightOne.Hol t ↔ t ∈ Y.realHol :=
  (Y.mem_realHol_iff t).symm

lemma hol_per (a : Y.Form) : Y.weightOne.Hol (Y.per ℂ a) :=
  (Y.hol_iff _).mpr (Y.per_mem_realHol a)

end

lemma admissible_iff_general (a : Y.Form) :
    Y.Admissible a ↔ Y.weightOne.General (Y.per ℂ a) := by
  constructor
  · rintro h _ ⟨x, rfl⟩ e
    rw [per_hBase] at e
    rw [show x = 0 from h (by rw [e, map_zero]), map_zero]
  · intro h x y e
    apply sub_eq_zero.mp
    apply Y.hBase_injective ℚ ℂ
    rw [map_zero]
    refine h _ ⟨_, rfl⟩ ?_
    rw [per_hBase, map_sub, e, sub_self]

variable {X Y Z : Curve}

lemma Admissible.general {a : Y.Form} (ha : Y.Admissible a) :
    Y.weightOne.General (Y.per ℂ a) :=
  (Y.admissible_iff_general a).mp ha

/-! ## Transfer -/

def transfer (k : Type) [Field k] (f : X.X ⟶ Y.X) : Y.H k →ₗ[k] X.H k :=
  (X.sf k).sharp.comp ((hMap k f).dualMap.comp (Y.sf k).flat)

section

variable [PD] {k : Type} [Field k]

lemma transfer_sharp (f : X.X ⟶ Y.X) (t : Module.Dual k (Y.H k)) :
    transfer k f ((Y.sf k).sharp t) = (X.sf k).sharp (t.comp (hMap k f)) := by
  rw [transfer, LinearMap.comp_apply, LinearMap.comp_apply, SurfaceForm.flat_sharp]
  rfl

lemma prod_transfer (f : X.X ⟶ Y.X) (x : X.H k) (y : Y.H k) :
    (X.sf k).prod x (transfer k f y) = (Y.sf k).prod (hMap k f x) y := by
  rw [transfer, LinearMap.comp_apply, SurfaceForm.prod_sharp]
  rfl

@[simp] lemma transfer_id (x : Y.H k) :
    transfer k (𝟙 Y.X) x = x := by
  apply (Y.sf k).ext; intro; rw [prod_transfer, hMap_id]

lemma transfer_comp (f : X.X ⟶ Y.X) (g : Y.X ⟶ Z.X) (z : Z.H k) :
    transfer k (f ≫ g) z = transfer k f (transfer k g z) := by
  apply (X.sf k).ext; intro; rw [prod_transfer, hMap_comp, prod_transfer, prod_transfer]

lemma transfer_hBase {k' : Type} [Field k'] [Algebra k k']
    (f : X.X ⟶ Y.X) (y : Y.H k) :
    transfer k' f (Y.hBase k k' y) = X.hBase k k' (transfer k f y) := by
  apply (X.sf k').flat_injective
  refine (X.isBaseChange_hBase k k').algHom_ext _ _ (fun x => ?_)
  rw [SurfaceForm.flat_apply, SurfaceForm.flat_apply, sf_prod_hBase, prod_transfer, prod_transfer, hMap_hBase, sf_prod_hBase]

end

variable [Geometry]

lemma hMap_transfer {k : Type} [Field k] (f : X.X ⟶ Y.X) (y : Y.H k) :
    hMap k f (transfer k f y) = (degree f.pt : k) • y := by
  rw [← (Y.sf k).sharp_flat y, transfer_sharp, sharp_hMap]

variable {f : X.X ⟶ Y.X}

def Nonconstant.wMap (hf : Nonconstant f) : WMap Y.weightOne X.weightOne where
  embed := transfer ℂ f
  back := hMap ℂ f
  back_rat := (hMap_duo f).B
  back_anti := hMap_hAnti f
  adjoint := prod_transfer f
  factor := degree f.pt
  factor_pos := by rw [Complex.natCast_re]; exact_mod_cast hf.branched.degree_pos
  factor_real := Complex.natCast_im _
  back_embed := hMap_transfer f

lemma Nonconstant.wMap_back (hf : Nonconstant f) : hf.wMap.back = hMap ℂ f := rfl
lemma Nonconstant.wMap_embed (hf : Nonconstant f) : hf.wMap.embed = transfer ℂ f := rfl
lemma Nonconstant.wMap_factor (hf : Nonconstant f) : hf.wMap.factor = degree f.pt := rfl

lemma Nonconstant.push_per (hf : Nonconstant f) (a : Y.Form) :
    hf.wMap.push (Y.per ℂ a) = X.per ℂ (formPull f a) :=
  LinearMap.ext (per_hMap f a)

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
