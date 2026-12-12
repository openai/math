module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TransferCriterion
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalSections

/-!
# Function field lemmas for the geometric transfer step

## Subalgebras of a function field with étale coordinates

We need to work with finitely many charts, so although both the input SNC
coordinates and the output tensor condition can be given stalkwise, we pass via
charts persisting on an open neighborhood. This file supplies the requisite
formal étaleness and fraction field conditions on a small affine.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.ChartTransfer

open WittTransfer

section Affine

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Sp k) {U : X.Opens}

private def scalar (U : X.Opens) : k →+* Γ(X, U) :=
  (π.appLE ⊤ U (fun _ _ => trivial)).hom.comp Sp.global.toRingHom

variable (U) [Nonempty U]

private def toFn : Γ(X, U) →+* X.Fn :=
  (X.germToFunctionField U).hom

variable {U}

private lemma toFn_germ (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    X.toFn x (X.germOs U x hx s) = toFn U s :=
  X.algebraMap_germ_eq_germToFunctionField hx s

private lemma scalar_toFn (a : k) :
    toFn U (scalar π U a) = π.spFn a := by
  obtain ⟨x, hx⟩ := Classical.choice ‹Nonempty U›
  rw [← toFn_germ x hx, ← π.toFn_spOs x, Scheme.Hom.spOs_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
  erw [Scheme.Hom.mapOs_germOs]
  congr 1
  exact X.germOs_res (homOfLE (show U ≤ π ⁻¹ᵁ ⊤ from fun _ _ => trivial)) _ hx _

/-- Transport a formal chart to the actual range subalgebra in the fraction field. -/
private lemma chart_image {A K I : Type} [CommRing A] [Field K] [Algebra k K] [Algebra A K]
    [IsFractionRing A K] (c : k →+* A) (hc : ∀ a, algebraMap A K (c a) = algebraMap k K a)
    (z : I → A) (hz : c.FormalChart z) :
    ∃ (R : Subalgebra k K) (hm : ∀ i, algebraMap A K (z i) ∈ R),
      R.toSubring = (algebraMap A K).range ∧
      IsFractionRing R K ∧
      (algebraMap k R).FormalChart
        (fun i => (⟨algebraMap A K (z i), hm i⟩ : R)) := by
  let R : Subalgebra k K := {
    (algebraMap A K).range with
    algebraMap_mem' := fun a => ⟨_, hc a⟩ }
  let e : A ≃+* R := RingEquiv.ofBijective (algebraMap A K).rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective A K (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  refine ⟨R, fun i => ⟨_, rfl⟩, rfl, ?_, ?_⟩
  · apply IsFractionRing.of_ringEquiv_left e.symm
    intro x
    exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
  · have h : e.toRingHom.comp c = algebraMap k R :=
      RingHom.ext fun a => Subtype.ext (hc a)
    rw [← h]
    exact hz.postcomp (g := e.toRingHom) (.of_bijective e.bijective)

private lemma range_eventually {x : X} (s : Set X.Fn) (hs : s.Finite)
    (hsx : s ⊆ X.fnLocal x) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ (V : X.Opens) [Nonempty V],
      x ∈ V → V ≤ W → s ⊆ (toFn V).range := by
  have := hs.fintype
  have h (a : s) : ∃ t : X.Raw, X.RegAt x t ∧ X.toFn x (t x) = a := by
    obtain ⟨f, hf⟩ := hsx a.2
    obtain ⟨t, ht, he⟩ := X.exists_regAt f
    exact ⟨t, ht, he.symm ▸ hf⟩
  choose t hreg he using h
  obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.mp (eventually_all.mpr (fun a => (hreg a).eventually))
  refine ⟨⟨W, ho⟩, hx, fun V _ hxV hv a ha => ?_⟩
  have hv' : X.RegOn V (t ⟨a, ha⟩) := fun _ hy => hW (hv hy) _
  exact ⟨hv'.sectionOf, by rw [← toFn_germ x hxV, hv'.germOs_sectionOf, he]⟩

/-- Spread a stalkwise chart into an étale coordinate algebra near x, containing
prescribed rational functions regular at x. -/
lemma chart_affine {x : X} {I : Type} [Finite I] {t : I → X.Os x}
    (ht : π.Chart x t) (z : I → X.Fn) (hz : ∀ i, X.toFn x (t i) = z i)
    (s : Set X.Fn) (hs : s.Finite) (hsx : s ⊆ X.fnLocal x) :
    letI := π.spFn.toAlgebra
    ∃ (R : Subalgebra k X.Fn) (hm : ∀ i, z i ∈ R),
      s ⊆ R ∧ IsFractionRing R X.Fn ∧
      (algebraMap k R).FormalChart (fun i => (⟨z i, hm i⟩ : R)) ∧
      ∀ᶠ y in 𝓝 x, R.toSubring ≤ X.fnLocal y := by
  let := π.spFn.toAlgebra
  obtain ⟨W, hx, hW⟩ := range_eventually s hs hsx
  obtain ⟨V, hxV, _, u, hV, ha, he, -, hc⟩ := ht.exists_affine (isAffineOpen_top _) trivial hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have ez : z = fun i => toFn V (u i) :=
    funext fun i => by rw [← toFn_germ x hxV, he, hz]
  subst z
  let := (toFn V).toAlgebra
  have : IsFractionRing Γ(X, V) X.Fn := functionField_isFractionRing_of_isAffineOpen X V ha
  have hu : (scalar π V).FormalChart u :=
    hc.precomp (.of_bijective Sp.global.bijective)
  obtain ⟨R, hm, e, hf, hc⟩ := chart_image (K := X.Fn) _ (scalar_toFn π) u hu
  refine ⟨R, hm, ?_, hf, hc, ?_⟩
  · change s ⊆ R.toSubring
    rw [e]
    exact hW V hxV hV
  · rw [e]
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    rintro _ ⟨a, rfl⟩
    exact ⟨_, toFn_germ y hy a⟩

end Affine

/-! ## Generic partial evaluation maps

Given any map `Y → X`, not necessarily dominant, there is a partial
evaluation map on function fields, defined on the local ring at
the image of the generic point.
-/

section Eval

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

local notation "η" => genericPoint Y

def evalOs (f : Y ⟶ X) : X.Os (f η) →+* Y.Fn := f.mapOs η

/-- Agreement of a partial specialization with the stalk map on its domain. -/
def IsEval (f : Y ⟶ X) (g : X.Fn → Y.Fn) : Prop :=
  ∀ a, g (X.toFn (f η) a) = evalOs f a

variable {f : Y ⟶ X} {g : X.Fn → Y.Fn}

lemma IsEval.one (h : IsEval f g) : g 1 = 1 :=
  by simpa using h 1

lemma IsEval.mul (h : IsEval f g) {a b : X.Fn}
    (ha : a ∈ X.fnLocal (f η)) (hb : b ∈ X.fnLocal (f η)) :
    g (a*b) = g a * g b := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [← map_mul, h, h, h, map_mul]

lemma IsEval.pow (h : IsEval f g) {a : X.Fn}
    (ha : a ∈ X.fnLocal (f η)) (n : ℕ) : g (a^n) = g a ^ n := by
  obtain ⟨a, rfl⟩ := ha
  rw [← map_pow, h, h, map_pow]

lemma IsEval.ne_zero (h : IsEval f g) {a : X.Fn}
    (ha : a ∈ X.fnLocal (f η)) (hb : a⁻¹ ∈ X.fnLocal (f η)) (hne : a ≠ 0) :
    g a ≠ 0 :=
  left_ne_zero_of_mul (by rw [← h.mul ha hb, mul_inv_cancel₀ hne, h.one]; exact one_ne_zero)

omit [IsIntegral X] in
lemma at_image_generic (f : Y ⟶ X) (y : Y) {P : X → Prop}
    (h : ∀ᶠ x in 𝓝 (f y), P x) : P (f η) :=
  (h.filter_mono (((genericPoint_spec Y).specializes (show y ∈ Set.univ from trivial)).map
    f.continuous)).self_of_nhds

lemma IsEval.raw (h : IsEval f g) (y : Y) {s : X.Raw} (hs : X.RegAt (f y) s) :
    g (X.atGen s) = Y.atGen (f.rawMap s) := by
  rw [← (at_image_generic f y hs.eventually).toFn]
  exact h _

private lemma eval_extend {F G S : Type} [Field F] [Field G] [CommRing S]
    [Algebra k F] [Algebra k G] (c : k →+* S) (i : S →+* F) (j : S →+* G)
    (hi : Function.Injective i) (fi : ∀ a, i (c a) = algebraMap k F a)
    (gj : ∀ a, j (c a) = algebraMap k G a) :
    ∃ v : Eval k F G, v.R.toSubring = i.range ∧ ∀ a, v.g (i a) = j a := by
  classical
  let := c.toAlgebra
  let t : S →ₐ[k] F := ⟨i, fi⟩
  let e := AlgEquiv.ofInjective t hi
  let p := (⟨j, gj⟩ : S →ₐ[k] G).comp e.symm.toAlgHom
  let g (a : F) := if h : a ∈ t.range then p ⟨a, h⟩ else 0
  have hg (x : t.range) : g x = p x := dite_eq_left x.2
  exact ⟨⟨t.range, p, g, hg⟩, rfl, fun a => (hg (e a)).trans
    (congrArg j (e.symm_apply_apply a))⟩

lemma exists_eval (π : X ⟶ Sp k) (f : Y ⟶ X) :
    letI := π.spFn.toAlgebra
    letI := (f ≫ π).spFn.toAlgebra
    ∃ v : Eval k X.Fn Y.Fn, v.R.toSubring = X.fnLocal (f η) ∧ IsEval f v.g := by
  let := π.spFn.toAlgebra
  let := (f ≫ π).spFn.toAlgebra
  exact eval_extend _ _ _ (X.toFn_injective _) (π.toFn_spOs _)
    (fun a => congrArg Y.atGen (f.comp_spCoord π a).symm)

end Eval

/-! ## Field-level transfer lemmas -/

section Field

variable {k F G I A J : Type} [Field k] [Field F] [Field G]
    [Algebra k F] [Algebra k G] [Fintype I] [DecidableEq I]

open MvPolynomial

/-- In dimension zero, simple scalar tensors suffice. -/
lemma transfer_empty [IsEmpty I] (Z : TargetData k F I A) : Transfer Z := by
  classical
  refine ⟨∅, fun L _ => ⟨∅, 1, ?_⟩⟩
  intro G J B _ _ _ _ _ _ v _ _ b c m
  refine ⟨{1}, fun T => ⟨T, le_rfl, Unit, inferInstance, 1, one_ne_zero, by simp, fun i d => ?_⟩⟩
  rw [map_one, MvPolynomial.coeff, coeff_one, TargetData.jac, Matrix.det_isEmpty]
  have h : v.g 1 = 1 := (v.agree 1).trans (map_one _)
  rw [h, one_pow, one_mul]
  split_ifs
  · exact Submodule.smul_mem _ (⟨_, pow_mem (m i).r_mem T⟩ : (c i).R)
      (Submodule.subset_span (by simp))
  · rw [mul_zero]
    exact zero_mem _

private lemma clears_span (R : Subalgebra k G) (S : Subring G) (h : R.toSubring ≤ S)
    (s : Set G) (u : G) (hu : ∀ a ∈ s, u * a ∈ S)
    {a : G} (ha : a ∈ Submodule.span R s) : u * a ∈ S := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact hu _ ha
  | zero => rw [mul_zero]; exact S.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
  | smul r a _ ha =>
    change u * ((r : G) * a) ∈ S
    rw [mul_left_comm]
    exact S.mul_mem (h r.2) ha

/-- Accounting for the fixed loss module and the prescribed budget.
Here `h` represents the change of frames coefficient of a big bundle.
`h ^ T * t` can be chosen to clear any fixed loss module (`ht`);
`q` represents the chart budget from `Supply`. -/
lemma coeff_budget (R : Subalgebra k G) (S : Subring G) (hR : R.toSubring ≤ S)
    (s : Set G) (T : ℕ) (h p t q : G)
    (hh : h ≠ 0) (hq : q ≠ 0) (hp : (h^2)⁻¹ * (p / q) ∈ S)
    (ht : ∀ a ∈ s, h^T * (t * a) ∈ S)
    (f : MvPolynomial J G →ₐ[G] MvPolynomial J G)
    (P : MvPolynomial J G) (d : J →₀ ℕ)
    (hc : q^T * (f P).coeff d ∈ Submodule.span R s) :
    (f ((t * p^T) • P)).coeff d / h^T ∈ S := by
  have ht' : ∀ a ∈ s, (h^T * t) * a ∈ S := by simpa only [mul_assoc] using ht
  rw [map_smul, coeff_smul_apply, smul_eq_mul]
  have e : t * p^T * (f P).coeff d / h^T =
      ((h^2)⁻¹ * (p / q))^T * (h^T * t * (q^T * (f P).coeff d)) := by
    rw [mul_pow, div_pow, inv_pow, sq, mul_pow]
    field_simp
  rw [e]
  exact S.mul_mem (S.pow_mem hp _) (clears_span R S hR s _ ht' hc)

end Field

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.ChartTransfer
