module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.Exponential.CM.Type

/-!
# CM type labels

A type p, together with a distinguished embedding x, has a label:
the rational-valued function on absolute Galois given by evaluating
the indicator of p at g x (paper 3, eq:App-label). Its functoriality
under induction of types will let us organize comparisons on a common
larger CM field.

In particular we retain both the parity and constant (Tate) parts; we
do not quotient by the constants.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open NumberField

/-! ## Galois action on embeddings -/

variable {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F]

lemma emb_mem_qbar (x : E →+* ℂ) (r : E) : x r ∈ qbar :=
  mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic r).algHom x.toRatAlgHom)

/-- Regard a complex embedding as valued in qbar. -/
def toQbar (x : E →+* ℂ) : E →+* qbar :=
  x.codRestrict qbar (emb_mem_qbar x)

@[simp] lemma coe_toQbar (x : E →+* ℂ) (r) : (toQbar x r : ℂ) = x r := rfl

lemma toQbar_comp (x : F →+* ℂ) (f : E →+* F) :
    toQbar (x.comp f) = (toQbar x).comp f := rfl

/-- Action by postcomposition. -/
def actEmb (g : GQ) (x : E →+* ℂ) : E →+* ℂ :=
  qbar.val.toRingHom.comp (g.toRingEquiv.toRingHom.comp (toQbar x))

lemma actEmb_apply (g) (x : E →+* ℂ) (r) : actEmb g x r = (g (toQbar x r) : ℂ) := rfl

@[simp] lemma toQbar_actEmb (g) (x : E →+* ℂ) (r) :
    toQbar (actEmb g x) r = g (toQbar x r) := rfl

lemma actEmb_mul (g h) (x : E →+* ℂ) : actEmb (g * h) x = actEmb g (actEmb h x) := rfl

@[simp] lemma actEmb_one (x : E →+* ℂ) : actEmb 1 x = x := rfl

lemma actEmb_comp (g) (x : F →+* ℂ) (f : E →+* F) :
    actEmb g (x.comp f) = (actEmb g x).comp f := rfl

lemma surjective_actEmb (x : E →+* ℂ) :
    Function.Surjective (fun g => actEmb g x) := by
  intro y
  let := (toQbar x).toAlgebra
  let f := (toQbar y).toRatAlgHom
  refine ⟨AlgEquiv.ofBijective (f.liftNormal qbar) (AlgHom.normal_bijective ..), ?_⟩
  ext r
  exact congrArg Subtype.val (f.liftNormal_commutes qbar r)

lemma actEmb_galRes (g : Gal(ℂ/ℚ)) (x : E →+* ℂ) :
    actEmb (galRes g) x = g.toRingEquiv.toRingHom.comp x := by
  ext; simp [actEmb_apply]

@[simp] lemma actEmb_conj (x : E →+* ℂ) :
    actEmb (galRes (Complex.conjAe.restrictScalars ℚ)) x = star x :=
  actEmb_galRes _ _

lemma star_emb [IsCMField E] (x : E →+* ℂ) :
    star x = x.comp (IsCMField.complexConj E) := by
  ext; simp [RingHom.star_apply]

lemma actEmb_star [IsCMField E] (g : GQ) (x : E →+* ℂ) :
    actEmb g (star x) = star (actEmb g x) := by
  rw [star_emb, actEmb_comp, star_emb]

lemma actEmb_eq_restrictK (K : IntermediateField ℚ ℂ) [NumberField K] [Normal ℚ K]
    (g : GQ) :
    actEmb g K.val.toRingHom = K.val.toRingHom.comp (restrictK K g) := by
  ext r
  exact (coe_restrictK K g r).symm

/-- Stabilizer of x. -/
lemma actEmb_eq_self_iff (x : E →+* ℂ) (g : GQ) :
    actEmb g x = x ↔ g ∈ GK x.toRatAlgHom.fieldRange := by
  rw [mem_GK]
  constructor
  · intro h a ha
    rcases ha with ⟨r, hr⟩
    rw [show a = toQbar x r from Subtype.ext hr.symm]
    exact Subtype.ext (RingHom.congr_fun h r)
  · intro h; ext r
    exact congrArg Subtype.val (h (toQbar x r) ⟨r, rfl⟩)

/-! ## Labels -/

namespace CMType

/-- CM type label, with Tate contribution retained. -/
def label (p : CMType E) (x : E →+* ℂ) (g : GQ) : ℚ :=
  p.delta (actEmb g x)

lemma label_apply (p : CMType E) (x g) :
    p.label x g = p.delta (actEmb g x) := rfl

open scoped Classical in
lemma label_ite (p : CMType E) (x g) :
    p.label x g = if actEmb g x ∈ p then 1 else 0 := by
  unfold label delta; split <;> simp

@[simp] lemma label_one (p : CMType E) (x) : p.label x 1 = p.delta x := rfl

lemma label_mul (p : CMType E) (x g h) :
    p.label x (g * h) = p.label (actEmb h x) g := rfl

@[simp] lemma label_conj_mul (p : CMType E) (x g) :
    p.label x (galRes (Complex.conjAe.restrictScalars ℚ) * g) = 1 - p.label x g := by
  simp [label_apply, actEmb_mul]

@[simp] lemma label_pull (p : CMType E) (f : E →+* F) (y) :
    (p.pull f).label y = p.label (y.comp f) := by
  funext g
  rw [label_apply, label_apply, delta_pull, actEmb_comp]

@[simp] lemma label_compl (p : CMType E) (x) : pᶜ.label x = 1 - p.label x := by
  funext g
  simp [label_apply]

@[simp] lemma label_star [IsCMField E] (p : CMType E) (x) :
    p.label (star x) = 1 - p.label x := by
  rw [star_emb, ← label_pull, pull_conj, label_compl]

lemma label_injective (x : E →+* ℂ) :
    Function.Injective (fun p : CMType E => p.label x) := by
  intro p q e
  apply delta_injective
  funext y
  rcases surjective_actEmb x y with ⟨g, rfl⟩
  exact_mod_cast show (p.delta (actEmb g x) : ℚ) = q.delta (actEmb g x) from congrFun e g

lemma exists_label_one (p : CMType E) (x) : ∃ g, p.label x g = 1 := by
  by_cases h : x ∈ p
  · exact ⟨1, by simp [delta_of_mem h]⟩
  · obtain ⟨g, hg⟩ := surjective_actEmb x (star x)
    refine ⟨g, ?_⟩
    change actEmb g x = _ at hg
    simp [label_ite, hg, h]

lemma label_ne_zero (p : CMType E) (x) : p.label x ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := p.exists_label_one x
  simp [h] at hg

lemma linearIndependent_label_compl (p : CMType E) (x) :
    LinearIndependent ℚ ![p.label x, pᶜ.label x] := by
  obtain ⟨g, hg⟩ := p.exists_label_one x
  rw [LinearIndependent.pair_iff]
  intro a b e
  have h₁ := congrFun e g
  have h₂ := congrFun e (galRes (Complex.conjAe.restrictScalars ℚ) * g)
  simp [hg] at h₁ h₂
  exact ⟨h₁, h₂⟩

lemma linearIndependent_label_star [IsCMField E] (p : CMType E) (x) :
    LinearIndependent ℚ ![p.label x, p.label (star x)] := by
  rw [label_star, ← label_compl]
  exact p.linearIndependent_label_compl x

/-- Label version of the integral presentation, for vector-space
invariants. There is no need to restrict the domain of L to locally
constant functions. The constructed L uses only finitely many evaluations. -/
lemma linearize_label [IsTotallyComplex E] {A : Type*} [AddCommGroup A] [Module ℚ A]
    (x : E →+* ℂ) (ν : CMType E → A) (T : A)
    (pol : ∀ p, ν p + ν pᶜ = T)
    (rect : ∀ p q r s, x ∈ p → x ∈ q → x ∈ r → x ∈ s →
      p.delta + q.delta = r.delta + s.delta → ν p + ν q = ν r + ν s) :
    ∃ L : (GQ → ℚ) →ₗ[ℚ] A, (∀ p, L (p.label x) = ν p) ∧ L 1 = T := by
  classical
  obtain ⟨L₀, hp, hT⟩ := linearize x ν T pol rect
  choose g hg using surjective_actEmb x
  let L : (GQ → ℚ) →ₗ[ℚ] A := {
    toFun := fun f => ∑ y, f (g y) • L₀ (Pi.single y 1)
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_smul, Finset.smul_sum] }
  have eq (v : (E →+* ℂ) → ℤ) :
      L (fun h => (v (actEmb h x) : ℚ)) = L₀ v := by
    simp [L, hg, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_sum]
    congr 1
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨L, fun p => (eq p.delta).trans (hp p), ?_⟩
  simpa using! (eq 1).trans hT

end CMType

/-! ## Finding common CM fields

Convenience to work with `IntermediateField ℚ ℂ`, while applying
Mathlib `IsCMField`. -/

open IntermediateField
local notation "cQ" => galRes (Complex.conjAe.restrictScalars ℚ)

private lemma cQ_apply (a : qbar) : (cQ a : ℂ) = star (a : ℂ) := by
  rw [coe_galRes]; rfl

/-- Subfield on which conjugation commutes with absolute Galois. -/
def cmClosureQ : IntermediateField ℚ qbar where
  carrier := {a | ∀ g : GQ, g (cQ a) = cQ (g a)}
  add_mem' hx hy g := by simp only [map_add, hx g, hy g]
  mul_mem' hx hy g := by simp only [map_mul, hx g, hy g]
  inv_mem' _ hx g := by simp only [map_inv₀, hx g]
  algebraMap_mem' r g := by rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]

private lemma mem_cmClosureQ (a : qbar) :
    a ∈ cmClosureQ ↔ ∀ g : GQ, g (cQ a) = cQ (g a) :=
  Iff.rfl

/-- Field on which conjugation commutes with Galois. -/
def cmClosure : IntermediateField ℚ ℂ := cmClosureQ.map qbar.val

lemma coe_mem_cmClosure (a : qbar) :
    (a : ℂ) ∈ cmClosure ↔ ∀ g : GQ, g (cQ a) = cQ (g a) := by
  rw [← mem_cmClosureQ]
  constructor
  · rintro ⟨b, hb, e⟩
    exact (show b = a from Subtype.ext e) ▸ hb
  · exact fun h => ⟨_, h, rfl⟩

instance : Normal ℚ cmClosureQ := by
  rw [normal_iff_forall_map_le']
  rintro g _ ⟨a, ha, rfl⟩
  rw [mem_cmClosureQ] at *
  intro h
  change h (cQ (g a)) = cQ (h (g a))
  rw [← ha g]
  exact ha (h * g)

instance : Normal ℚ cmClosure :=
  Normal.of_algEquiv (cmClosureQ.equivMap qbar.val)

lemma emb_mem_cmClosure [IsCMField E] (x : E →+* ℂ) (r) :
    x r ∈ cmClosure := by
  apply (coe_mem_cmClosure (toQbar x r)).mpr
  intro g
  rw [← toQbar_actEmb, ← toQbar_actEmb, actEmb_conj, actEmb_star]
  rw [← toQbar_actEmb, ← toQbar_actEmb, actEmb_conj]

/-- Galois CM criterion via commuting conjugation. -/
lemma isCMField_of_le_cmClosure (K : IntermediateField ℚ ℂ)
    [NumberField K] [Normal ℚ K] [IsTotallyComplex K] (h : K ≤ cmClosure) : IsCMField K := by
  have : IsGalois ℚ K := ⟨⟩
  apply IsCMField.of_forall_isConj K (σ := restrictK K cQ)
  intro x
  obtain ⟨g, rfl⟩ := surjective_actEmb K.val.toRingHom x
  ext r
  change star (g (inclQbar K r) : ℂ) = (g (inclQbar K (restrictK K cQ r)) : ℂ)
  rw [← cQ_apply, inclQbar_restrictK]
  rw [(coe_mem_cmClosure (inclQbar K r)).mp (h r.prop) g]

/-- Large Galois CM fields. -/
structure GiantField where
  K : IntermediateField ℚ ℂ
  [nf : NumberField K]
  [cm : IsCMField K]
  [normal : Normal ℚ K]
  I_mem : Complex.I ∈ K
  large : 4 < Module.finrank ℚ K

attribute [instance] GiantField.nf GiantField.cm GiantField.normal

namespace GiantField

lemma le_cmClosure (G : GiantField) : G.K ≤ cmClosure :=
  fun z hz => emb_mem_cmClosure G.K.val.toRingHom ⟨z, hz⟩

private lemma exists_giant_aux (K : IntermediateField ℚ ℂ)
    [NumberField K] (h : K ≤ cmClosure)
    [IsTotallyComplex E] (large : 4 < Module.finrank ℚ E)
    (incl : E →ₐ[ℚ] ℂ) (hE : incl.fieldRange ≤ cmClosure) (hI : Complex.I ∈ incl.fieldRange) :
    ∃ G : GiantField, K ≤ G.K := by
  have : NumberField incl.fieldRange :=
    NumberField.of_ringEquiv E _ (AlgEquiv.ofInjectiveField incl).toRingEquiv
  obtain ⟨L, hL, hG, hKL, _⟩ := exists_galois_GK_subset (K ⊔ incl.fieldRange) Filter.univ_mem
  let M := L ⊓ cmClosure
  have hM : K ⊔ incl.fieldRange ≤ M := le_inf hKL (sup_le h hE)
  have : Normal ℚ M := by infer_instance
  let j := inclusion (show M ≤ L from inf_le_left)
  have : FiniteDimensional ℚ M := FiniteDimensional.of_injective j.toLinearMap j.injective
  have : NumberField M := NumberField.of_module_finite ℚ M
  have hem : incl.fieldRange ≤ M := le_sup_right.trans hM
  let i : E →ₐ[ℚ] M := incl.codRestrict M.toSubalgebra (fun x => hem ⟨x, rfl⟩)
  let := i.toRingHom.toAlgebra
  have : IsTotallyComplex M := isTotallyComplex_of_algebra E M
  have : IsCMField M := isCMField_of_le_cmClosure M inf_le_right
  have big : 4 < Module.finrank ℚ M :=
    large.trans_le (LinearMap.finrank_le_finrank_of_injective (f := i.toLinearMap) i.injective)
  exact ⟨⟨M, hem hI, big⟩, le_sup_left.trans hM⟩

lemma exists_ge (K : IntermediateField ℚ ℂ)
    [NumberField K] (h : K ≤ cmClosure) :
    ∃ G : GiantField, K ≤ G.K := by
  let F := CyclotomicField 16 ℚ
  have : IsCyclotomicExtension {16} ℚ F := CyclotomicField.isCyclotomicExtension 16 ℚ
  have : IsCMField F :=
    IsCyclotomicExtension.Rat.isCMField F (S := {16}) ⟨16, rfl, by decide⟩
  let i : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply exists_giant_aux K h _ i
  · rintro _ ⟨a, rfl⟩
    exact emb_mem_cmClosure i.toRingHom a
  · have hζ := (IsCyclotomicExtension.zeta_spec 16 ℚ F).map_of_injective i.injective
    have hI : Complex.I ^ 16 = 1 := by
      rw [show 16 = 2 * 8 by rfl, pow_mul, Complex.I_sq]; norm_num
    obtain ⟨a, _, e⟩ := hζ.eq_pow_of_pow_eq_one hI
    rw [← map_pow] at e
    exact ⟨_, e⟩
  · rw [IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat
      (by decide : 0 < 16))]
    rw [show 16 = 2 ^ (3+1) by rfl, Nat.totient_prime_pow_succ (by decide)]
    decide

instance : Nonempty GiantField :=
  (exists_ge ⊥ bot_le).nonempty

lemma directed : Directed (· ≤ ·) K := by
  intro G H
  obtain ⟨J, hj⟩ := exists_ge (G.K ⊔ H.K) (sup_le G.le_cmClosure H.le_cmClosure)
  exact ⟨J, le_sup_left.trans hj, le_sup_right.trans hj⟩

lemma exists_ge_range [IsCMField E] (x : E →+* ℂ) :
    ∃ G : GiantField, ∀ r, x r ∈ G.K := by
  let K := x.toRatAlgHom.fieldRange
  have : NumberField K :=
    NumberField.of_ringEquiv E _ (AlgEquiv.ofInjectiveField x.toRatAlgHom).toRingEquiv
  have le : K ≤ cmClosure := by
    rintro _ ⟨r, rfl⟩
    exact emb_mem_cmClosure x r
  obtain ⟨G, h⟩ := exists_ge K le
  exact ⟨G, fun r => h ⟨r, rfl⟩⟩

lemma exists_mem_finset (s : Finset ℂ) (h : ∀ z ∈ s, z ∈ cmClosure) :
    ∃ G : GiantField, ∀ z ∈ s, z ∈ G.K := by
  have alg : ∀ z ∈ s, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := h z hz
    exact mem_algebraicClosure_iff.mp a.2
  let K := IntermediateField.adjoin ℚ (s : Set ℂ)
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin (fun z hz => (alg z hz).isIntegral)
  have : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨G, hG⟩ := exists_ge K (adjoin_le_iff.mpr h)
  exact ⟨G, fun z hz => hG (subset_adjoin _ _ hz)⟩

end GiantField


/-- All conjugates purely imaginary implies membership in a CM field.
Here `hs` is `galRes_surjective` (import the extension result separately). -/
lemma mem_cmClosure_of_imaginary (hs : Function.Surjective galRes)
    (z : ℂ) (ha : IsAlgebraic ℚ z) (h : ∀ σ : ℂ ≃+* ℂ, (σ z).re = 0) :
    z ∈ cmClosure := by
  let a : qbar := ⟨z, mem_algebraicClosure_iff.mpr ha⟩
  have neg (g : GQ) : cQ (g a) = -(g a) := by
    obtain ⟨τ, rfl⟩ := hs g
    have re : (τ a).re = 0 := h τ.toRingEquiv
    apply Subtype.ext
    rw [cQ_apply, coe_galRes]
    change star (τ a) = -(galRes τ a : ℂ)
    rw [coe_galRes]
    apply Complex.ext <;> simp [re]
  have base : cQ a = -a := neg 1
  exact (coe_mem_cmClosure a).mpr (fun g => by rw [neg g, base, map_neg])

end OAI.NumberTheory.Transcendence.Exponential
