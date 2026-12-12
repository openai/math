module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Jacobian
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CITorelliGeometry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cone calculation for surfaces

We use the cone one-forms sequences of the CI Torelli proof, and
complete-intersection cohomology of line bundles. This gives a
map from H¹(Ω¹) onto the space of weights with kernel of
dimension at most one. Also identifies H²(𝒪) with dual canonical
polynomial space.

This is set up to compute the infinitesimal variation: a velocity
in equation space induces a map from the relation bundle to 𝒪;
applying that to a boundary realizes precisely the polynomial
pairing with velocity.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence MumfordTate.H.CI Torelli Function Module

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Cone

variable {n : Deg} (f : Form n)

open AlgebraicGeometry ModSh

scoped instance scalar (X : SchFT ℂ) (M : ModSh X.X.𝒪) : M.ab.Scalar ℂ :=
  M.scalar X.π.spSections

abbrev twist := f.O1.powMod
abbrev α := f.scheme.π.spSections

lemma cohom [CICohom] (hf : f.Good) : f.Cohom :=
  CICohom.cohom (by show 0 < 2; decide) hf

variable {i j k : ℕ} {s t : ℤ}

def mult (e : t-s=i) (p : S i) : (twist f s).Hom (twist f t) :=
  f.O1.powMap s t (f.pol p) (by rw [e, zpow_natCast]; exact f.reg_pol p.prop)

lemma mult_apply (e : t-s=i) (p : S i) (x) (b : f.scheme.X.Os x) :
    mult f e p x b = f.pol p x * b :=
  f.O1.powMap_apply ..

local instance sectionScalar (s : ℤ) : Module ℂ (twist f s).Sections :=
  Module.compHom _ (α f)

section
variable [CICohom] (hf : f.Good)

abbrev tr (hf : f.Good) : f.O1.Trace (α f) 2 n.fmt.canDeg := (cohom f hf).duality.choose

def dual (hf : f.Good) (s : ℤ) (i : ℕ) (e : s+i=n.fmt.canDeg) :
    (twist f s).H 2 →ₗ[ℂ] Dual ℂ (S i) :=
  (f.sectionMap i).dualMap ∘ₗ f.O1.powDual' (α f) 2 n.fmt.canDeg (tr f hf) s i e

lemma dual_injective (e : s+i=n.fmt.canDeg) : Injective (dual f hf s i e) :=
  (LinearMap.dualMap_injective_of_surjective ((cohom f hf).surjective_sectionMap i)).comp
    ((cohom f hf).duality.choose_spec.bijective e).1

lemma dual_lift (e : s+i=n.fmt.canDeg) (ψ : Dual ℂ (S i))
    (hψ : ∀ p : S i, p.val ∈ f.ideal → ψ p = 0) : ∃ x, dual f hf s i e x = ψ := by
  have h : ψ ∈ LinearMap.range (f.sectionMap i).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun p hp => hψ p (((cohom f hf).sectionMap_zero_iff i p).mp hp)
  obtain ⟨y,rfl⟩ := h
  obtain ⟨x,rfl⟩ := ((cohom f hf).duality.choose_spec.bijective e).2 y
  exact ⟨x,rfl⟩

lemma dual_apply (e : s+i=n.fmt.canDeg) (x p) :
    dual f hf s i e x p =
      f.O1.powDual' _ _ _ (tr f hf) s i e x (f.sectionMap i p) := rfl

lemma dual_mult (e : s+k=n.fmt.canDeg) (e' : t+j=n.fmt.canDeg)
    (h : t-s=i) (h' : i+j=k) (p q x) :
    dual f hf t j e' ((mult f h p).H 2 x) q =
      dual f hf s k e x (times h' p q) := by
  rw [dual_apply, dual_apply, mult, LineBundle.powDual'_powMap _ _ _ _ _ e e']
  congr 1
  ext x
  rw [Hom.sections_apply, LineBundle.powMap_apply, Eqns.sectionMap_apply, Eqns.sectionMap_apply,
    times_val, map_mul]
  rfl

end

lemma canonical : n.fmt.canDeg = (n.d : ℤ)-4 := by
  unfold Format.canDeg
  rw [Fintype.sum_eq_single 0 (fun i h => (h (Subsingleton.elim ..)).elim)]
  rfl

lemma canonical_O : (0:ℤ) + (n.d-4 : ℕ) = n.fmt.canDeg := by
  rw [canonical]; have := n.ge; omega

abbrev O := f.scheme.X.𝒪.self

def dualO [CICohom] (hf : f.Good) : (O f).H 2 ≃ₗ[ℂ] canDual n :=
  LinearEquiv.ofBijective (dual f hf 0 (n.d-4) canonical_O)
    ⟨dual_injective f hf _, fun ψ => dual_lift f hf _ ψ (fun p hp => by
      have := n.ge
      rw [ideal_low n f p hp (by omega), map_zero])⟩

abbrev rel := N n.fmt f.O1
abbrev ambient := A n.fmt f.O1

abbrev relProj : (rel f).Hom (twist f (-n.d)) :=
  proj (fun _ : n.fmt.I => twist f (-n.d)) 0

lemma rel_bijective : Bijective ((relProj f).H 2) :=
  Hom.bijective_H _ (fun x =>
    ⟨fun _ _ h => funext fun i => by obtain rfl := (Subsingleton.elim i 0); exact h,
      fun b => ⟨fun _ => b,rfl⟩⟩) _

lemma canonical_rel : -(n.d : ℤ) + mid n = n.fmt.canDeg := by
  rw [canonical]; unfold mid; have := n.ge; omega

def dualRel [CICohom] (hf : f.Good) :
    (rel f).H 2 →ₗ[ℂ] Dual ℂ (S (mid n)) :=
  dual f hf _ _ canonical_rel ∘ₗ (relProj f).HLinear (α f) 2

lemma d_proj : (-1:ℤ)-(-n.d) = (n.d-1 : ℕ) := by have := n.ge; omega

abbrev amb := fun _ : Fin 4 => twist f (-1)

lemma proj_jac (j) : (proj (amb f) j).comp (jacMap f) =
    (mult f d_proj (grad n j f)).comp (relProj f) := by
  apply Hom.ext
  funext x
  refine LinearMap.ext (fun a => ?_)
  change jacMap f x a j = mult f d_proj _ x (a 0)
  rw [jacMap_apply, Fintype.sum_eq_single 0 (fun i h => (h (Subsingleton.elim ..)).elim),
    mult_apply, mul_comm]
  rfl

lemma canonical_amb : (-1:ℤ) + (n.d-3 : ℕ) = n.fmt.canDeg := by
  rw [canonical]; have := n.ge; omega

lemma change (v) (e : (0:ℤ)-(-n.d)=n.d) :
    changeMap f v = (mult f e (equation n v)).comp (relProj f) := by
  apply columns_ext
  intro x i
  obtain rfl := Subsingleton.elim i 0
  rw [changeMap_unit]
  change _ = mult f e _ x ((Pi.single 0 1 : n.fmt.I → f.scheme.X.Os x) 0)
  rw [Pi.single_eq_same, mult_apply, mul_one]
  rfl

section
variable [CICohom] (hf : f.Good)

lemma dualRel_weights (x) :
    dualRel f hf x ∈ weights n f ↔ (jacMap f).H 2 x = 0 := by
  rw [mem_weights', ← (piH (amb f) 2).injective.eq_iff, map_zero, funext_iff]
  refine forall_congr' (fun j => ?_)
  rw [piH_apply, ← AddMonoidHom.comp_apply, ← Hom.comp_H, proj_jac, Hom.comp_H,
    AddMonoidHom.comp_apply, Pi.zero_apply,
    ← (dual_injective f hf canonical_amb).eq_iff, map_zero, LinearMap.ext_iff]
  refine forall_congr' (fun _ => ?_)
  rw [dual_mult f hf canonical_rel _ _ (d_jac n)]
  rfl

lemma dualRel_change (v x) :
    dualO f hf ((changeMap f v).H 2 x) = pair n (dualRel f hf x) (equation n v) := by
  have e : (0:ℤ)-(-n.d)=n.d := by omega
  have eq : (changeMap f v).H 2 = ((mult f e (equation n v)).H 2).comp ((relProj f).H 2) :=
    (congrArg (fun h => Hom.H h 2) (change f v e)).trans (Hom.comp_H ..)
  rw [eq]
  exact LinearMap.ext fun q =>
    dual_mult f hf canonical_rel canonical_O e (d_can n) _ q _

include hf in
lemma dim_O : finrank ℂ ((O f).H 0) = 1 := by
  have b : Bijective (f.sectionMap 0) :=
    ⟨(injective_iff_map_eq_zero _).mpr (fun p h => ideal_low n f p
      (((cohom f hf).sectionMap_zero_iff _ _).mp h) (by have := n.ge; omega)),
     (cohom f hf).surjective_sectionMap 0⟩
  let e : S 0 ≃ₗ[ℂ] (O f).H 0 :=
    (LinearEquiv.ofBijective _ b).trans ((twist f _).hZeroLinear (α f))
  rw [← e.finrank_eq, finrank_S]
  decide

include hf in
lemma middle_vanish (t) : Subsingleton ((twist f t).H 1) :=
  (cohom f hf).vanish t (by decide) (by show (1:ℤ) ≠ 2; decide)

end

lemma sum_vanish (ι : Type) [Finite ι] (t i) (h : Subsingleton ((twist f t).H i)) :
    Subsingleton ((pi (fun _ : ι => twist f t)).H i) :=
  (piH _ _).injective.subsingleton

abbrev incl := Hollow.inc f.scheme f.O1
abbrev one := (ΩForm f).H 1

lemma euler : ShortExact (incl f) (Hollow.η f.scheme f.O1) :=
  ⟨Hollow.inc_inj _ _, Hollow.proj_exact _ _, Hollow.η_surj _ _⟩

lemma ses [JacSpec] (hf : f.Good) : ShortExact (jacMap f) (coneQ f) :=
  (coneJac f hf).ses

def boundary [JacSpec] (hf : f.Good) : (CForm f).H 1 →ₗ[ℂ] (rel f).H 2 :=
  (ses f hf).connLinear (α f) rfl

private lemma dim_add {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (hi : Injective i) (ex : Exact i p) (hp : Surjective p) :
    finrank ℂ V = finrank ℂ W + finrank ℂ U := by
  have := Module.Finite.of_exact ex hp
  rw [← p.finrank_range_add_finrank_ker, ex.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi,
    LinearMap.range_eq_top.mpr hp, finrank_top]

variable [JacSpec] [CICohom] (hf : f.Good)

include hf in
lemma zero_cone : Subsingleton ((CForm f).H 0) := by
  have := (cohom f hf).negative_sections (show (-1:ℤ) < 0 by decide)
  exact Cx.zero_of_exact_zero ((ses f hf).les.right rfl)
    (sum_vanish f n.fmt.J (-1) 0 (twist f (-1)).hZero.symm.injective.subsingleton)
    (sum_vanish f n.fmt.I (-n.d) 1 (middle_vanish f hf _))

def coneMap (hf : f.Good) :
    (CForm f).H 1 →ₗ[ℂ] weights n f :=
  (dualRel f hf ∘ₗ boundary f hf).codRestrict _ (fun x =>
    (dualRel_weights f hf _).mpr (((ses f hf).les.left rfl).apply_apply_eq_zero x))

lemma cone_bijective : Bijective (coneMap f hf) := by
  constructor
  · have injB : Injective (boundary f hf) :=
      Cx.inj_of_exact_zero ((ses f hf).les.right rfl)
        (sum_vanish f n.fmt.J (-1) 1 (middle_vanish f hf _))
    intro x y h
    exact injB ((rel_bijective f).1
      (dual_injective f hf canonical_rel (congrArg Subtype.val h)))
  · rintro ⟨ψ,hψ⟩
    obtain ⟨x,rfl⟩ := dual_lift f hf canonical_rel ψ (weights_ann n f hψ)
    obtain ⟨y,rfl⟩ := (rel_bijective f).2 x
    obtain ⟨z,rfl⟩ := ((ses f hf).les.left (i := 1) (j := 2) rfl y).mp
      ((dualRel_weights f hf y).mp hψ)
    exact ⟨z,rfl⟩

def weight (hf : f.Good) : one f →ₗ[ℂ] weights n f :=
  coneMap f hf ∘ₗ (incl f).HLinear (α f) 1

theorem surjective_weight : Surjective (weight f hf) :=
  (cone_bijective f hf).2.comp
    (Cx.surj_of_exact_zero ((euler f).les.mid 1) (middle_vanish f hf 0))

include hf in
theorem dim_one : finrank ℂ (one f) = finrank ℂ (weights n f) + 1 := by
  have h := dim_O f hf
  have := FiniteDimensional.of_finrank_pos (h.symm ▸ Nat.zero_lt_one :
    0 < finrank ℂ ((O f).H 0))
  rw [← h]
  refine dim_add ((euler f).connLinear (α f) (i := 0) (j := 1) rfl) (weight f hf)
    (Cx.inj_of_exact_zero ((euler f).les.right rfl) (zero_cone f hf))
    ?_ (surjective_weight f hf)
  intro x
  change coneMap f hf ((incl f).H 1 x) = _ ↔ _
  rw [← map_zero (coneMap f hf), (cone_bijective f hf).1.eq_iff]
  exact (euler f).les.left (i := 0) (j := 1) rfl x

theorem weight_pair (v : Form n) (x : one f) :
    dualO f hf ((changeMap f v).H 2 (boundary f hf ((incl f).H 1 x))) =
      pair n (weight f hf x) (equation n v) :=
  dualRel_change f hf v _

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Cone
