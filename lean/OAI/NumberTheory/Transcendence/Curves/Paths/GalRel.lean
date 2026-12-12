module

public import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
public import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
public import OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
public import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-!
# Galois action on paths

We work with complex automorphisms and allow the embedding to move;
this avoids choices of paths for comparisons across embeddings.
The relation `ProPath.GalRel σ p p'` tests, for all finite étale
covers over the source ring, that the profinite paths match by conjugation
on their fibers. We develop its naturality and basic properties.

`ProGalois` is our (to-be-proved) main existence and uniqueness
interface for smooth affine curves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Function Filter Topology

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}

/-- Points match by conjugation. -/
def Conj (σ : Gal(ℂ/ℚ)) (x : Sol ι A) (x' : Sol ι' A) : Prop :=
  ∀ a, σ (x a) = x' a

theorem Conj.base (h : Conj σ x x') (r : R) : σ (ι r) = ι' r := by
  simpa using h (algebraMap R A r)

theorem Conj.one (x : Sol ι A) : Conj 1 x x := fun _ => rfl

theorem Conj.inv (h : Conj σ x x') : Conj (σ⁻¹) x' x := by
  intro a; rw [← h]; exact σ.symm_apply_apply _

theorem Conj.trans (h : Conj σ x x') (h' : Conj τ x' x'') :
    Conj (τ * σ) x x'' :=
  fun a => (congrArg τ (h a)).trans (h' a)

def conj (σ : Gal(ℂ/ℚ)) (h : ∀ r, σ (ι r) = ι' r) : Sol ι A ≃ Sol ι' A where
  toFun x := (x.map σ).ofEq (RingHom.ext h)
  invFun x' := (x'.map σ.symm).ofEq (RingHom.ext (fun r => by
    change σ.symm (ι' r) = _
    rw [← h, σ.symm_apply_apply]))
  left_inv _ := ext fun _ => σ.symm_apply_apply _
  right_inv _ := ext fun _ => σ.apply_symm_apply _

@[simp] theorem conj_apply (h) (x : Sol ι A) (a) :
    conj (ι' := ι') σ h x a = σ (x a) := rfl

@[simp] theorem Conj.conj (σ : Gal(ℂ/ℚ)) (h) (x : Sol ι A) :
    Conj σ x (Sol.conj (ι' := ι') σ h x) := fun _ => rfl

theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h

end Sol
namespace Curves

/-! ## Finite étale algebras -/

/-- A finite étale algebra over an affine algebra A,
as a k-algebra itself. -/
structure FinEt (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra k carrier]
  [alg₀ : Algebra A carrier]
  [tower : IsScalarTower k A carrier]
  [etale : Algebra.Etale A carrier]
  [finite : Module.Finite A carrier]

attribute [instance] FinEt.ring FinEt.alg FinEt.alg₀ FinEt.tower FinEt.etale FinEt.finite

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

namespace FinEt

instance : CoeSort (FinEt k A) Type := ⟨carrier⟩

def of (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B] :
    FinEt k A :=
  letI := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  { carrier := B
    tower := IsScalarTower.of_algebraMap_eq (fun _ => rfl) }

variable (B : FinEt k A)

abbrev proj (ι : k →+* ℂ) : C(Sol ι B, Sol ι A) := Sol.restrictC A

theorem proj_finCovering (ι : k →+* ℂ) : FinCovering (B.proj ι) :=
  ⟨Sol.isCoveringMap_restrict _, Sol.finite_restrictFiber B⟩

abbrev Fiber (x : Sol ι A) := Sol x.toRingHom B

def fiberEquiv (x : Sol ι A) : Pfiber (B.proj ι) x ≃ B.Fiber x :=
  Sol.restrictFiberEquiv _ _

instance (x : Sol ι A) : Finite (B.Fiber x) :=
  have := (B.proj_finCovering ι).finite x
  Finite.of_equiv _ (B.fiberEquiv x)

def action (ι : k →+* ℂ) : PathAction (B.Fiber (ι := ι)) :=
  (Covering.action (B.proj_finCovering ι).covering).rename B.fiberEquiv

def fiberIso (ι : k →+* ℂ) :
    (Covering.action (B.proj_finCovering ι).covering).Iso (B.action ι) :=
  (Covering.action (B.proj_finCovering ι).covering).renameIso B.fiberEquiv

/-- Profinite-path transport. -/
def tr (p : ProPath x y) : B.Fiber x ≃ B.Fiber y :=
  (B.action ι).proAct p

@[simp] theorem tr_refl (x : Sol ι A) : B.tr (.refl x) = .refl _ :=
  (B.action ι).proAct_refl

@[simp] theorem tr_symm (p : ProPath x y) : B.tr p.symm = (B.tr p).symm :=
  (B.action ι).proAct_symm p

@[simp] theorem tr_trans (p : ProPath x y) (q : ProPath y z) (u : B.Fiber x) :
    B.tr (p.trans q) u = B.tr q (B.tr p u) :=
  (B.action ι).proAct_trans p q u

theorem lc (x y : Sol ι A) (u : B.Fiber x) :
    IsLocallyConstant (fun p : ProPath x y => B.tr p u) :=
  (B.action ι).lc u

def point (u : B.Fiber x) : Sol ι B :=
  ((B.fiberEquiv x).symm u).val

@[simp] theorem point_apply (u : B.Fiber x) (a) : B.point u a = u a := rfl

theorem proj_point (u : B.Fiber x) : B.proj ι (B.point u) = x :=
  ((B.fiberEquiv x).symm u).property

theorem tr_eq_iff (p : ProPath x y) (u : B.Fiber x) (v : B.Fiber y) :
    B.tr p u = v ↔ ∃ q : ProPath (B.point u) (B.point v),
      q.map (B.proj ι) = p.cast (B.proj_point u) (B.proj_point v) := by
  have := (B.proj_finCovering ι).finite x
  rw [← ((B.fiberIso ι).symm.e y).injective.eq_iff, tr, ← (B.fiberIso ι).symm.proAct,
    Covering.proAct_eq_iff]
  rfl

theorem tr_natural {k₂ A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂] (D : FinEt k₂ A₂)
    {ι₂ : k₂ →+* ℂ} (f : C(Sol ι A, Sol ι₂ A₂))
    (φ : A₂ →+* A) (hf : ∀ x a, f x a = x (φ a))
    (ψ : D →+* B) (hψ : ∀ a, ψ (algebraMap A₂ D a) = algebraMap A B (φ a))
    (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber (f x)) (h : ∀ b, v b = u (ψ b)) (b : D) :
    D.tr (p.map f) v b = B.tr p u (ψ b) := by
  let r x (u : B.Fiber x) : D.Fiber (f x) :=
    ⟨u.toRingHom.comp ψ, fun a => by simp [hψ, hf]⟩
  let g : C(Sol ι B, Sol ι₂ D) :=
    ⟨fun a => D.point (r (B.proj ι a) (B.fiberEquiv _ ⟨a,rfl⟩)),
      (Sol.continuous_iff _).mpr fun d => Sol.continuous_apply (ψ d)⟩
  have hg a : D.proj ι₂ (g a) = f (B.proj ι a) := D.proj_point _
  obtain ⟨q,hq⟩ := (B.tr_eq_iff p u _).mp rfl
  rw [show v = r x u from Sol.ext h]
  have e : D.tr (p.map f) (r x u) = r y (B.tr p u) := by
    refine (D.tr_eq_iff ..).mpr ⟨q.map g, ?_⟩
    erw [← ProPath.map_comp, ProPath.map_congr q
      (f := (D.proj ι₂).comp g) (g := f.comp (B.proj ι)) hg, ProPath.map_comp,
      hq, ProPath.map_cast, ProPath.cast_cast]
    rfl
  exact DFunLike.congr_fun e b

theorem tr_comp {B D : FinEt k A} (f : D →ₐ[A] B) (p : ProPath x y) (u : B.Fiber x) :
    D.tr p (u.comp f) = (B.tr p u).comp f := by
  have h := B.tr_natural D (.id _) (.id _) (fun _ _ => rfl) _ (f.commutes) p u
    (u.comp f) (fun _ => rfl)
  rw [ProPath.map_id] at h
  exact Sol.ext h

open TensorProduct in
theorem baseChange (k₂ : Type) {A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂]
    (φ : A →+* A₂) :
    ∃ (D : FinEt k₂ A₂) (ψ : B →+* D), IsChange φ ψ := by
  let := φ.toAlgebra
  exact ⟨of k₂ A₂ (A₂ ⊗[A] B), _, IsChange.tensor A A₂ B⟩

end FinEt

/-! ## Conjugate profinite paths -/

namespace ProPath

/-- A pair of profinite paths whose transports are matched by conjugation.
All fibers here are simply solution sets of finite étale algebras, with
topological monodromy extended continuously. -/
structure GalRel (σ : Gal(ℂ/ℚ)) (p : ProPath x y) (p' : ProPath x' y') : Prop where
  source : Sol.Conj σ x x'
  target : Sol.Conj σ y y'
  tr (B : FinEt k A) {u : B.Fiber x} {u' : B.Fiber x'} :
    Sol.Conj σ u u' → Sol.Conj σ (B.tr p u) (B.tr p' u')

namespace GalRel

variable {p : ProPath x y} {p' : ProPath x' y'}

theorem tr_conj (h : GalRel σ p p') (B : FinEt k A) (u : B.Fiber x) :
    B.tr p' (Sol.conj σ h.source u) = Sol.conj σ h.target (B.tr p u) :=
  Sol.ext fun b => (h.tr B (Sol.Conj.conj σ h.source u) b).symm

theorem one (p : ProPath x y) : GalRel 1 p p := by
  refine ⟨.one x, .one y, fun B u u' e => ?_⟩
  rw [show u = u' from Sol.ext e]
  exact .one _

theorem inv (h : GalRel σ p p') : GalRel (σ⁻¹) p' p := by
  refine ⟨h.source.inv, h.target.inv, fun B u u' e => ?_⟩
  exact (h.tr B (inv_inv σ ▸ e.inv)).inv

theorem mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A} {p'' : ProPath x'' y''}
    {τ : Gal(ℂ/ℚ)} (h : GalRel σ p p') (h' : GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source, h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩

theorem refl (hx : Sol.Conj σ x x') : GalRel σ (.refl x) (.refl x') :=
  ⟨hx,hx,by simp⟩

theorem trans {q : ProPath y z} {q' : ProPath y' z'}
    (h : GalRel σ p p') (h' : GalRel σ q q') :
    GalRel σ (p.trans q) (p'.trans q') := by
  refine ⟨h.source,h'.target,fun B u u' e => ?_⟩
  rw [FinEt.tr_trans, FinEt.tr_trans]
  exact h'.tr B (h.tr B e)

theorem symm (h : GalRel σ p p') : GalRel σ p.symm p'.symm := by
  refine ⟨h.target,h.source,fun B u u' e => ?_⟩
  rw [FinEt.tr_symm, FinEt.tr_symm]
  have : Sol.conj σ h.source ((B.tr p).symm u) = (B.tr p').symm u' := by
    apply (B.tr p').injective
    rw [h.tr_conj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Sol.ext e
  exact DFunLike.congr_fun this

theorem cast (h : GalRel σ p p') {a b : Sol ι A} {a' b' : Sol ι' A}
    (ha : a = x) (hb : b = y) (ha' : a' = x') (hb' : b' = y') :
    GalRel σ (p.cast ha hb) (p'.cast ha' hb') := by subst_vars; exact h

theorem map (h : GalRel σ p p')
    {l R : Type} [Field l] [CommRing R] [Algebra l R] {j j' : l →+* ℂ}
    (φ : R →+* A)
    {f : C(Sol ι A, Sol j R)} {f' : C(Sol ι' A, Sol j' R)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a)) :
    GalRel σ (p.map f) (p'.map f') := by
  refine ⟨fun a => by rw [hf,hf']; exact h.source _,
    fun a => by rw [hf,hf']; exact h.target _, fun D u u' e d => ?_⟩
  obtain ⟨B,ψ,hψ⟩ := D.baseChange k φ
  let v : B.Fiber x :=
    (hψ.sol x.toRingHom).symm (u.ofEq (RingHom.ext (hf x)))
  have hv (b) : u b = v (ψ b) :=
    (hψ.sol_symm_apply x.toRingHom (u.ofEq (RingHom.ext (hf x))) b).symm
  have hv' (b) : u' b = Sol.conj σ h.source v (ψ b) := by rw [← e b, hv]; rfl
  rw [B.tr_natural D f φ hf ψ hψ.commutes p v u hv d,
    B.tr_natural D f' φ hf' ψ hψ.commutes p' _ u' hv' d, h.tr_conj]
  rfl

end GalRel

end ProPath

class ProGalois : Prop where
  /-- Galois transformation of any profinite path on an affine curve
  exists uniquely. -/
  exists_unique {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι ι' : k →+* ℂ} {x y : Sol ι A} {x' y' : Sol ι' A}
    {σ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃! p' : ProPath x' y', ProPath.GalRel σ p p'

namespace ProPath
variable [ProGalois] [SmoothCurve k A]

theorem GalRel.unique {p : ProPath x y} {p' p'' : ProPath x' y'}
    (h : GalRel σ p p') (h' : GalRel σ p p'') : p' = p'' :=
  (ProGalois.exists_unique h.source h.target p).unique h h'

theorem finite_ext {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) :
    p = q := by
  refine (GalRel.one p).unique ⟨.one x,.one y,fun B u u' e => ?_⟩
  rw [h, show u = u' from Sol.ext e]
  exact .one _

theorem continuous_of_tr {X : Type*} [TopologicalSpace X] {g : X → ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), Continuous fun t => B.tr (g t) u) :
    Continuous g := by
  let r (p : ProPath x y) (B : FinEt k A) (u : B.Fiber x) := B.tr p u
  have hr : Continuous r :=
    continuous_pi (fun B => continuous_pi fun u => (B.lc _ _ u).continuous)
  have he : Injective r :=
    fun _ _ e => finite_ext (fun B u => congrFun (congrFun e B) u)
  exact (hr.isClosedEmbedding he).isEmbedding.continuous_iff.mpr
    (continuous_pi fun B => continuous_pi fun u => h B u)

theorem GalRel.continuous {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel (g t) (p t) (p' t)) (hc : Continuous p)
    (hx : ∀ (B : FinEt k A) (u : B.Fiber x),
      Continuous fun t => Sol.conj (g t) (h t).source u)
    (hy : ∀ (B : FinEt k A) (u : B.Fiber y),
      Continuous fun t => Sol.conj (g t) (h t).target u) :
    Continuous p' := by
  refine continuous_of_tr fun B u' => continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u,rfl⟩ := (Sol.conj (g t) (h t).source).surjective u'
  apply (hy B (B.tr (p t) u)).continuousAt.congr_of_eventuallyEq
  have : ∀ᶠ s in 𝓝 t, Sol.conj (g s) (h s).source u = Sol.conj (g t) (h t).source u :=
    by simpa [nhds_discrete, tendsto_pure] using (hx B u).tendsto t
  filter_upwards [this, (hc.tendsto t).eventually ((B.lc _ _ u).eventually_eq _)] with s e e'
  rw [← e, (h s).tr_conj, e']

variable (σ)

theorem GalRel.continuous_right {X : Type*} [TopologicalSpace X]
    {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel σ (p t) (p' t)) (hc : Continuous p) :
    Continuous p' := by
  rcases isEmpty_or_nonempty X with _|⟨⟨t⟩⟩
  · exact continuous_of_discreteTopology
  exact GalRel.continuous h hc
    (fun _ u => continuous_const (y := Sol.conj σ (h t).source u))
    (fun _ u => continuous_const (y := Sol.conj σ (h t).target u))

/-- Conjugation action, matching the specified endpoints. -/
def gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') : ProPath x y ≃ₜ ProPath x' y' where
  toFun p := (ProGalois.exists_unique hx hy p).exists.choose
  invFun q := (ProGalois.exists_unique hx.inv hy.inv q).exists.choose
  left_inv p := (ProGalois.exists_unique hx.inv hy.inv _).exists.choose_spec.unique
    ((ProGalois.exists_unique hx hy p).exists.choose_spec.inv)
  right_inv q := (ProGalois.exists_unique hx hy _).exists.choose_spec.unique
    (by simpa only [inv_inv] using (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec.inv)
  continuous_toFun := GalRel.continuous_right _
    (fun p => (ProGalois.exists_unique hx hy p).exists.choose_spec) continuous_id
  continuous_invFun := GalRel.continuous_right _
    (fun q => (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec) continuous_id

theorem galRel (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') (p : ProPath x y) :
    GalRel σ p (gal σ hx hy p) :=
  (ProGalois.exists_unique hx hy p).exists.choose_spec

variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h

theorem gal_eq_iff (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) (q : ProPath x' y') : gal σ hx hy p = q ↔ GalRel σ p q :=
  ⟨fun e => e ▸ galRel .., GalRel.gal_eq⟩

theorem gal_trans (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hz : Sol.Conj σ z z') (p : ProPath x y) (q : ProPath y z) :
    gal σ hx hz (p.trans q) = (gal σ hx hy p).trans (gal σ hy hz q) :=
  (galRel ..).unique ((galRel ..).trans (galRel ..))

theorem gal_one (p : ProPath x y) :
    gal 1 (.one x) (.one y) p = p :=
  (galRel ..).unique (.one _)

theorem symm_gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (gal σ hx hy).symm = gal (σ⁻¹) hx.inv hy.inv := by
  ext
  rfl

theorem gal_mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A}
    {τ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') (p : ProPath x y) :
    gal (τ * σ) (hx.trans hx') (hy.trans hy') p =
      gal τ hx' hy' (gal σ hx hy p) :=
  ((galRel ..).mul (galRel ..)).gal_eq

end ProPath

end Curves

/-! ## Algebraic endpoints -/

namespace Sol

section

variable {R A T : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing T]

def extend (x : Sol (RingHom.id R) A) (ι : R →+* T) : Sol ι A := x.map ι

@[simp] theorem extend_apply (x : Sol (RingHom.id R) A) (ι : R →+* T) (a) :
    x.extend ι a = ι (x a) := rfl

theorem conj_extend (x : Sol (RingHom.id R) A) {σ : Gal(ℂ/ℚ)} {ι ι' : R →+* ℂ}
    (e : ∀ r, σ (ι r) = ι' r) : Conj σ (x.extend ι) (x.extend ι') :=
  fun a => e (x a)

end

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}

def Algebraic (x : Sol ι A) : Prop :=
  ∀ a, x a ∈ qbar

theorem algebraic_integral [Algebra.IsIntegral R A]
    (h : ∀ r, ι r ∈ qbar) (x : Sol ι A) : x.Algebraic := by
  let := ι.toAlgebra
  let := (ι.codRestrict qbar h).toAlgebra
  have : IsScalarTower R qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro a
  have : IsIntegral R (x a) :=
    (Algebra.IsIntegral.isIntegral a).map (equivAlgHom x)
  exact mem_algebraicClosure_iff.mpr ((this.tower_top (A := qbar)).isAlgebraic.restrictScalars ℚ)

theorem Algebraic.continuous_conj {X : Type*} [TopologicalSpace X] (hx : x.Algebraic)
    (g : X → Gal(ℂ/ℚ)) (hc : Continuous (galRes ∘ g))
    (h : ∀ t r, g t (ι r) = ι' r) :
    Continuous (fun t => Sol.conj (g t) (h t) x) := by
  refine (continuous_iff _).mpr (fun a => continuous_iff_continuousAt.mpr fun t => ?_)
  refine tendsto_nhds_of_eventually_eq ?_
  let u : qbar := ⟨x a,hx a⟩
  exact ((hc.tendsto t).eventually (eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic u) _)).mono (fun s e => by
      simpa only [Function.comp_apply, coe_galRes, conj_apply] using congrArg Subtype.val e)

theorem Algebraic.conj (hx : x.Algebraic) {x' : Sol ι' A} (h : Conj σ x x') :
    x'.Algebraic :=
  fun a => (h a) ▸ mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp (hx a)).algHom σ.toAlgHom)

theorem Conj.of_galRes_eq (hx : x.Algebraic)
    {x' : Sol ι' A} (h : Conj σ x x') {τ : Gal(ℂ/ℚ)} (e : galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e, coe_galRes]; exact h a)

theorem algebraic_extend {k : Type*} [Field k] [NumberField k] [Algebra k A]
    (x : Sol (RingHom.id k) A) (ι : k →+* ℂ) : (x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι, fun r => by simp⟩)

theorem conj_extend_fixed
    {K : IntermediateField ℚ ℂ} [NumberField K] [Algebra K A]
    (x : Sol (RingHom.id K) A)
    (h : galRes σ ∈ GK K) :
    Conj σ (x.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) :=
  conj_extend x (fun a => (galRes_mem_GK K).mp h _ a.property)

end Sol
namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

theorem FinEt.algebraic (B : FinEt k A) (hx : x.Algebraic) (u : B.Fiber x) :
    Sol.Algebraic u :=
  Sol.algebraic_integral hx u

namespace ProPath

theorem GalRel.of_galRes_eq {p : ProPath x y} {p' : ProPath x' y'}
    (h : GalRel σ p p') (hx : x.Algebraic) (hy : y.Algebraic)
    (e : galRes τ = galRes σ) : GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e, h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩

variable [ProGalois] [SmoothCurve k A]

theorem continuous_gal {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) (hp : Continuous p) :
    Continuous (fun t => gal (g t) (hx' t) (hy' t) (p t)) :=
  GalRel.continuous (fun _ => galRel ..) hp
    (fun B u => (B.algebraic hx u).continuous_conj g hc hx')
    (fun B u => (B.algebraic hy u).continuous_conj g hc hy')

end ProPath

/-- Arbitrary extension; formulas do not depend on this choice. -/
def liftGQ (g : GQ) : Gal(ℂ/ℚ) := (galRes_surjective g).choose

@[simp] theorem galRes_liftGQ (g : GQ) : galRes (liftGQ g) = g :=
  (galRes_surjective g).choose_spec

theorem liftGQ_apply (g : GQ) (x : qbar) : liftGQ g (x : ℂ) = (g x : ℂ) := by
  rw [← coe_galRes, galRes_liftGQ]
namespace ProPath

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {R : Type} [CommRing R] [Algebra K R]
    [ProGalois] [SmoothCurve K R]

local notation "ι₀" => algebraMap K ℂ

/-- Action for rational endpoints. -/
def galK (x y : Sol (RingHom.id K) R) (g : GK K) :
    ProPath (x.extend ι₀) (y.extend ι₀) ≃ₜ ProPath (x.extend ι₀) (y.extend ι₀) :=
  gal (liftGQ g)
    (x.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
    (y.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))

variable (x y z : Sol (RingHom.id K) R)

theorem galK_rel (g : GK K) (p : ProPath (x.extend ι₀) (y.extend ι₀))
    (h : galRes σ = g) :
    GalRel σ p (galK x y g p) := by
  unfold galK
  exact (galRel ..).of_galRes_eq (x.algebraic_extend _) (y.algebraic_extend _)
    (by rw [galRes_liftGQ,h])

theorem galK_mul (g h : GK K) (p) :
    galK x y (h*g) p = galK x y h (galK x y g p) :=
  (galK_rel x y _ p (σ := liftGQ h * liftGQ g) (by simp)).unique
    ((galK_rel _ _ g p (galRes_liftGQ _)).mul (galK_rel _ _ h _ (galRes_liftGQ _)))

@[simp] theorem galK_one (p) : galK x y 1 p = p :=
  (galK_rel x y 1 p (σ := 1) (by simp)).unique (.one p)

theorem galK_trans (g : GK K) (p q) :
    galK x z g (p.trans q) = (galK x y g p).trans (galK y z g q) :=
  gal_trans _ _ _ _ _ _

theorem continuous_galK {X : Type*} [TopologicalSpace X] {g : X → GK K}
    {p : X → ProPath (x.extend ι₀) (y.extend ι₀)}
    (hc : Continuous g) (hp : Continuous p) :
    Continuous (fun t => galK x y (g t) (p t)) := by
  exact continuous_gal (x.algebraic_extend _) (y.algebraic_extend _)
    (g := fun t => liftGQ (g t))
    (fun t => x.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (fun t => y.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (by simpa [Function.comp_def] using continuous_subtype_val.comp hc)
    hp

end

end ProPath

end Curves
end OAI.NumberTheory.Transcendence
