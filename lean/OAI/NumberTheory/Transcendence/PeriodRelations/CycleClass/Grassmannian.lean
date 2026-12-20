module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LineQuotient

import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth
import Mathlib.RingTheory.Etale.Pi
import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Grassmannian

We only need a weak universal property. Given a globally generated bundle
of constant rank on a qc scheme, we produce a map to a smooth projective
ℤ-scheme classifying the bundle.

Embed via minors in projective space. We index by *all* tuples (possibly
even with repeats). To avoid some Plücker-relation bookkeeping we cut out
the Grassmannian by higher-degree equations.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

attribute [local instance] os_local

namespace Grass

open Function

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]
  {n : ℕ} {ι : Type}

abbrev Coord (n : ℕ) (ι : Type) := Fin n → ι

/-- Given Plücker coordinates p, the matrix of Cramer numerators in a pivot frame I. -/
def cr (p : Coord n ι → R) (I : Coord n ι) : Matrix (Fin n) ι R :=
  Matrix.of fun a i => p (update I a i)

def minors (A : Matrix (Fin n) ι R) (I : Coord n ι) : R :=
  (A.submatrix id I).det

/-- The equations we impose. -/
def eqn (p : Coord n ι → R) (I J : Coord n ι) : R :=
  p I * minors (cr p I) J - p I ^ n * p J

variable (A : Matrix (Fin n) ι R) (p : Coord n ι → R) (I J : Coord n ι)

lemma cr_col (i : ι) :
    (cr (minors A) I).col i = (A.submatrix id I).cramer (A.col i) := by
  funext a
  rw [Matrix.cramer_apply]
  refine congrArg Matrix.det ?_
  ext b c
  by_cases e : c = a <;> simp [e]

lemma eqn_minors : eqn (minors A) I J = 0 := by
  have h : A.submatrix id I * (cr (minors A) I).submatrix id J =
      minors A I • A.submatrix id J := by
    ext a b
    change (A.submatrix id I).mulVec ((cr (minors A) I).col (J b)) a = _
    rw [cr_col, Matrix.mulVec_cramer]
    rfl
  apply sub_eq_zero.mpr
  have := congrArg Matrix.det h
  rwa [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at this

lemma recover (h : ∀ J, eqn p I J = 0) (hu : IsUnit (p I)) :
    ∃ (A : Matrix (Fin n) ι R) (u : Rˣ), p = u.val • minors A := by
  obtain ⟨u,hu⟩ := hu
  refine ⟨cr p I,(u ^ n)⁻¹ * u,?_⟩
  funext J
  have e := sub_eq_zero.mp (h J)
  rw [Pi.smul_apply,smul_eq_mul, Units.val_mul,mul_assoc]
  rw [← hu] at e
  rw [e, ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]

lemma minors_map (f : R →+* S) :
    f (minors A I) = minors (A.map f) I :=
  f.map_det _

lemma eqn_map (f : R →+* S) : f (eqn p I J) = eqn (fun i => f (p i)) I J := by
  rw [eqn,map_sub,map_mul,map_mul,map_pow,minors_map]
  rfl

lemma cr_smul (a : R) : cr (a • p) I = a • cr p I := rfl

lemma eqn_smul (a : R) :
    eqn (a • p) I J = a ^ (n+1) * eqn p I J := by
  simp only [eqn, Pi.smul_apply, smul_eq_mul, minors, cr_smul, Matrix.submatrix_smul,
    Matrix.det_smul, Fintype.card_fin, mul_pow]
  ring

variable {M : Type} [AddCommGroup M] [Module R M]

/-- p are Plücker coordinates for v. -/
def Plucker (p : Coord n ι → R) (v : ι → M) : Prop :=
  ∃ (b : Module.Basis (Fin n) R M) (u : Rˣ),
    p = u.val • minors (b.toMatrix v)

lemma plucker_cols (u : Rˣ) : Plucker (u.val • minors A) A.col :=
  ⟨Pi.basisFun _ _, u, rfl⟩

namespace Plucker

variable {p I} {v : ι → M}

lemma basis (h : Plucker p v) (hu : IsUnit (p I)) :
    ∃ b : Module.Basis (Fin n) R M, ∀ a, b a = v (I a) := by
  obtain ⟨b,u,rfl⟩ := h
  change IsUnit (u.val * b.det (v ∘ I)) at hu
  obtain ⟨hi,hs⟩ := b.is_basis_iff_det.mpr (isUnit_of_mul_isUnit_right hu)
  exact ⟨Module.Basis.mk hi hs.ge, by simp⟩

lemma observes (h : Plucker p v) :
    ∃ L : Coord n ι → M →ₗ[R] (Fin n → R),
      (∀ I i, L I (v i) = (cr p I).col i) ∧ ∀ I, IsUnit (p I) → Injective (L I) := by
  obtain ⟨b,u,rfl⟩ := h
  refine ⟨fun I => u.val • (((b.toMatrix v).submatrix id I).cramer ∘ₗ b.equivFun),
    fun I i => ?_, fun I hi => ?_⟩
  · change u.val • ((b.toMatrix v).submatrix id I).cramer ((b.toMatrix v).col i) = _
    rw [← cr_col]
    rfl
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply b.equivFun.injective
    apply_fun (((b.toMatrix v).submatrix id I).mulVec) at hx
    rw [LinearMap.smul_apply, LinearMap.comp_apply, Matrix.mulVec_smul,
      Matrix.mulVec_cramer, smul_smul,Matrix.mulVec_zero] at hx
    rw [map_zero]
    exact hi.smul_eq_zero.mp hx

lemma smul (h : Plucker p v) (u : Rˣ) : Plucker (u.val • p) v := by
  obtain ⟨b,u',rfl⟩ := h
  exact ⟨b, u * u', (mul_smul ..).symm⟩

lemma eqn_zero (h : Plucker p v) (I J) : eqn p I J = 0 := by
  obtain ⟨b,u,rfl⟩ := h
  rw [eqn_smul, eqn_minors, mul_zero]

lemma relations (σ : S →+* R) (q : Coord n ι → S) (a : (ι →₀ S) →ₛₗ[σ] M)
    (h : Plucker (σ ∘ q) v) (hu : IsUnit (σ (q I)))
    (ha : ∀ i, a (Finsupp.single i 1) = v i) (x : ι →₀ S) :
    a x = 0 ↔ ∀ J r, σ (Finsupp.linearCombination S (cr q J r) x) = 0 := by
  obtain ⟨L,hL,hi⟩ := h.observes
  have eq J r :
      σ (Finsupp.linearCombination S (cr q J r) x) = L J (a x) r := by
    refine DFunLike.congr_fun (show σ.toSemilinearMap.comp
      (Finsupp.linearCombination S (cr q J r)) =
      (LinearMap.proj r).comp ((L J).comp a) from ?_) x
    refine QC.free_ext fun i => ?_
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,ha,hL]
    rfl
  simp_rw [eq]
  refine ⟨fun e J r => by simp [e], fun e => hi I hu ?_⟩
  rw [map_zero]
  exact funext (e I)

end Plucker
end Algebra

open Scheme

variable {X G : Scheme.{0}} {n : ℕ} {ι : Type}

lemma eqn_reg {L : X.Line} {p : Coord n ι → X.Raw} (h : ∀ i, L.Reg (p i))
    (I J : Coord n ι) :
    (L ^ (n+1)).Reg (eqn p I J) := by
  rw [pow_succ]
  refine LineBundle.Reg.sub ?_ (((h I).pow n).mul (h J))
  rw [mul_comm (p I)]
  refine LineBundle.Reg.mul ?_ (h _)
  have h' : ((∏ _ : Fin n, L) * ∏ _ : Fin n, 1).Reg (minors (cr p I) J) :=
    LineBundle.reg_det (by intro i j; rw [mul_one]; exact h _)
  simpa using h'

abbrev Target (n : ℕ) (ι : Type) := PSpace (Coord n ι)

abbrev pt (f : X ⟶ Target n ι) (I : Coord n ι) : X.Raw :=
  f.rawMap (PSpace.X I)

/-- Condition defining the closed subscheme. -/
def Satisfies (f : X ⟶ Target n ι) : Prop :=
  ∀ I J, eqn (pt f) I J = 0

lemma exists_eqn_ideal (I J : Coord n ι) :
    ∃ K : (Target n ι).IdealSheafData, ∀ (T : Scheme.{0}) (f : T ⟶ Target n ι),
      K ≤ f.ker ↔ eqn (pt f) I J = 0 := by
  obtain ⟨K,hK⟩ := IdealSheafData.exists_ideal_line (eqn_reg PSpace.reg_X I J)
  refine ⟨K,fun T f => ?_⟩
  rw [← eqn_map _ _ _ f.rawMap, Hom.le_ker_iff_stalk, funext_iff]
  simp_rw [hK, Ideal.span_singleton_le_iff_mem]
  rfl

structure Closed (g : G ⟶ Target n ι) : Prop where
  immersion : IsClosedImmersion g
  valid : Satisfies g
  lift {X : Scheme.{0}} (f : X ⟶ Target n ι) (hf : Satisfies f) :
    ∃ k, k ≫ g = f

lemma exists_closed (n : ℕ) (ι : Type) :
    ∃ (G : Scheme.{0}) (g : G ⟶ Target n ι), Closed g := by
  choose K hK using exists_eqn_ideal (n := n) (ι := ι)
  let Z := ⨆ i, ⨆ j, K i j
  have e {X : Scheme.{0}} (f : X ⟶ Target n ι) :
      Z.subschemeι.ker ≤ f.ker ↔ Satisfies f := by
    simp [Z,hK,Satisfies]
  refine ⟨_, Z.subschemeι, inferInstance,(e _).mp le_rfl,fun f hf =>
    ⟨_,IsClosedImmersion.lift_fac _ _ ((e f).mpr hf)⟩⟩

lemma Satisfies.eval {f : X ⟶ Target n ι} (h : Satisfies f)
    {R : Type} [CommRing R] (a : X.Raw →+* R) (I J : Coord n ι) :
    eqn (fun i => a (pt f i)) I J = 0 := by
  rw [← eqn_map, h, map_zero]

lemma coords {f : X ⟶ Target n ι} {p : Coord n ι → X.Raw}
    (h : PSpace.HasCoords f p) : ∃ u : X.Rawˣ, pt f = u.val • p := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u⁻¹,funext fun i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,← hu, Units.inv_mul_cancel_left]

lemma of_coords {f : X ⟶ Target n ι} {p : Coord n ι → X.Raw}
    (h : PSpace.HasCoords f p) (e : ∀ I J, eqn p I J = 0) : Satisfies f := by
  obtain ⟨u,hu⟩ := coords h
  intro I J
  rw [hu,eqn_smul,e,mul_zero]

section

variable {g : G ⟶ Target n ι} {A B : Type} [CommRing A] [CommRing B]

lemma Closed.local_minors (h : Closed g) [IsLocalRing A] (x : G.pt A) :
    ∃ M, PSpace.Rep (g.pt x) (minors M) := by
  have r := (PSpace.hasCoords_pull_X g).rep x
  obtain ⟨I,hi⟩ := r.unimod.exists_isUnit
  obtain ⟨M,u,e⟩ := recover _ I (h.valid.eval x.eval I) hi
  rw [e] at r
  refine ⟨M, ?_⟩
  change PSpace.Rep _ (u • minors M) at r
  simpa using r.unit_smul u⁻¹

lemma Closed.of_matrix (h : Closed g) (M : Matrix (Fin n) ι A)
    (hu : PSpace.Unimod (minors M)) :
    ∃ x : G.pt A, PSpace.Rep (g.pt x) (minors M) := by
  have r := PSpace.rep_ofVec _ hu
  obtain ⟨k,hk⟩ := h.lift _ (of_coords r.hasCoords fun I J => by
    rw [← eqn_map,eqn_minors,map_zero])
  have e : g.pt ⟨k⟩ = PSpace.ofVec (minors M) hu := pt.ext hk
  exact ⟨⟨k⟩,e.symm ▸ r⟩

lemma Closed.lifting (h : Closed g) [IsLocalRing A] (p : B →+* A)
    [IsLocalHom p] (hp : Surjective p) (x : G.pt A) :
    ∃ y : G.pt B, y.map p = x := by
  have := h.immersion
  obtain ⟨M,r⟩ := h.local_minors x
  let N := M.map (invFun p)
  have e : N.map p = M := Matrix.ext fun _ _ => rightInverse_invFun hp _
  have em (I) : p (minors N I) = minors M I := by rw [minors_map,e]
  obtain ⟨I,hi⟩ := r.unimod.exists_isUnit
  rw [← em,isUnit_map_iff] at hi
  obtain ⟨y,s⟩ := h.of_matrix N (PSpace.unimod_of_isUnit hi)
  refine ⟨y,g.pt_injective ?_⟩
  rw [pt.pt_map, (s.map p).eq_iff r]
  exact ⟨1,(one_smul _ _).trans (funext em)⟩

end

variable {g : G ⟶ Target n ι}

open CategoryTheory.Limits

lemma Closed.proj [Finite ι] (h : Closed g) (π : G ⟶ Sp ℤ) :
    IsProjective π := by
  have h' : IsClosedImmersion (prod.lift π g ≫ prod.snd) := by
    rw [prod.lift_snd]; exact h.immersion
  have : Mono (prod.snd : Sp ℤ ⨯ Target n ι ⟶ _) :=
    ⟨fun _ _ e => prod.hom_ext (specZIsTerminal.hom_ext ..) e⟩
  exact ⟨_,inferInstance,g,IsClosedImmersion.of_comp _ prod.snd⟩

lemma Closed.smooth [Finite ι] (h : Closed g) (π : G ⟶ Sp ℤ) :
    Smooth π := by
  have := h.proj π
  have := IsProjective.isProper π
  rw [Hom.smooth_iff_forall_smoothAt]
  intro x
  refine Hom.coord_empty.mp (Hom.Coord.of_lift Empty.elim (π.fpAt x) ?_)
  intro _ _ _ _ _ _ p _ hp _ _ a _ _ _ _
  obtain ⟨b,hb⟩ := h.lifting p hp a
  exact ⟨b,hb,pt.ext (specZIsTerminal.hom_ext ..),fun i => i.elim⟩

variable {E : SheafM X} {v : ι → E.Raw}

lemma global_plucker (he : E.VBOfRank n) (hv : ∀ i, E.RegOn Set.univ (v i))
    (hs : ∀ x, Submodule.span (X.𝒪 x) (Set.range fun i => v i x) = ⊤) :
    ∃ (L : X.Line) (p : Coord n ι → X.Raw), L.Generates p ∧
      ∀ x, Plucker (fun i => p i x) (fun i => v i x) := by
  let b x := (he.exists_basis x).some
  obtain ⟨L,hL⟩ := ModSh.exists_lineBundle_regAt (M := E.exterior n)
    (fun x => (Wedge.volume (b x)).symm) fun x =>
      (he.exterior_top x).reindex (Equiv.ofUnique _ _)
  refine ⟨L,fun I x => (b x).det (fun a => v (I a) x),⟨?_,?_⟩,
    fun x => ⟨b x,1,(one_smul _ _).symm⟩⟩
  · intro I x
    simp_rw [hL, ← Wedge.volume_wedge,LinearEquiv.symm_apply_apply]
    exact ModSh.regAt_wedge E (fun a => hv (I a) trivial)
  · intro x
    have := (he.vb x).free
    have := (he.vb x).fpAt.finitePresentation
    obtain ⟨κ,a,c,hc⟩ := Module.exists_basis_of_span_of_flat _ (hs x)
    let e := c.indexEquiv (b x)
    refine ⟨a ∘ e.symm, ?_⟩
    simpa [comp_def,hc] using (b x).isUnit_det (c.reindex e)

abbrev p (g : G ⟶ Target n ι) (x : G) (i : Coord n ι) : G.𝒪 x := pt g i x

lemma Closed.classify (h : Closed g) (he : E.VBOfRank n)
    (hv : ∀ i, E.RegOn Set.univ (v i))
    (hs : ∀ x, Submodule.span (X.𝒪 x) (Set.range fun i => v i x) = ⊤) :
    ∃ f : X ⟶ G, ∀ x, Plucker (f.map𝒪 x ∘ p g (f x)) (fun i => v i x) := by
  obtain ⟨L,a,ha,he⟩ := global_plucker he hv hs
  have heqn (I J) : eqn a I J = 0 := by
    funext x
    exact (eqn_map a I J (Pi.evalRingHom X.𝒪 x)).trans ((he x).eqn_zero I J)
  obtain ⟨f,hf⟩ := h.lift _ (of_coords ha.hasCoords heqn)
  refine ⟨f,fun x => ?_⟩
  obtain ⟨u,hu⟩ := coords ha.hasCoords
  let ux : (X.Os x)ˣ := Units.map (Pi.evalRingHom X.𝒪 x).toMonoidHom u
  have ee : f.map𝒪 x ∘ p g (f x) = ux.val • fun i => a i x := by
    rw [← hf] at hu
    funext i
    have := congrFun hu i
    rw [pt,Hom.comp_rawMap] at this
    exact congrFun this x
  rw [ee]
  exact (he x).smul _

lemma pivot (g : G ⟶ Target n ι) (x : G) : ∃ I, IsUnit (p g x I) :=
  (PSpace.generates_pull_X g).exists_isUnit x

section
variable (g)

def observe (I : Coord n ι) (a : Fin n) :
    (G.𝒪.free ι).Hom (g.lineMap (PSpace.O1 (Coord n ι))).toMod :=
  ModSh.HomRegOn.hom (f := fun x => Finsupp.linearCombination (G.𝒪 x) (cr (p g x) I a))
    (ModSh.homRegOn_linearCombination fun i x _ =>
      (PSpace.generates_pull_X g).reg (update I a i) x)

def kernel : (G.𝒪.free ι).Sub :=
  ⨅ I, ⨅ a, (observe g I a).ker

abbrev taut := (kernel g).quotient

def classes (i : ι) : (taut g).Raw :=
  (kernel g).mkQ.rawMap fun _ => Finsupp.single i 1

variable [Finite ι]

lemma mem_kernel (x : G) (z) :
    z ∈ kernel g x ↔
      ∀ I a, Finsupp.linearCombination (G.𝒪 x) (cr (p g x) I a) z = 0 := by
  simp_rw [kernel,ModSh.Sub.iInf_stalk,Submodule.mem_iInf]
  rfl

end

variable [Finite ι]

lemma Closed.taut_basis (h : Closed g) (x : G) (I : Coord n ι) (hi : IsUnit (p g x I)) :
    ∃ b : Module.Basis (Fin n) (G.𝒪 x) (taut g x), ∀ a, b a = classes g (I a) x := by
  obtain ⟨A,u,e⟩ := recover _ I (h.valid.eval (Pi.evalRingHom G.𝒪 x) I) hi
  change p g x = _ at e
  have hp : Plucker (p g x) A.col := e.symm ▸ plucker_cols A u
  obtain ⟨b,hb⟩ := hp.basis hi
  let f := Finsupp.linearCombination (G.𝒪 x) A.col
  have hf (i) : f (Finsupp.single i 1) = A.col i := by simp [f]
  have surj : Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [hb i]
    exact ⟨_,hf (I i)⟩
  have ker : kernel g x = LinearMap.ker f := by
    ext z
    rw [mem_kernel,LinearMap.mem_ker]
    exact (hp.relations (RingHom.id _) (p g x) f hi hf z).symm
  let e : taut g x ≃ₗ[G.𝒪 x] (Fin n → G.𝒪 x) :=
    (Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective surj)
  refine ⟨b.map e.symm,fun a => ?_⟩
  rw [Module.Basis.map_apply, hb,LinearEquiv.symm_apply_eq]
  exact (hf _).symm

lemma Closed.rank (h : Closed g) : (taut g).VBOfRank n := by
  intro x
  obtain ⟨I,hi⟩ := pivot g x
  refine ModSh.freeAt_iff_basis.mpr ⟨fun a => classes g (I a),
    fun a => (kernel g).mkQ.regAt (G.𝒪.free_regAt_single_one x _), ?_⟩
  exact (((PSpace.generates_pull_X g).reg I x).eventually_isUnit hi).mono
    fun y => h.taut_basis y I

lemma Closed.bc (h : Closed g) (hv : ∀ i, E.RegOn Set.univ (v i))
    (f : X ⟶ G)
    (hp : ∀ x, Plucker (f.map𝒪 x ∘ p g (f x)) (fun i => v i x)) :
    ∃ u : ModSh.Map f.map𝒪 (taut g) E, u.IsBC := by
  let s (i : ι) : (G.𝒪.free ι).Raw := fun _ => Finsupp.single i 1
  have fr : OnFrame s Set.univ :=
    ⟨fun i x _ => G.𝒪.free_regAt_single_one x i,fun x _ => ⟨Finsupp.basisSingleOne,by simp [s]⟩⟩
  obtain ⟨u,hu⟩ := fr.exists_map (f := f) (Set.subset_univ _) hv
  have hker (x : X) : LinearMap.ker ((kernel g).mkQ (f x)) ≤ LinearMap.ker (u x) := by
    obtain ⟨I,hi⟩ := pivot g (f x)
    intro z hz
    change z ∈ (kernel g).mkQ.ker _ at hz
    rw [ModSh.Sub.ker_mkQ,mem_kernel] at hz
    exact ((hp x).relations _ _ _ (hi.map _) (fun i => congrFun (hu i) x) z).mpr
      fun J a => by rw [hz,map_zero]
  obtain ⟨a,rfl⟩ := exists_desc (kernel g).mkQ_surjective u hker
  refine ⟨a,fun x => ?_⟩
  obtain ⟨I,hi⟩ := pivot g (f x)
  obtain ⟨b,hb⟩ := h.taut_basis _ _ hi
  obtain ⟨c,hc⟩ := (hp x).basis (hi.map _)
  refine IsBC.of_basis b c _ (fun j => ?_)
  rw [hb,hc]
  exact congrFun (hu _) x

end Grass

/-! ## Generating K-theory -/

namespace Grass

open CategoryTheory.Limits Scheme

variable {X : Scheme.{0}} {E : SheafM X}

def Lifts (x : K0 X) :=
  ∃ (G : Scheme.{0}) (π : G ⟶ Sp ℤ), Smooth π ∧ IsProjective π ∧
    ∃ (f : X ⟶ G) (y : K0 G), K0.pull f y = x

namespace Lifts

lemma add {x y : K0 X} (hx : Lifts x) (hy : Lifts y) : Lifts (x+y) := by
  obtain ⟨G,a,_,_,f,u,rfl⟩ := hx
  obtain ⟨H,b,_,_,g,v,rfl⟩ := hy
  refine ⟨pullback a b,pullback.fst _ _ ≫ a, inferInstance,inferInstance,
    pullback.lift f g (specZIsTerminal.hom_ext ..),
    K0.pull (pullback.fst _ _) u + K0.pull (pullback.snd _ _) v, ?_⟩
  rw [map_add, ← K0.pull_comp, ← K0.pull_comp, pullback.lift_fst,pullback.lift_snd]

lemma neg {x : K0 X} (hx : Lifts x) : Lifts (-x) := by
  obtain ⟨G,a,hs,hp,f,u,rfl⟩ := hx
  exact ⟨_,_,hs,hp,f,-u,map_neg ..⟩

lemma zero : Lifts (0 : K0 X) :=
  ⟨Sp ℤ,𝟙 _,inferInstance,inferInstance,specZIsTerminal.from X,0,map_zero _⟩

lemma twist_pr {x : K0 X} (hx : Lifts x) {ι : Type} [Finite ι] (g : X ⟶ PSpace ι)
    (A : (PSpace ι).Line) :
    Lifts (K0.twist (g.lineMap A) x) := by
  obtain ⟨G,a,_,_,f,u,rfl⟩ := hx
  refine ⟨G ⨯ PSpace ι, prod.fst ≫ a, inferInstance,inferInstance,prod.lift f g,
    K0.twist (Scheme.Hom.lineMap prod.snd A) (K0.pull prod.fst u), ?_⟩
  rw [K0.pull_twist, ← MonoidHom.comp_apply, ← Hom.comp_lineMap,
    ← K0.pull_comp,prod.lift_fst,prod.lift_snd]

lemma generated [CompactSpace X] {n : ℕ} (he : E.VBOfRank n) (hg : E.Generated) :
    Lifts (K0.mk he.vb) := by
  obtain ⟨m,hs⟩ := ModSh.GeneratedOn.finite_genOn hg isCompact_univ (fun x _ => he.vb.ft x)
  obtain ⟨v,hv,hs⟩ := ModSh.genOn_iff_span.mp hs
  obtain ⟨G,g,h⟩ := exists_closed n (Fin m)
  obtain ⟨f,hf⟩ := h.classify he hv fun x => hs x trivial
  obtain ⟨u,hu⟩ := h.bc hv f hf
  exact ⟨G,specZIsTerminal.from G,h.smooth _,h.proj _,f,
    K0.mk h.rank.vb,K0.pull_bc f _ _ hu⟩

lemma constant [CompactSpace X] {S : Scheme.{0}} [IsAffine S] (p : X ⟶ S)
    [IsQuasiProjective p] {n : ℕ} (he : E.VBOfRank n) :
    Lifts (K0.mk he.vb) := by
  obtain ⟨ι,_,g,hg⟩ := IsQuasiProjective.embedding (f := p)
  have hL : (g.lineMap (PSpace.O1 ι)).IsVeryAmple p := ⟨ι,‹_›,g,hg,.refl _⟩
  obtain ⟨m,hm⟩ := (hL.isAmple.eventually_generated he.vb.fp.qc he.vb.ft).exists
  rw [← map_pow] at hm
  let L := PSpace.O1 ι ^ m
  have hb : (E.twist (g.lineMap L)).VBOfRank n := fun x => (he x).twist _
  have h := (generated hb hm).twist_pr g L⁻¹
  rw [map_inv,K0.twist_mk] at h
  refine (show ∀ F F' : SheafM X, F = F' →
      ∀ h h', Lifts (K0.mk (M := F) h) → Lifts (K0.mk (M := F') h')
    from by rintro _ _ rfl _ _; exact id) _ _ ?_ _ _ h
  rw [ModSh.twist_twist,inv_mul_cancel,ModSh.twist_one]

end Lifts
end Grass

section

variable {X : Scheme.{0}}

@[expose] public def rk (E : SheafM X) (x : X) := Module.finrank (X.𝒪 x) (E x)

variable {E : SheafM X}

public lemma rk_pull (he : E.VB) {T : Scheme.{0}} {F : SheafM T} {f : T ⟶ X}
    {u : ModSh.Map f.map𝒪 E F} (hu : u.IsBC) (x : T) :
    rk F x = rk E (f x) := by
  obtain ⟨ι,_,hb⟩ := he (f x)
  let := Fintype.ofFinite ι
  obtain ⟨b⟩ := hb.exists_basis
  exact (Module.finrank_eq_card_basis ((hu x).basis b)).trans
    (Module.finrank_eq_card_basis b).symm

public lemma rk_eventually (he : E.VB) (x : X) :
    ∀ᶠ y in nhds x, rk E y = rk E x := by
  obtain ⟨ι,_,hb⟩ := he x
  let := Fintype.ofFinite ι
  exact hb.eventually.mono fun _ hy =>
    (Module.finrank_eq_card_basis hy.exists_basis.some).trans
      (Module.finrank_eq_card_basis hb.exists_basis.some).symm

public lemma rk_continuous (he : E.VB) : Continuous (rk E) :=
  continuous_iff_continuousAt.mpr fun x => continuousAt_const.congr
    (Filter.EventuallyEq.symm (rk_eventually he x))

end

namespace Grass

open Function Scheme

variable {X : Scheme.{0}}

-- like extension by zero on a clopen: image of multiplication by idempotent
lemma indicator {s : X.Raw} (hs : ∀ x, X.RegAt x s)
    (hsq : ∀ x, (1 - s x) * s x = 0) :
    ∃ E : SheafM X, E.VB ∧ ∀ x,
      (IsUnit (s x) ∧ rk E x = 1) ∨ (s x = 0 ∧ rk E x = 0) := by
  let p : X.𝒪.self.Hom X.𝒪.self :=
    ModSh.HomRegOn.hom (f := fun x => LinearMap.mulLeft (X.𝒪 x) (s x))
      fun x _ _ ht => (hs x).smul ht
  let E := p.range.mod
  let a := p.codRestrict p.range fun _ y => ⟨y,rfl⟩
  suffices ∀ x, E.VBAt x ∧ ((IsUnit (s x) ∧ rk E x = 1) ∨ (s x = 0 ∧ rk E x = 0)) from
    ⟨E,fun x => (this x).1,fun x => (this x).2⟩
  intro x
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (s x) with hu|hu
  · have b : ∀ᶠ y in nhds x, Bijective (a y) := by
      apply ((hs x).eventually_isUnit hu).mono
      intro y hy
      exact ⟨fun _ _ h => hy.mul_left_cancel (congrArg Subtype.val h),
        fun z => z.prop.imp fun _ => Subtype.ext⟩
    exact ⟨(X.𝒪.vb_self x).of_bijective (a.homRegAt x) b,
      Or.inl ⟨hu,(LinearEquiv.ofBijective _ b.self_of_nhds).symm.finrank_eq.trans
        (Module.finrank_self _)⟩⟩
  · have hx := hu.mul_right_eq_zero.mp (hsq x)
    have sub : ∀ᶠ y in nhds x, Subsingleton (E y) := by
      apply ((hs x).eventuallyEq (X.regAt_zero x) hx).mono
      intro y hy
      suffices ∀ z : E y, z = 0 from ⟨fun _ _ => (this _).trans (this _).symm⟩
      intro z
      obtain ⟨u,hu⟩ := z.prop
      refine Subtype.ext (hu.symm.trans ?_)
      change s y * (show X.Os y from u) = 0
      rw [hy, Pi.zero_apply, zero_mul]
    have := sub.self_of_nhds
    exact ⟨ModSh.vbAt_of_subsingleton sub, Or.inr ⟨hx,Module.finrank_eq_zero_of_subsingleton ..⟩⟩

lemma exists_char (v : X → Bool) (hv : ∀ x, ∀ᶠ y in nhds x, v y = v x) :
    ∃ f : X ⟶ Sp (Bool → ℤ), ∀ a x, f.spCoord a x = a (v x) := by
  refine (Hom.exists_spCoord (X := X) (R := Bool → ℤ)
    (RingHom.pi fun x => (Int.castRingHom (X.Os x)).comp (Pi.evalRingHom _ (v x))) ?_).imp (fun f hf a x => by rw [hf]; rfl)
  · intro a x _
    refine (X.regAt_𝒪.mp ((X.regAt_one x).to𝒪.zsmul (a (v x)))).congr ?_
    apply (hv x).mono
    intro y hy
    change a (v x) • (1 : X.Os y) = (a (v y) : X.Os y)
    simp [hy]

lemma bump (v : X → Bool) (hv : ∀ x, ∀ᶠ y in nhds x, v y = v x) :
    ∃ (E : SheafM X) (he : E.VB), Lifts (K0.mk he) ∧ ∀ x, rk E x = if v x then 1 else 0 := by
  let a : Bool → ℤ := fun b => if b then 1 else 0
  have hs : (1 - Sp.raw a) * Sp.raw a = 0 := by
    rw [← map_one Sp.raw,← map_sub, ← map_mul]
    have e : (1 - a) * a = 0 := by ext b; cases b <;> simp [a]
    rw [e,map_zero]
  obtain ⟨W,hw,h⟩ := indicator (Sp.regAt_raw a) (congrFun hs)
  let p := algebraMap ℤ (Bool → ℤ)
  have sm : Smooth (Sp.map p) :=
    (Sp.smooth_map_iff p).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have : IsFinite (Sp.map p) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨f,hf⟩ := exists_char v hv
  refine ⟨_,pullvb f hw, ⟨_,_,sm,IsProjective.of_finite _,f,_,K0.pull_mk f hw⟩,fun x => ?_⟩
  rw [rk_pull hw (f.map𝒪.isBC_unitMod W)]
  have ee : f.mapOs x (Sp.raw a (f x)) = (a (v x) : X.Os x) := hf a x
  rcases h (f x) with ⟨hu,e⟩ | ⟨hz,e⟩
  · have := ee ▸ hu.map (f.mapOs x)
    rw [e]
    cases hv : v x
    · simp [a,hv] at this
    · rfl
  · rw [hz,map_zero] at ee
    rw [e]
    cases hv : v x
    · rfl
    · simp [a,hv] at ee

lemma vector [CompactSpace X] {S : Scheme.{0}} [IsAffine S] (p : X ⟶ S)
    [IsQuasiProjective p] (E : SheafM X) (he : E.VB) : Lifts (K0.mk he) := by
  obtain ⟨n,hn⟩ := (isCompact_range (rk_continuous he)).finite_of_discrete.bddAbove
  have up (x) : rk E x ≤ n := hn ⟨x,rfl⟩
  clear hn
  obtain ⟨m,low⟩ : ∃ m : ℕ, ∀ x, n ≤ rk E x + m := ⟨n,fun _ => Nat.le_add_left ..⟩
  induction m generalizing E with
  | zero =>
    exact Lifts.constant p (n := n) (ModSh.vbOfRank_iff_vb_finrank.mpr
      ⟨he,fun x => le_antisymm (up x) (low x)⟩)
  | succ m ih =>
    obtain ⟨F,hf,hf',h⟩ := bump (fun x => decide (rk E x < n))
      (fun x => (rk_eventually he x).mono fun y hy => by simp [hy])
    have both (x) : rk (E.prod F) x ≤ n ∧ n ≤ rk (E.prod F) x + m := by
      rw [show rk (E.prod F) x = rk E x + rk F x from (SES.prod E F).rank he hf x, h]
      simp only [decide_eq_true_eq]
      have := up x
      have := low x
      split <;> omega
    have g := ih _ (he.prod hf) (fun x => (both x).1) (fun x => (both x).2)
    have e := K0.relation (SES.prod E F) he (he.prod hf) hf
    simpa [e] using g.add hf'.neg

end Grass

public theorem GrassmannLift.assemblyStep : GrassmannLift where
  lift X _ x := by
    obtain ⟨G,p,hs,hp,f,y,hy⟩ := KGroup.induction (C := Grass.Lifts) x .zero
      (Grass.vector X.π) (fun _ _ => Grass.Lifts.add) (fun _ => Grass.Lifts.neg)
    have := IsProjective.isProper p
    have : IsSFT p := .mk
    exact ⟨⟨G,p⟩,hs,hp,f,y,hy⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
