module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableTelescope
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Prism
public import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # A ring K-theory input for rational motives

Interface between the ring-theoretic and motivic sides of a Tate motive
calculation. Must prove `HasRingKModel` (assembly). In brief: we will make
a presheaf of complexes that satisfies affine homotopy and excision
properties (on smooth rings); receives, strictly functorially, a
telescope of rational chains on classifying spaces; has operators
parametrized by the reduced multiplicative group with a Bass splitting
property; and whose values on totally imaginary number fields satisfy a
finiteness and rank bound in degrees ≥ 2.

Indexing: "degree n" on the K-theory side is cohomological degree -n.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory
open Cx Stable

section

variable {R S : Type} [CommRing R] [CommRing S]

/-- The canonical unit in a Laurent polynomial ring. -/
def laurentUnit (R : Type) [CommRing R] : (LaurentPolynomial R)ˣ :=
  (LaurentPolynomial.isUnit_T 1).unit

@[simp] lemma val_laurentUnit (R : Type) [CommRing R] :
    (laurentUnit R).val = LaurentPolynomial.T 1 := rfl

namespace Stable

/-- Multiplication as a functor of single-object categories. -/
def mulFunctor (G : Type*) [CommMonoid G] :
    SingleObj G × SingleObj G ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map f := (f.1 : G) * (f.2 : G)
  map_id _ := mul_one (1 : G)
  map_comp f g := mul_mul_mul_comm (g.1 : G) f.1 g.2 f.2

variable {G : Type} [CommMonoid G]

/-- The edge at u, minus the edge at 1. -/
def reducedEdge (u : G) : (Chains G).E (-1) :=
  SC.edge (SingleObj.toEnd G u) - SC.edge (SingleObj.toEnd G 1)

lemma reducedEdge_one : reducedEdge (1 : G) = 0 := sub_self _

lemma cycle_reducedEdge (u : G) : (Chains G).Cycle (reducedEdge u) :=
  (SC.cycle_edge _).sub (SC.cycle_edge _)

lemma chainsMap_reducedEdge {J : Type} [CommMonoid J] (φ : G →* J) (u : G) :
    (chainsMap φ).f _ (reducedEdge u) = reducedEdge (φ u) := by
  rw [chainsMap, reducedEdge, map_sub, SC.barMap_edge, SC.barMap_edge, reducedEdge,
      ← φ.map_one]
  rfl

lemma cl_reducedEdge (u : G) :
    (Chains G).cl (reducedEdge u) = SC.edgeClass (SingleObj.toEnd G u) := by
  rw [reducedEdge, cl_sub (SC.cycle_edge _) (SC.cycle_edge _)]
  change _ - SC.edgeClass (𝟙 (SingleObj.star G)) = _
  rw [SC.edgeClass_id, sub_zero]
  rfl

/-- Multiplication by the reduced edge. -/
def barLoop (u : G) : (Chains G).shift 1 ⟶ Chains G where
  f i := ((SC.barPair (mulFunctor G)).f (show -1 + (i+1) = i by omega)
    (reducedEdge u)).comp shift.val
  comm {i j} h x := by
    dsimp only [AddMonoidHom.comp_apply]
    rw [Pairing.leibniz _ _ rfl (show i+1+1=j+1 by omega) h, (cycle_reducedEdge u).d_zero, AddMonoidHom.map_zero]
    simp

abbrev barMul (G : Type) [CommMonoid G] : Pairing (Chains G) (Chains G) (Chains G) :=
  SC.barPair (mulFunctor G)

lemma barMul_maps {J : Type} [CommMonoid J] (φ : G →* J) :
    (barMul G).Maps (barMul J) (chainsMap φ) (chainsMap φ) (chainsMap φ) := by
  refine SC.barPair_maps _ _ φ.toFunctor φ.toFunctor φ.toFunctor ?_
  exact Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (φ.map_mul f.1 f.2))

lemma barMul_assoc :
    (barMul G).Assoc (barMul G) (barMul G) (barMul G) := by
  refine SC.barPair_assoc _ _ _ _ ?_
  exact Functor.hext (fun _ ↦ rfl)
    (fun _ _ f ↦ heq_of_eq (mul_assoc (f.1.1 : G) f.1.2 f.2))

lemma barMul_flip : (barMul G).flip = barMul G := by
  rw [barMul, SC.barPair_flip]
  exact congrArg SC.barPair
    (Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (mul_comm (f.2 : G) f.1)))

lemma mulFunctor_left (x : SingleObj G) :
    CategoryTheory.Prod.sectR x (SingleObj G) ⋙ mulFunctor G = 𝟭 _ :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (one_mul (f : G)))

lemma mulFunctor_right (x : SingleObj G) :
    CategoryTheory.Prod.sectL (SingleObj G) x ⋙ mulFunctor G = 𝟭 _ :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (mul_one (f : G)))

lemma barMul_vertex_left {i : ℤ} (x : SingleObj G) (c : (Chains G).E i) :
    (barMul G).f (zero_add i) (SC.vertex x) c = c := by
  rw [barMul, SC.barPair_vertex_left, mulFunctor_left, SC.barMap_id]
  rfl

lemma barMul_vertex_right {i : ℤ} (c : (Chains G).E i) (x : SingleObj G) :
    (barMul G).f (add_zero i) c (SC.vertex x) = c := by
  rw [barMul, SC.barPair_vertex_right, mulFunctor_right, SC.barMap_id]
  rfl

lemma barLoop_f (u : G) {i : ℤ} (x : ((Chains G).shift 1).E i) :
    (barLoop u).f i x = (barMul G).f (by omega) (reducedEdge u) (shift.val x) := rfl

lemma barLoop_vertex (u : G) (x : SingleObj G) :
    (barLoop u).f (-1) (shift.mk (show -1+1=0 by decide) (SC.vertex x)) = reducedEdge u :=
  barMul_vertex_right _ _

lemma barLoop_one : barLoop (1 : G) = 0 := by
  refine Hom.ext fun i x ↦ ?_
  rw [barLoop_f, reducedEdge_one, AddMonoidHom.map_zero]
  rfl

lemma barLoop_natural {J : Type} [CommMonoid J] (φ : G →* J) (u : G) :
    barLoop u ≫ chainsMap φ = (chainsMap φ).shift 1 ≫ barLoop (φ u) := by
  refine Hom.ext fun i x ↦ ?_
  simp only [Cx.comp_f, AddMonoidHom.comp_apply, barLoop_f, Hom.val_shift]
  rw [barMul_maps φ _ _ _, chainsMap_reducedEdge]

end Stable

/-! ## The chain-level data -/

structure RingKData where
  K : CommRingCat.{0} ⥤ Cx.{0}
  [rational : ScalarF ℚ K]
  /-- Comparison map from chains on the GL telescope. -/
  traceGL : TelGL ⟶ K
  /-- Reduced loop operation, compatible with the corresponding operation
  on chains on the units. -/
  loop {R : Type} [CommRing R] (u : Rˣ) :
    (K.obj (.of R)).shift 1 ⟶ K.obj (.of R)

namespace RingKData
attribute [instance] rational

variable (M : RingKData)

abbrev obj (R : Type) [CommRing R] : Cx := M.K.obj (.of R)

abbrev map (f : R →+* S) : M.obj R ⟶ M.obj S :=
  M.K.map (CommRingCat.ofHom f)

lemma map_id : M.map (RingHom.id R) = 𝟙 _ :=
  M.K.map_id _

lemma map_comp {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S) :
    M.map (g.comp f) = M.map f ≫ M.map g :=
  M.K.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- Comparison from chains on units, via GL stage 0. -/
def unitTrace : UnitsChains ⟶ M.K :=
  unitsToGL ≫ intoTelGL 0 ≫ M.traceGL

lemma unitTrace_eq :
    M.unitTrace = unitsToTelTor ≫ telDiagonal ≫ M.traceGL := by
  rw [unitTrace, ← Category.assoc, ← Category.assoc, unitsToTelTor_telDiagonal]

abbrev tau (R : Type) [CommRing R] : TelGL.obj (.of R) ⟶ M.obj R :=
  M.traceGL.app (.of R)

abbrev eta (R : Type) [CommRing R] : Chains Rˣ ⟶ M.obj R :=
  M.unitTrace.app (.of R)

lemma tau_nat (f : R →+* S) :
    TelGL.map (CommRingCat.ofHom f) ≫ M.tau S = M.tau R ≫ M.map f :=
  M.traceGL.naturality _

lemma eta_nat (f : R →+* S) :
    chainsMap (Units.map f.toMonoidHom) ≫ M.eta S = M.eta R ≫ M.map f :=
  M.unitTrace.naturality (CommRingCat.ofHom f)

def one (R : Type) [CommRing R] : (M.obj R).H 0 :=
  (M.eta R).H 0 (Stable.point Rˣ)

def kum (u : Rˣ) : (M.obj R).H (-1) :=
  (M.eta R).H (-1) ((Chains Rˣ).cl (reducedEdge u))

lemma kum_edge (u : Rˣ) :
    M.kum u = (M.eta R).H (-1) (SC.edgeClass (SingleObj.toEnd _ u)) := by
  rw [kum, cl_reducedEdge]

/-- Bass map for the Laurent polynomial ring. -/
def bass (R : Type) [CommRing R] :
    (M.obj R).shift 1 ⟶ M.obj (LaurentPolynomial R) :=
  (M.map LaurentPolynomial.C).shift 1 ≫ M.loop (laurentUnit R)

/-- Map between localization cones. -/
def away (f : R →+* S) (a : R) :
    cone (M.map (BG.toD a)) ⟶ cone (M.map (BG.toD (f a))) :=
  cone.map (M.map f) (M.map (Localization.awayMap f a)) (by
    change M.map f ≫ M.map (BG.toD (f a)) = M.map (BG.toD a) ≫ _
    rw [← map_comp, ← map_comp]
    congr 1
    symm
    exact RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Localization.awayMap,
        IsLocalization.Away.map, BG.toD, IsLocalization.map_eq])

end RingKData

/-! ## Interface -/

open NumberField

/-- Input to rational motive calculation.

* Use `M.K`, `M.traceGL`, `M.unitTrace` at functor level.
* Use `M.obj`, `M.map`, `M.tau`, `M.eta` for evaluation at rings and ring homs.
* `M.loop`, `M.bass` for operations.
-/
structure RingKModel extends RingKData where
  -- The telescope comparison
  tau_bijective (A : Type) [CommRing A] {i : ℤ} (h : i ≠ 0) :
    Bijective ((toRingKData.tau A).H i)
  tau_inj_zero (A : Type) [CommRing A] [Nontrivial A] :
    Injective ((toRingKData.tau A).H 0)
  tau_lift {A : Type} [CommRing A] (x : (toRingKData.obj A).H 0) (p : PrimeSpectrum A) :
    ∃ a : A, a ∉ p.asIdeal ∧
      ∃ y, (toRingKData.tau (Localization.Away a)).H 0 y =
        (toRingKData.map (BG.toD a)).H 0 x
  -- Loop compatibility
  loop_one (A : Type) [CommRing A] :
    loop (1 : Aˣ) = 0
  loop_nat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : Aˣ) :
    loop u ≫ toRingKData.map f =
      (toRingKData.map f).shift 1 ≫ loop (Units.map f.toMonoidHom u)
  eta_loop {A : Type} [CommRing A] (u : Aˣ) :
    (toRingKData.eta A).shift 1 ≫ loop u = barLoop u ≫ toRingKData.eta A
  -- Locality conditions
  empty (A : Type) [CommRing A] [Subsingleton A] :
    (toRingKData.obj A).Acyclic
  nis {k : Type} [Field k] {A B : Type} [CommRing A] [CommRing B] {b : k →+* A}
      (sm : b.Smooth) {f : A →+* B} {a : A} (h : BG.Nis a f) :
    (toRingKData.away f a).Qiso
  gal {A B : Type} [CommRing A] [CommRing B] {I : Type} [Fintype I] [Nonempty I]
      {f : A →+* B} {σ : I → B →+* B} (h : BG.Gal f σ) (i : ℤ) :
    Injective ((toRingKData.map f).H i) ∧
      ∀ x, ∃ y, (toRingKData.map f).H i y = ∑ j, (toRingKData.map (σ j)).H i x
  polynomial {k : Type} [Field k] {A : Type} [CommRing A] {b : k →+* A} (sm : b.Smooth) :
    (toRingKData.map (Polynomial.C (R := A))).Qiso
  bass_iso {k : Type} [Field k] {A : Type} [CommRing A] {b : k →+* A} (sm : b.Smooth)
      (i : ℤ) :
    Bijective fun x : _ × _ =>
      (toRingKData.map LaurentPolynomial.C).H i x.1 + (toRingKData.bass A).H i x.2
  -- Field values
  field_neg_one (k : Type) [Field k] :
    Surjective ((toRingKData.eta k).H (-1))
  field_union {k : Type} [Field k] {I : Type} [Nonempty I]
      (F : I → Subfield k) (d : Directed (· ≤ ·) F) (e : ⨆ i, F i = ⊤)
      {n : ℤ} (x : (toRingKData.obj k).H n) :
    ∃ i y, (toRingKData.map (F i).subtype).H n y = x
  borel (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (m : ℕ) (hm : 2 ≤ m) :
    Module.Finite ℚ ((toRingKData.obj k).H (-(m:ℤ))) ∧
      Module.finrank ℚ ((toRingKData.obj k).H (-(m:ℤ))) ≤
        if Even m then 0 else Fintype.card (InfinitePlace k)

/-- Assembly target. -/
def HasRingKModel : Prop := Nonempty RingKModel

lemma RingKData.tau_surj_local (M : RingKData) [IsLocalRing R]
    (h : ∀ (x : (M.obj R).H 0) (p : PrimeSpectrum R), ∃ a : R, a ∉ p.asIdeal ∧
      ∃ y, (M.tau (Localization.Away a)).H 0 y = (M.map (BG.toD a)).H 0 x) :
    Surjective ((M.tau R).H 0) := by
  intro x
  obtain ⟨a, ha, y, hy⟩ := h x ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  obtain ⟨g, hg⟩ := BG.viaD (f := RingHom.id R) (a := a) (IsLocalRing.notMem_maximalIdeal.mp ha)
  refine ⟨(TelGL.map (CommRingCat.ofHom g)).H 0 y, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← comp_H, M.tau_nat, comp_H, AddMonoidHom.comp_apply,
    hy, ← AddMonoidHom.comp_apply, ← comp_H, ← M.map_comp, hg, M.map_id, id_H]
  rfl

end

namespace RingKModel

variable (M : RingKModel) (R : Type) [CommRing R]

lemma tau_injective [Nontrivial R] (i : ℤ) : Injective ((M.tau R).H i) := by
  by_cases hi : i = 0
  · subst i; exact M.tau_inj_zero R
  · exact (M.tau_bijective R hi).1

lemma tau_local [IsLocalRing R] : (M.tau R).Qiso := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact ⟨M.tau_inj_zero R, M.tau_surj_local M.tau_lift⟩
  exact M.tau_bijective R hi

lemma vanishes {i : ℤ} (hi : 0 < i) : Subsingleton ((M.obj R).H i) := by
  have e : Subsingleton ((TelGL.obj (.of R)).E i) :=
    (generalLinear R).tel_isLE i hi
  have h : Subsingleton ((TelGL.obj (.of R)).H i) := by
    constructor
    intro a b
    obtain ⟨x, _, rfl⟩ := cl_surj a
    obtain ⟨y, _, rfl⟩ := cl_surj b
    exact congrArg _ (Subsingleton.elim x y)
  exact (M.tau_bijective R hi.ne').2.subsingleton

lemma eta_zero [IsLocalRing R] : Bijective ((M.eta R).H 0) := by
  rw [RingKData.eta, RingKData.unitTrace, NatTrans.comp_app, unitsToGL_app, NatTrans.comp_app,
    comp_H, comp_H, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp]
  exact ((M.tau_local R 0).comp (bijective_intoTelGL_zero _ _)).comp
    (bijective_chainsMap_zero _)

lemma one_spans [IsLocalRing R] :
    Bijective (fun q : ℚ ↦ q • M.one R) := by
  have b : Bijective (fun q : ℚ ↦ q • Stable.point Rˣ) := by
    refine ⟨LeftInverse.injective
      (g := SC.pointDesc (fun _ ↦ (1:ℚ)) (by intros; rfl)) ?_, point_spans⟩
    intro q
    simp only [map_rat_smul, Stable.point, SC.pointDesc_point, smul_eq_mul, mul_one]
  have w := (M.eta_zero R).comp b
  simpa only [RingKData.one, Function.comp_def, map_rat_smul] using w

variable {R}

lemma kum_mul (u v : Rˣ) : M.kum (u * v) = M.kum u + M.kum v := by
  rw [add_comm]
  have e : SingleObj.toEnd _ (u * v) = SingleObj.toEnd _ v ≫ SingleObj.toEnd _ u := rfl
  rw [M.kum_edge, M.kum_edge, M.kum_edge, e, SC.edgeClass_comp, map_add]

def kumHom (R : Type) [CommRing R] : Additive Rˣ →+ (M.obj R).H (-1) :=
  AddMonoidHom.mk' (fun u => M.kum u.toMul) (fun u v => M.kum_mul u.toMul v.toMul)

lemma kum_pow (u : Rˣ) (n : ℕ) : M.kum (u ^ n) = n • M.kum u :=
  map_nsmul (M.kumHom R) n (Additive.ofMul u)

lemma kum_zpow (u : Rˣ) (n : ℤ) : M.kum (u ^ n) = n • M.kum u :=
  map_zsmul (M.kumHom R) n (Additive.ofMul u)

variable {k : Type} [Field k]

lemma exists_nsmul_kum (x : (M.obj k).H (-1)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u, n • x = M.kum u := by
  obtain ⟨y, rfl⟩ := M.field_neg_one k x
  induction y using SC.edgeClass_induction_single (SingleObj.star kˣ) with
  | zero =>
    exact ⟨1, one_ne_zero, 1, by rw [map_zero, one_smul]; exact (M.kumHom k).map_zero.symm⟩
  | add y z ih jh =>
    obtain ⟨m, hm, u, e⟩ := ih
    obtain ⟨n, hn, v, g⟩ := jh
    refine ⟨m*n, mul_ne_zero hm hn, u^n * v^m, ?_⟩
    rw [map_add, smul_add, mul_smul, smul_comm m n, e, mul_smul, g, M.kum_mul, M.kum_pow, M.kum_pow]
  | edgeClass a q =>
    refine ⟨q.den, q.den_nz, (show kˣ from a) ^ q.num, ?_⟩
    rw [map_rat_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, q.den_mul_eq_num,
      Int.cast_smul_eq_zsmul, M.kum_zpow, M.kum_edge]
    rfl

lemma kum_spans (x : (M.obj k).H (-1)) : ∃ (q : ℚ) (u : kˣ), x = q • M.kum u := by
  obtain ⟨n, hn, u, e⟩ := M.exists_nsmul_kum x
  refine ⟨(n:ℚ)⁻¹, u, ?_⟩
  rw [← e, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]

lemma loop_one_class (u : Rˣ) :
    (M.loop u).H (-1) ((shift.HEquiv _ (show -1+1=0 by decide)).symm (M.one R)) = M.kum u := by
  let z := (shift.HEquiv (Chains Rˣ) (show -1 + 1 = 0 by decide)).symm (Stable.point Rˣ)
  have e : (shift.HEquiv _ (show -1+1=0 by decide)).symm (M.one R) = ((M.eta R).shift 1).H (-1) z := by
    apply (shift.HEquiv _ (show -1 + 1 = 0 by decide)).injective
    rw [Hom.HEquiv_shift]
    simp only [z, AddEquiv.apply_symm_apply]
    rfl
  rw [e, ← AddMonoidHom.comp_apply, ← comp_H, M.eta_loop, comp_H, AddMonoidHom.comp_apply]
  dsimp only [z, Stable.point, SC.point]
  rw [shift.HEquiv_symm_cl _ (SC.cycle_vertex _),
    Hom.H_cl _ ((shift.cycle_mk ..).mpr (SC.cycle_vertex _)), barLoop_vertex]
  rfl

end RingKModel

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
