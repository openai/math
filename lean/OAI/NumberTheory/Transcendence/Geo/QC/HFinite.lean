module

public import OAI.NumberTheory.Transcendence.Geo.Cx.HBCExact
public import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Data.Int.Interval

/-!
# Finite cohomology of complexes

* `Cx.IsHFinite`, with stability properties including LES over Noetherian rings.
* `Cx.MapDevissage` abstracts stability properties of finiteness or
  base change, for reducing to terms or cohomology sheaves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace Cx

/-- Cohomology finite, with finite support. -/
structure IsHFinite (R : Type*) [CommRing R] (X : Cx) [X.Scalar R] : Prop where
  below : X.HBoundedBelow
  above : X.HBoundedAbove
  finite (i : ℤ) : Module.Finite R (X.H i)

variable {R : Type*} [CommRing R]
variable {X : Cx} {Y : Cx} {Z : Cx} [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma IsHFinite.cofinite (h : X.IsHFinite R) :
    ∀ᶠ i in Filter.cofinite, Subsingleton (X.H i) := by
  obtain ⟨a,ha⟩ := h.below
  obtain ⟨b,hb⟩ := h.above
  apply (Set.finite_Icc a b).subset
  intro i hi
  exact ⟨le_of_not_gt (fun e => hi (ha i e)), le_of_not_gt (fun e => hi (hb i e))⟩

lemma isHFinite_of_cofinite (h : ∀ᶠ i in cofinite, Subsingleton (X.H i))
    (hf : ∀ i, Module.Finite R (X.H i)) : X.IsHFinite R := by
  change Set.Finite {i | ¬Subsingleton (X.H i)} at h
  obtain ⟨a,ha⟩ := h.bddBelow
  obtain ⟨b,hb⟩ := h.bddAbove
  exact ⟨⟨a,fun i hi => of_not_not fun e => hi.not_ge (ha e)⟩,
    ⟨b,fun i hi => of_not_not fun e => hi.not_ge (hb e)⟩,hf⟩

lemma Acyclic.isHFinite (h : X.Acyclic) (R : Type*) [CommRing R] [X.Scalar R] :
    X.IsHFinite R :=
  isHFinite_of_cofinite (.of_forall h) (fun i => have := h i; inferInstance)

namespace IsHFinite

lemma of_surjective (h : X.IsHFinite R) (j : ℤ → ℤ) (hj : Injective j)
    (f : ∀ i, X.H (j i) →ₗ[R] Y.H i) (hf : ∀ i, Surjective (f i)) :
    Y.IsHFinite R :=
  isHFinite_of_cofinite
    ((hj.tendsto_cofinite.eventually h.cofinite).mono fun i hi =>
      have := hi; (hf i).subsingleton)
    (fun i => have := h.finite (j i); Module.Finite.of_surjective _ (hf i))

lemma of_injective [IsNoetherianRing R]
    (h : X.IsHFinite R) (j : ℤ → ℤ) (hj : Injective j)
    (f : ∀ i, Y.H i →ₗ[R] X.H (j i)) (hf : ∀ i, Injective (f i)) :
    Y.IsHFinite R :=
  isHFinite_of_cofinite
    ((hj.tendsto_cofinite.eventually h.cofinite).mono fun i hi =>
      have := hi; (hf i).subsingleton)
    (fun i => have := h.finite (j i); Module.Finite.of_injective _ (hf i))

lemma of_equiv (h : X.IsHFinite R) (j : ℤ → ℤ) (hj : Injective j)
    (e : ∀ i, Y.H i ≃ₗ[R] X.H (j i)) : Y.IsHFinite R :=
  h.of_surjective j hj (fun i => (e i).symm.toLinearMap) (fun i => (e i).symm.surjective)

lemma shift (h : X.IsHFinite R) (n : ℤ) : (X.shift n).IsHFinite R :=
  h.of_equiv (· + n) (add_left_injective _) (fun _ =>
    { shift.HEquiv X rfl with map_smul' := shift.HEquiv_smul rfl })

end IsHFinite

lemma Hom.Qiso.isHFinite_iff {f : X ⟶ₖ Y} (q : f.Qiso) (hf : f.Linear R) :
    X.IsHFinite R ↔ Y.IsHFinite R :=
  ⟨fun h => h.of_surjective _root_.id injective_id (f.HLinear hf) (fun i => (q i).2),
   fun h => h.of_equiv _root_.id injective_id (fun i => .ofBijective (f.HLinear hf i) (q i))⟩

/-! ### Exact sequences -/

variable [IsNoetherianRing R]

lemma finite_middle {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (ex : Exact f g)
    (hA : Module.Finite R A) (hC : Module.Finite R C) : Module.Finite R B := by
  refine Module.Finite.of_exact (f := f) ?_ g.surjective_rangeRestrict
  intro b
  exact (Subtype.ext_iff).trans (ex b)

lemma isHFinite_middle (hX : X.IsHFinite R) (hZ : Z.IsHFinite R)
    {j k : ℤ → ℤ} (hj : Injective j) (hk : Injective k)
    (f : ∀ i, X.H (j i) →ₗ[R] Y.H i) (g : ∀ i, Y.H i →ₗ[R] Z.H (k i))
    (ex : ∀ i, Exact (f i) (g i)) : Y.IsHFinite R := by
  refine isHFinite_of_cofinite ?_ (fun i =>
    finite_middle _ _ (ex i) (hX.finite _) (hZ.finite _))
  filter_upwards [hj.tendsto_cofinite.eventually hX.cofinite,
    hk.tendsto_cofinite.eventually hZ.cofinite] with i hi hi'
  have su : Surjective (f i) := fun y => (ex i y).mp (hi'.elim ..)
  exact su.subsingleton

namespace LES.Linear

variable {f : ∀ i, X.H i →+ Y.H i} {g : ∀ i, Y.H i →+ Z.H i}
  {δ : ∀ ⦃i j : ℤ⦄, i+1 = j → Z.H i →+ X.H j}
  {e : LES f g δ}

lemma left_isHFinite (h : e.Linear R) (hy : Y.IsHFinite R) (hz : Z.IsHFinite R) :
    X.IsHFinite R :=
  isHFinite_middle hz hy (j := (· - 1)) sub_left_injective injective_id
    (fun i => { δ (sub_add_cancel i 1) with map_smul' := h.δ_smul _ })
    (fun i => { f i with map_smul' := h.f_smul i })
    (fun i => e.left (sub_add_cancel i 1))

lemma mid_isHFinite (h : e.Linear R) (hx : X.IsHFinite R) (hz : Z.IsHFinite R) :
    Y.IsHFinite R :=
  isHFinite_middle hx hz injective_id injective_id
    (fun i => { f i with map_smul' := h.f_smul i })
    (fun i => { g i with map_smul' := h.g_smul i })
    e.mid

lemma right_isHFinite (h : e.Linear R) (hx : X.IsHFinite R) (hy : Y.IsHFinite R) :
    Z.IsHFinite R :=
  isHFinite_middle hy hx injective_id (k := (· + 1)) (add_left_injective _)
    (fun i => { g i with map_smul' := h.g_smul i })
    (fun _ => { δ rfl with map_smul' := h.δ_smul _ })
    (fun _ => e.right rfl)

end LES.Linear

namespace ShortExact

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

lemma left_isHFinite (e : ShortExact f g) (hf : f.Linear R) (hg : g.Linear R)
    (hY : Y.IsHFinite R) (hZ : Z.IsHFinite R) : X.IsHFinite R :=
  (e.linear_les hf hg).left_isHFinite hY hZ

lemma mid_isHFinite (e : ShortExact f g) (hf : f.Linear R) (hg : g.Linear R)
    (hX : X.IsHFinite R) (hZ : Z.IsHFinite R) : Y.IsHFinite R :=
  (e.linear_les hf hg).mid_isHFinite hX hZ

lemma right_isHFinite (e : ShortExact f g) (hf : f.Linear R) (hg : g.Linear R)
    (hX : X.IsHFinite R) (hY : Y.IsHFinite R) : Z.IsHFinite R :=
  (e.linear_les hf hg).right_isHFinite hX hY

end ShortExact

lemma fiber.isHFinite (f : X ⟶ₖ Y) [Fact (f.Linear R)]
    (hx : X.IsHFinite R) (hy : Y.IsHFinite R) : (fiber f).IsHFinite R :=
  linear_les.left_isHFinite hx hy

lemma finite_H_of_finite_term {i : ℤ} (h : Module.Finite R (X.E i)) :
    Module.Finite R (X.H i) := by
  let M : Submodule R (X.E i) :=
    { carrier := {x | X.Cycle x}
      add_mem' := Cycle.add
      zero_mem' := cycle_zero
      smul_mem' := fun r _ hx => Cycle.smul r hx }
  let f : M →ₗ[R] X.H i :=
    { toFun x := X.cl x
      map_add' x y := cl_add x.2 y.2
      map_smul' r x := cl_smul r x.2 }
  exact Module.Finite.of_surjective f fun x => by
    obtain ⟨a,ha,rfl⟩ := cl_surj x
    exact ⟨⟨a,ha⟩,rfl⟩

lemma isHFinite_of_terms (lo : X.BoundedBelow) (hi : X.BoundedAbove)
    (h : ∀ i, Module.Finite R (X.E i)) : X.IsHFinite R :=
  ⟨lo.hBoundedBelow, hi.hBoundedAbove, fun _ => finite_H_of_finite_term (h _)⟩

omit [IsNoetherianRing R]

lemma IsHFinite.prod (hx : X.IsHFinite R) (hy : Y.IsHFinite R) : (X.prod Y).IsHFinite R := by
  apply isHFinite_of_cofinite
  · filter_upwards [hx.cofinite, hy.cofinite] with i h h'
    exact (prod.HEquiv X Y i).injective.subsingleton
  intro i
  let e : (X.prod Y).H i ≃ₗ[R] (X.H i × Y.H i) :=
    { prod.HEquiv X Y i with
      map_smul' := fun c x => Prod.ext (prod.linear_π₁.H_smul c x) (prod.linear_π₂.H_smul c x) }
  have hx' := hx.finite i
  have := hy.finite i
  exact Module.Finite.equiv e.symm

lemma pi.isHFinite {ι : Type*} [Finite ι] {C : ι → Cx}
    [∀ i, (C i).Scalar R] (h : ∀ i, (C i).IsHFinite R) : (pi C).IsHFinite R := by
  apply isHFinite_of_cofinite
  · filter_upwards [eventually_all.mpr (fun i => (h i).cofinite)] with i hi
    exact (pi.HEquiv C i).injective.subsingleton
  intro i
  let e : (pi C).H i ≃ₗ[R] ∀ j, (C j).H i :=
    { pi.HEquiv C i with map_smul' := fun c x => funext fun j => (pi.linear_π j).H_smul c x }
  have hc (j) := (h j).finite i
  exact Module.Finite.equiv e.symm

variable {S : Type*} [CommRing S] {σ : R →+* S}

lemma _root_.OAI.NumberTheory.Transcendence.IsBC.subsingleton_target {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    {f : M → N} (h : IsBC σ f) [Subsingleton M] : Subsingleton N :=
  letI := σ.toAlgebra
  h.equiv.surjective.subsingleton

lemma Hom.HBC.isHFinite {W : Cx} [W.Scalar S] {f : X ⟶ₖ W}
    (hf : f.HBC σ) (h : X.IsHFinite R) : W.IsHFinite S :=
  isHFinite_of_cofinite
    (h.cofinite.mono fun i _ => (hf.isBC i).subsingleton_target)
    (fun i => have := h.finite i; (hf.isBC i).finite)

end Cx
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Cx

universe u v
variable {A B : Type*} [CommRing A] [CommRing B]

-- The universe of the structure involves a max; deliberate independent universes.

/-- A dévissage predicate on semilinear morphisms of complexes: stable under
quasi-isomorphisms, holds on acyclics, and extension-closed.
For connecting this to base change see `MapDevissage.ForBC`. -/
structure MapDevissage (σ : A →+* B) where
  good {X : Cx.{u}} {Y : Cx.{v}} [X.Scalar A] [Y.Scalar B] (f : X ⟶ₖ Y) : Prop
  zero {X : Cx.{u}} {Y : Cx.{v}} [X.Scalar A] [Y.Scalar B] {f : X ⟶ₖ Y}
    (hf : f.Semilinear σ) (hx : X.Acyclic) (hy : Y.Acyclic) : good f
  iff_qiso {X X' : Cx.{u}} {Y Y' : Cx.{v}}
    [X.Scalar A] [X'.Scalar A] [Y.Scalar B] [Y'.Scalar B]
    {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'} {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'}
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) (ha : a.Linear A) (hb : b.Linear B)
    (qa : a.Qiso) (qb : b.Qiso) (w : b.comp f = g.comp a) : good f ↔ good g
  short {X Y Z : Cx.{u}} {X' Y' Z' : Cx.{v}}
    [X.Scalar A] [Y.Scalar A] [Z.Scalar A]
    [X'.Scalar B] [Y'.Scalar B] [Z'.Scalar B]
    {f : X ⟶ₖ X'} {g : Y ⟶ₖ Y'} {h : Z ⟶ₖ Z'}
    {i : X ⟶ₖ Y} {p : Y ⟶ₖ Z} {i' : X' ⟶ₖ Y'} {p' : Y' ⟶ₖ Z'}
    (e : ShortExact i p) (e' : ShortExact i' p')
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) (hh : h.Semilinear σ)
    (hi : i.Linear A) (hp : p.Linear A) (hi' : i'.Linear B) (hp' : p'.Linear B)
    (wi : i'.comp f = g.comp i) (wp : p'.comp g = h.comp p)
    (hz : good h) : good f ↔ good g

variable {σ : A →+* B}

namespace MapDevissage

def hFinite (σ : A →+* B) [IsNoetherianRing A] : MapDevissage σ where
  good {X} _ _ _ _ := X.IsHFinite A
  zero _ hx _ := hx.isHFinite _
  iff_qiso _ _ ha _ qa _ _ := qa.isHFinite_iff ha
  short e _ _ _ _ hi hp _ _ _ _ hz :=
    ⟨fun hx => e.mid_isHFinite hi hp hx hz, fun hy => e.left_isHFinite hi hp hy hz⟩

lemma inlExact (X : Cx) (Y : Cx) : ShortExact (prod.inl X Y) (prod.π₂ X Y) where
  inj _ _ _ e := congrArg prod.fst e
  exact _ z := ⟨fun e => ⟨prod.fst z, prod.ext rfl e.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩
  surj _ y := ⟨prod.mk 0 y,rfl⟩

variable {X Y : Cx.{u}} {X' Y' : Cx.{v}}
  [X.Scalar A] [Y.Scalar A] [X'.Scalar B] [Y'.Scalar B]
  {f : X ⟶ₖ X'} {g : Y ⟶ₖ Y'}

lemma prodSemi (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    (prod.map f g).Semilinear σ :=
  fun i c z => prod.ext (hf i c (prod.fst z)) (hg i c (prod.snd z))

lemma prodGood (P : MapDevissage σ)
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) (pf : P.good f) (pg : P.good g) :
    P.good (prod.map f g) :=
  (P.short (inlExact ..) (inlExact ..) hf (prodSemi hf hg) hg
    prod.linear_inl prod.linear_π₂ prod.linear_inl prod.linear_π₂ (by
      ext i x : 1
      exact prod.ext rfl (map_zero (g.f i)).symm) rfl pg).mp pf

def hbc (flat : σ.Flat) : MapDevissage σ where
  good f := f.HBC σ
  zero := Hom.hbc_of_acyclic
  iff_qiso := Hom.hbc_iff_square
  short e e' hf hg _ i p j q a b h :=
    ⟨fun f => e.mid_hbc e' flat i p j q a b f hg h, fun g => e.left_hbc e' flat i p j q a b hf g h⟩

/-- To apply coherent base change: the dévissage predicate need only hold
in the HBC case with flatness of either the base change or all source
cohomology groups. -/
def ForBC (P : MapDevissage.{u,v} σ) : Prop :=
  ∀ {X : Cx.{u}} {Y : Cx.{v}} [X.Scalar A] [Y.Scalar B] {f : X ⟶ₖ Y},
    f.HBC σ → (σ.Flat ∨ ∀ i, Module.Flat A (X.H i)) → P.good f

lemma forBC_hbc (flat : σ.Flat) : (hbc flat).ForBC :=
  fun h _ => h

end MapDevissage

end OAI.NumberTheory.Transcendence.Cx
