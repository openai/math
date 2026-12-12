module

public import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubTriple
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-! # Real suspension and the antipode

Splitting supports, the suspension isomorphism (by adjoining ℝ,
with support at 0) and the action of the antipode on local
cohomology of a real vector space at the origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology Function

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (R : Type) [Ring R] {s : Set X} {t : Set Y} {i j : ℤ}

/-! ## Splitting supports -/

lemma subPull_bijective_open (f : C(X, Y)) (h : MapsTo f s t) (ht : IsOpen t)
    (hs : f ⁻¹' t = s) (hf : IsOpenEmbedding f)
    (hc : ∀ y, y ∈ t ∨ y ∈ range f) (i : ℤ) :
    Bijective (subPull R f h i) := by
  apply subPull_bijective_interior R f h hs hf.isEmbedding
  rw [ht.interior_eq, hf.isOpen_range.interior_eq]
  exact hc

lemma subH_univ_subsingleton (i : ℤ) : Subsingleton (subH R (univ : Set X) i) :=
  Cx.fiber.acyclic_iff.mpr (pull_qiso_of_homeo (subVal _) (Homeomorph.Set.univ _).isHomeomorph) i

lemma subPull_zero_of_all (f : C(X, Y)) (h : MapsTo f s t)
    (ha : ∀ x, f x ∈ t) (c : subH R t i) :
    subPull R f h i c = 0 := by
  have := subH_univ_subsingleton (X := X) R i
  have h' : MapsTo f univ t := fun x _ => ha x
  rw [← subForget_subPull R (subset_univ s) f h',
      Subsingleton.elim (subPull R f h' i c) 0, map_zero]

section Split

variable (hs : IsOpen s)
    (f : C(Y, X)) (g : C(Z, X)) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hc : ∀ x, x ∈ s ∨ x ∈ range f ∨ x ∈ range g)
    (hd : range f ∩ range g ⊆ s)

/-- Test lifting across a bigger boundary after excision there. -/
lemma subPull_zero_iff_lift {u : Set X} (h : s ⊆ u)
    (hf : IsEmbedding f) (hr : ∀ y, f y ∈ u)
    (hc : ∀ x ∈ u, x ∈ interior s ∨ x ∈ interior (range f))
    (c : subH R s i) :
    subPull R f (mapsTo_preimage _ s) i c = 0 ↔ c ∈ range (subForget R h i) := by
  rw [← exact_subForget_subPull R h i]
  let l : C(Y, u) := ⟨_, f.continuous.subtype_mk hr⟩
  have hb := subPull_bijective_interior R l (mapsTo_preimage _ (subVal u ⁻¹' s)) rfl
    ((IsEmbedding.of_comp_iff .subtypeVal).mp hf)
    (fun x => by
      rcases hc x x.2 with ho|ho
      · left
        exact preimage_interior_subset_interior_preimage
          (subVal u).continuous (mem_preimage.mpr ho)
      · right
        have hr' : subVal u ⁻¹' range f ⊆ range l := fun x ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩
        exact interior_mono hr' (preimage_interior_subset_interior_preimage
          (subVal u).continuous (mem_preimage.mpr ho))) i
  conv_rhs =>
    rw [← hb.1.eq_iff, map_zero, subPull_comp_apply]
  rfl

include hs hf hg hc hd

private lemma split_aux (a : subH R (f ⁻¹' s) i) :
    ∃! x : subH R s i, subPull R f (mapsTo_preimage _ s) i x = a ∧
      subPull R g (mapsTo_preimage _ s) i x = 0 := by
  let u := s ∪ range g
  have e : s ⊆ u := subset_union_left
  have yz := subPull_zero_iff_lift R g e hg.isEmbedding
    (fun y => .inr (mem_range_self _))
    (by rw [hs.interior_eq, hg.isOpen_range.interior_eq]; exact fun x hx => hx)
    (i := i)
  have b := subPull_bijective_open R f ((mapsTo_preimage _ s).mono_right e)
    (hs.union hg.isOpen_range)
    (Subset.antisymm
      (fun x hx => hx.elim id (fun hx => hd ⟨mem_range_self x, hx⟩))
      (preimage_mono e)) hf
    (fun x => by
      rcases hc x with h|h|h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)) i
  obtain ⟨c, rfl⟩ := b.2 a
  refine ⟨_, ⟨subPull_subForget R f _ e c, (yz _).mpr ⟨c,rfl⟩⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨d,rfl⟩ := (yz _).mp hy'
  rw [subPull_subForget] at hy
  rw [b.1 hy]

/-- Splitting the supports within two open subspaces. -/
lemma bijective_subPull_prod (i : ℤ) :
    Bijective ((subPull R f (mapsTo_preimage _ s) i).prod
               (subPull R g (mapsTo_preimage _ s) i)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact (split_aux R hs f g hf hg hc hd (i := i) 0).unique
      (Prod.mk.inj hx) ⟨map_zero _, map_zero _⟩
  · rintro ⟨a,b⟩
    obtain ⟨x, rfl, hx⟩ := (split_aux R hs f g hf hg hc hd a).exists
    obtain ⟨y, rfl, hy⟩ := (split_aux R hs g f hg hf
      (fun z => (hc z).imp_right Or.symm) (by rwa [inter_comm]) b).exists
    exact ⟨x+y, by simp [hx,hy,Function.prod]⟩

end Split

/-! ## Suspension -/

/-- Put the supports at height zero in X × ℝ. -/
def equator (s : Set X) : Set (X × ℝ) :=
  {x | x.1 ∈ s ∨ x.2 ≠ 0}

namespace Equator

abbrev away (s : Set X) : Set (X × ℝ) := Prod.fst ⁻¹' s
abbrev edge (s : Set X) : Set (equator s) := subVal (equator s) ⁻¹' away s

omit [TopologicalSpace X] in lemma sub : away s ⊆ equator s := fun _ h => Or.inl h

@[simps!] def atHeight (s : Set X) (r : ℝ) (h : r ≠ 0) : C(X, equator s) :=
  ⟨fun x => ⟨(x,r), Or.inr h⟩, by fun_prop⟩

def plus (s : Set X) (i : ℤ) : subH R (edge s) i →ₗ[R] subH R s i :=
  subPull R (atHeight s 1 one_ne_zero) (fun _ h => h) i

def minus (s : Set X) (i : ℤ) : subH R (edge s) i →ₗ[R] subH R s i :=
  subPull R (atHeight s (-1) (neg_ne_zero.mpr one_ne_zero)) (fun _ h => h) i

private lemma via {A B : Type} {f g : A → B} (hf : Bijective f) (h : ∀ x, f x = g x) :
    Bijective g := funext h ▸ hf

set_option backward.isDefEq.respectTransparency.types false in
private lemma bijective_section {T : Type} [TopologicalSpace T] [ContractibleSpace T]
    (s : Set X) (t : T) (i : ℤ) :
    Bijective (subPull R (ContinuousMap.prodMk (.id X) (.const _ t))
      (s := s) (t := Prod.fst ⁻¹' s) (fun _ h => h) i) := by
  have p := subPull_bijective_triv R .fst (Homeomorph.refl (X × T)) (fun _ => rfl) s i
  apply (Bijective.of_comp_iff _ p).mp
  refine via bijective_id (fun x => ?_)
  symm
  dsimp only [comp_apply, id_eq]
  erw [subPull_comp_apply]
  exact DFunLike.congr_fun (subPull_id R s i) x

set_option backward.isDefEq.respectTransparency.types false in
lemma bijective_pair (hs : IsOpen s) (i : ℤ) :
    Bijective ((plus R s i).prod (minus R s i)) := by
  let A := Ioi (0:ℝ)
  let B := Iio (0:ℝ)
  let a : A := ⟨1, zero_lt_one' ℝ⟩
  let b : B := ⟨-1, (neg_one_lt_zero : (-1:ℝ) < 0)⟩
  let : ContractibleSpace A := (convex_Ioi _).contractibleSpace ⟨_,a.2⟩
  let : ContractibleSpace B := (convex_Iio _).contractibleSpace ⟨_,b.2⟩
  let f : C(X × A, equator s) :=
    ⟨fun x => ⟨(x.1,x.2), Or.inr (ne_of_gt x.2.2)⟩, by fun_prop⟩
  let g : C(X × B, equator s) :=
    ⟨fun x => ⟨(x.1,x.2), Or.inr (ne_of_lt x.2.2)⟩, by fun_prop⟩
  have he : IsOpen (edge s) := (hs.preimage continuous_fst).preimage (subVal _).continuous
  have ho : IsOpen (equator s) := (hs.preimage continuous_fst).union
      (isClosed_singleton.isOpen_compl.preimage continuous_snd)
  have h := bijective_subPull_prod R he f g
    (.of_comp _ ho.isOpenEmbedding_subtypeVal
      (.prodMap .id isOpen_Ioi.isOpenEmbedding_subtypeVal))
    (.of_comp _ ho.isOpenEmbedding_subtypeVal
      (.prodMap .id isOpen_Iio.isOpenEmbedding_subtypeVal))
    (fun x => by
      rcases x.2 with h|h
      · exact .inl h
      right
      rcases lt_or_gt_of_ne h with l|l
      · exact .inr ⟨(x.1.1, ⟨x.1.2,l⟩), rfl⟩
      · exact .inl ⟨(x.1.1, ⟨x.1.2,l⟩), rfl⟩)
    (by
      rintro _ ⟨⟨x,rfl⟩,y,ey⟩
      have p : y.2.1 = x.2.1 := congrArg (fun z => z.1.2) ey
      exact (lt_asymm (show 0 < x.2.1 from x.2.2) (by rw [← p]; exact y.2.2)).elim)
    i
  refine via (((bijective_section R s a i).prodMap (bijective_section R s b i)).comp h)
    fun z => ?_
  dsimp only [comp_apply, LinearMap.prod_apply, Function.prod, Prod.map]
  erw [subPull_comp_apply, subPull_comp_apply]
  rfl

/-- Restriction of line-supported classes. -/
abbrev res (s : Set X) (i : ℤ) : subH R (away s) i →ₗ[R] subH R (edge s) i :=
  subPull R (subVal (equator s)) (mapsTo_preimage _ _) i

/-- Boundary to classes supported at height zero. -/
abbrev boundary (s : Set X) (h : i + 1 = j) :
    subH R (edge s) i →ₗ[R] subH R (equator s) j :=
  subBoundary R (equator s) (away s) h

lemma plus_res_eq_minus (x : subH R (away s) i) :
    plus R s i (res R s i x) = minus R s i (res R s i x) := by
  obtain ⟨y,rfl⟩ := (subPull_bijective_triv R .fst (Homeomorph.refl (X × ℝ)) (fun _ => rfl) s i).2 x
  unfold plus minus res
  erw [subPull_comp_apply, subPull_comp_apply, subPull_comp_apply, subPull_comp_apply]
  rfl

lemma bijective_plus_res (s : Set X) (i : ℤ) :
    Bijective (plus R s i ∘ res R s i) := by
  refine via (bijective_section R s (1:ℝ) i) fun x => ?_
  symm
  unfold plus res
  erw [comp_apply, subPull_comp_apply]
  rfl

lemma surjective_boundary (s : Set X) (h : i + 1 = j) :
    Surjective (boundary R s h) := by
  intro x
  apply (exact_subBoundary_subForget R sub h x).mp
  apply (bijective_plus_res R s j).1.of_comp
  exact ((exact_subForget_subPull R sub j).apply_apply_eq_zero x).trans (map_zero _).symm

lemma boundary_eq_zero (hs : IsOpen s) (h : i + 1 = j) (x : subH R (edge s) i) :
    boundary R s h x = 0 ↔ plus R s i x = minus R s i x := by
  rw [boundary, exact_subPull_subBoundary R sub h]
  constructor
  · rintro ⟨y,rfl⟩
    exact plus_res_eq_minus R y
  · intro e
    obtain ⟨y, hy⟩ := (bijective_plus_res R s i).2 (plus R s i x)
    exact ⟨y, (bijective_pair R hs i).1
      (Prod.ext hy ((plus_res_eq_minus R y).symm.trans (hy.trans e)))⟩

/-- Lift a class to the positive ray (zero on the negative ray). -/
def lift (hs : IsOpen s) (i : ℤ) : subH R s i →ₗ[R] subH R (edge s) i :=
  (LinearEquiv.ofBijective _ (bijective_pair R hs i)).symm.toLinearMap ∘ₗ LinearMap.inl ..

lemma lift_spec (hs : IsOpen s) (x : subH R s i) :
    plus R s i (lift R hs i x) = x ∧ minus R s i (lift R hs i x) = 0 :=
  Prod.mk.inj ((LinearEquiv.ofBijective _ (bijective_pair R hs i)).apply_symm_apply (x,0))

lemma boundary_lift_sub (hs : IsOpen s) (h : i + 1 = j) (x : subH R (edge s) i) :
    boundary R s h (lift R hs i (plus R s i x - minus R s i x)) =
    boundary R s h x := by
  rw [← sub_eq_zero, ← map_sub, boundary_eq_zero R hs, map_sub (plus ..), map_sub (minus ..),
    (lift_spec ..).1, (lift_spec ..).2, sub_right_comm, sub_self]

/-- Suspension isomorphism via the boundary from the positive ray. -/
def suspend (hs : IsOpen s) (h : i + 1 = j) :
    subH R s i ≃ₗ[R] subH R (equator s) j :=
  LinearEquiv.ofBijective (boundary R s h ∘ₗ lift R hs i) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      rw [LinearMap.comp_apply, boundary_eq_zero R hs, (lift_spec ..).1, (lift_spec ..).2]
      exact id
    · intro y
      obtain ⟨x,rfl⟩ := surjective_boundary R s h y
      exact ⟨_, boundary_lift_sub R hs h x⟩)

lemma desuspend_boundary (hs : IsOpen s) (h : i + 1 = j) (x : subH R (edge s) i) :
    (suspend R hs h).symm (boundary R s h x) =
      plus R s i x - minus R s i x :=
  (suspend R hs h).symm_apply_eq.mpr (boundary_lift_sub R hs h x).symm

lemma desuspend_flip (hs : IsOpen s) (ht : IsOpen t)
    (f : C(X,Y)) (hf : MapsTo f s t)
    (g : C(X × ℝ, Y × ℝ)) (hg : MapsTo g (equator s) (equator t))
    (e : ∀ x, g x = (f x.1, -x.2))
    (h : i + 1 = j) (x : subH R (equator t) j) :
    (suspend R hs h).symm (subPull R g hg j x) =
      - subPull R f hf i ((suspend R ht h).symm x) := by
  obtain ⟨z,rfl⟩ := surjective_boundary R t h x
  have b : MapsTo g (away s) (away t) := by
    intro y hy
    rw [e]
    exact hf hy
  rw [desuspend_boundary, boundary, subPull_subBoundary R h g hg b,
    ← boundary, desuspend_boundary, map_sub, neg_sub]
  unfold plus minus
  congr 1
  all_goals
    erw [subPull_comp_apply, subPull_comp_apply]
    congr 2
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    simp [e]

end Equator

/-! ## Antipode -/

/-- Cohomology like that of real n-space supported at zero, including
the action of an antipode. -/
structure OrientationLike (n : ℕ) (s : Set X) (a : C(X,X)) : Prop where
  concentrated (i : ℤ) : i ≠ n → Subsingleton (subH R s i)
  free : Nonempty (subH R s n ≃ₗ[R] R)
  maps : MapsTo a s s
  sign {i : ℤ} (x : subH R s i) : subPull R a maps i x = ((-1:R)^n) • x

variable {R} in
lemma OrientationLike.pull {n : ℕ} {b : C(Y,Y)}
    (p : OrientationLike R n t b) (a : C(X,X)) (ha : MapsTo a s s)
    (f : C(X,Y)) (h : MapsTo f s t)
    (e : f.comp a = b.comp f) (hf : ∀ i, Bijective (subPull R f h i)) :
    OrientationLike R n s a where
  maps := ha
  concentrated i hi := by
    have := p.concentrated i hi
    exact (hf i).2.subsingleton
  free := ⟨(LinearEquiv.ofBijective _ (hf n)).symm.trans p.free.some⟩
  sign {i} x := by
    obtain ⟨y,rfl⟩ := (hf i).2 x
    rw [← map_smul, ← p.sign, subPull_comp_apply, subPull_comp_apply]
    simp only [e]

open Equator

variable {R} in
lemma OrientationLike.succ {n : ℕ} {a : C(X,X)}
    (p : OrientationLike R n s a) (hs : IsOpen s)
    (b : C(X × ℝ, X × ℝ)) (e : ∀ x, b x = (a x.1, -x.2)) :
    OrientationLike R (n+1) (equator s) b := by
  have hb : MapsTo b (equator s) (equator s) := by
    intro x hx
    rw [e]
    exact (show x.1 ∈ s ∨ x.2 ≠ 0 from hx).imp (fun h => p.maps h) neg_ne_zero.mpr
  refine ⟨?_,?_,hb,?_⟩
  · intro i hi
    have := p.concentrated (i-1) (by omega)
    exact (suspend R hs (sub_add_cancel i 1)).surjective.subsingleton
  · exact ⟨(suspend R hs (by omega)).symm.trans p.free.some⟩
  · intro i x
    apply (suspend R hs (sub_add_cancel i 1)).symm.injective
    rw [desuspend_flip R hs hs a p.maps b hb e, p.sign, map_smul, pow_succ, mul_neg_one, neg_smul]

lemma bijective_πH_emptySource (f : C(Y,X)) [IsEmpty Y] (i : ℤ) :
    Bijective (πH R f i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := (exact_δH_πH R f (sub_add_cancel i 1) x).mp hx
    rw [Subsingleton.elim a 0, map_zero]
  · intro y
    exact (exact_πH_pullH R f i y).mp (Subsingleton.elim ..)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma orientationLike_zero [Subsingleton V] :
    OrientationLike R 0 ({0}ᶜ : Set V) ⟨Neg.neg, continuous_neg⟩ := by
  rw [show (⟨Neg.neg, continuous_neg⟩ : C(V,V)) = ContinuousMap.id V from
    ContinuousMap.ext fun _ => Subsingleton.elim ..]
  have : IsEmpty ↥({0}ᶜ : Set V) := ⟨fun x => x.2 (show x.1 = 0 from Subsingleton.elim ..)⟩
  exact {
    maps := mapsTo_id _
    concentrated := fun i hi => by
      have := cohom_subsingleton_contractible (X := V) (A := R) hi
      exact (bijective_πH_emptySource R (subVal _) i).1.subsingleton
    free := ⟨(LinearEquiv.ofBijective _ (bijective_πH_emptySource R (subVal _) 0)).trans
      (constEquiv V R R).symm⟩
    sign := by simp
  }

/-- Real vector space, local cohomology at zero and the antipode. -/
theorem orientationLike_vector [FiniteDimensional ℝ V]
    {n : ℕ} (hn : Module.finrank ℝ V = n) :
    OrientationLike R n ({0}ᶜ : Set V) ⟨Neg.neg, continuous_neg⟩ := by
  induction n generalizing V with
  | zero =>
    have := Module.finrank_zero_iff.mp hn
    exact orientationLike_zero R
  | succ n ih =>
    let E := Fin n → ℝ
    have h : Module.finrank ℝ E = n := by simp [E]
    have p := (ih h).succ isClosed_singleton.isOpen_compl
      ⟨Neg.neg, continuous_neg⟩ (fun _ => rfl)
    have heq : equator ({0}ᶜ : Set E) = {0}ᶜ := by
      ext x
      change x.1 ≠ 0 ∨ x.2 ≠ 0 ↔ x ≠ 0
      rw [Ne, Ne, Ne, ← not_and_or]
      symm
      exact not_congr Prod.ext_iff
    rw [heq] at p
    let g : V ≃L[ℝ] E × ℝ := .ofFinrankEq (by rw [hn, Module.finrank_prod, h,
      Module.finrank_self])
    let f : C(V,E × ℝ) := ⟨g, g.continuous⟩
    have hs : f ⁻¹' {0}ᶜ = {0}ᶜ := Set.ext fun x => not_congr (map_eq_zero_iff _ g.injective)
    refine p.pull _ (fun _ hx => neg_ne_zero.mpr hx) f
      (mapsTo_iff_subset_preimage.mpr hs.ge)
      (ContinuousMap.ext fun x => g.map_neg x) ?_
    exact subPull_bijective_open R f _ isClosed_singleton.isOpen_compl hs
      g.toHomeomorph.isOpenEmbedding (fun y => Or.inr (g.surjective y))

end OAI.NumberTheory.Transcendence.Betti
