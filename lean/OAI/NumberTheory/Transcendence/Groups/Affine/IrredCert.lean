module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
public import OAI.NumberTheory.Transcendence.Shared.LinearNormalization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# A positive certificate of irreducibility

For a constructible set in affine space to be irreducible of dimension d,
it is necessary and sufficient that it project linearly onto a set
containing a basic open in affine d-space, and that every linear projection
to affine (d+1)-space satisfy an irreducible polynomial relation. Both
the polynomial cutting out the basic open and the irreducible relations
can be taken of some bounded degree. Thus there is a first-order certificate
with just two integer parameters (d, degree), suitable for algorithmic use.

We also record consequences of Noether normalization, in particular
the existence of linear projections to affine (d+1)-space separating
a point and a variety.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set MvPolynomial

variable {X Y : Type} [Preaffine X] [Preaffine Y] {ι : Type}

lemma Regular.finite_fiber_of_integral [ZFiniteType X] [ZSeparated X]
    {f : X → Y} (hf : Regular f) (hi : hf.pull.toRingHom.IsIntegral) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  obtain ⟨n,g,hg⟩ := exists_zInducing_fin X
  have h (i) : ((fun x => g x i) '' (f ⁻¹' {y})).Finite := by
    obtain ⟨p,hm,hp⟩ := hi (hg.regular.apply i).coord
    refine (Polynomial.finite_setOfPred_isRoot (hm.map (point y).toRingHom).ne_zero).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    change f x = y at hx
    subst y
    rw [mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map]
    change Polynomial.eval₂ ((point x).toRingHom.comp hf.pull.toRingHom)
      ((point x).toRingHom (hg.regular.apply i).coord) p = 0
    rw [← Polynomial.hom_eval₂, hp, map_zero]
  exact ((Finite.pi' h).subset (image_subset_iff.mpr (fun _ hx i => ⟨_,hx,rfl⟩))).of_finite_image
    hg.injective.injOn

lemma Regular.zdim_range_of_integral [Affine X] [Affine Y] {f : X → Y}
    (hf : Regular f) (hi : hf.pull.toRingHom.IsIntegral) :
    zdim (range f) = zdim (univ : Set X) := by
  rw [← image_univ]
  exact hf.zdim_image_of_finite zConstructible_univ
    (fun y _ => (hf.finite_fiber_of_integral hi y).subset inter_subset_right)

variable [Fintype ι] {κ : Type}

/-- Linear projection with specified coefficients. -/
def linearProj (q : κ → ι → ℂ) (x : ι → ℂ) (j : κ) : ℂ := q j ⬝ᵥ x

@[fun_prop] lemma regular_linearProj (q : κ → ι → ℂ) : Regular (linearProj q) := by
  unfold linearProj dotProduct
  fun_prop

private lemma integral_of_le_range {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] {f : A →ₐ[ℂ] B} {C : Subalgebra ℂ B}
    (h : C ≤ f.range) (hi : ∀ b : B, IsIntegral C b) : f.toRingHom.IsIntegral := by
  apply RingHom.IsIntegral.trans (S := f.range)
    f.rangeRestrict.toRingHom f.range.val.toRingHom
    (RingHom.isIntegral_of_surjective _ f.rangeRestrict_surjective)
  apply RingHom.IsIntegral.tower_top (R := C) (Subalgebra.inclusion h).toRingHom
  exact hi

theorem ZInducing.linear_normalization [Affine X] [Nonempty X]
    {g : X → ι → ℂ} (hg : ZInducing g)
    {d : ℕ} (hd : zdim (univ : Set X) = d) :
    ∃ q : Fin d → ι → ℂ,
      Function.Surjective (linearProj q ∘ g) ∧
      ((regular_linearProj q).comp hg.regular).pull.toRingHom.IsIntegral := by
  let x i := (hg.regular.apply i).coord
  let e := (Fintype.equivFin ι).symm
  have H (a : coords X) : IsIntegral (Algebra.adjoin ℂ (range (x ∘ e))) a := by
    rw [e.surjective.range_comp, hg.adjoin_eq_top]
    exact isIntegral_algebraMap (x := (⟨a, trivial⟩ : (⊤ : Subalgebra ℂ (coords X))))
  obtain ⟨n,-,v,hv,hinj,hi⟩ :=
    Shared.LinearNormalization.normalize_over_base (K := ℂ) _ H
  rw [e.surjective.range_comp] at hv
  choose q hq using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hv j)
  let f := linearProj q ∘ g
  have hf : Regular f := (regular_linearProj q).comp hg.regular
  have eq (j) : v j = (hf.apply j).coord := by
    ext a
    simpa [f, linearProj, dotProduct, x] using congrArg (point a) (hq j).symm
  have hfi : hf.pull.toRingHom.IsIntegral := by
    have le : Algebra.adjoin ℂ (range v) ≤ hf.pull.range := Algebra.adjoin_le
      (by rintro _ ⟨j,rfl⟩; exact ⟨(regular_apply (A := fun _ => ℂ) j).coord,(eq j).symm⟩)
    exact integral_of_le_range le hi
  have fs : range f = univ := by
    have hc : ZClosed (range f) := image_univ ▸ hf.zClosed_image_of_integral hfi zClosed_univ
    rw [← hc.zClosure_eq, ← hf.algebraicIndependent_coord_iff, ← funext eq]
    exact hinj
  have hdn : d = n := by
    rw [← hd, ← hf.zdim_range_of_integral hfi, fs, zdim_univ_pi_complex, Nat.card_fin]
  rw [hdn]
  exact ⟨q, range_eq_univ.mp fs, hfi⟩

lemma dot_separation {x : ι → ℂ} [Finite κ] {f : κ → ι → ℂ}
    (hx : ∀ k, f k ≠ x) : ∃ l, ∀ k, l ⬝ᵥ f k ≠ l ⬝ᵥ x := by
  classical
  by_contra! h
  let s k := {l | l ⬝ᵥ f k = l ⬝ᵥ x}
  have hc k : ZClosed (s k) := by
    unfold s dotProduct
    apply Regular.zClosed_eq <;> fun_prop
  obtain ⟨k,hk⟩ := zIrreducible_univ_pi_complex.subset_iUnion hc
    (fun y _ => mem_iUnion.mpr (h y))
  apply hx k
  ext i
  simpa [s] using hk (mem_univ (Pi.single i 1))

variable {s : Set (ι → ℂ)} {d : ℕ}

/-- Separate a point and a d-dimensional closed set in d+1 variables. -/
theorem ZClosed.linear_separation (hs : ZClosed s) (hne : s.Nonempty)
    (hd : zdim s = d) {x} (hx : x ∉ s) :
    ∃ q : Fin (d+1) → ι → ℂ, ZClosed (linearProj q '' s) ∧
      zdim (linearProj q '' s) = d ∧ linearProj q x ∉ linearProj q '' s := by
  have := hne.to_subtype
  have := hs.affine
  obtain ⟨p,-,hi⟩ := zInducing_subtype_val.linear_normalization (zdim_univ_subtype.trans hd)
  let T := {y : s | linearProj p y = linearProj p x}
  have : Finite T := ((regular_linearProj p).comp regular_subtype_val).finite_fiber_of_integral
    hi (linearProj p x)
  obtain ⟨l,hl⟩ := dot_separation
    (fun y : T => show y.val.val ≠ x from ne_of_mem_of_not_mem y.val.prop hx)
  let q : Fin (d+1) → _ := Fin.cons l p
  let f := linearProj q ∘ (Subtype.val : s → _)
  have hf : Regular f := (regular_linearProj q).comp regular_subtype_val
  have hr : Regular (fun y : Fin (d+1) → ℂ => fun i => y (Fin.succ i)) := by fun_prop
  have hfi : hf.pull.toRingHom.IsIntegral :=
    RingHom.IsIntegral.tower_top hr.pull.toRingHom _ hi
  refine ⟨q, ?_⟩
  rw [← range_domRestrict]
  change ZClosed (range f) ∧ _
  refine ⟨image_univ ▸ hf.zClosed_image_of_integral hfi zClosed_univ,
    (hf.zdim_range_of_integral hfi).trans (zdim_univ_subtype.trans hd), ?_⟩
  rintro ⟨y,hy⟩
  have yt : y ∈ T := funext fun i => congrFun hy i.succ
  exact hl ⟨y,yt⟩ (congrFun hy 0)

/-- A regular family of polynomials has bounded degree. -/
lemma Regular.uniform_degree {f : X × (κ → ℂ) → ℂ} (hf : Regular f) :
    ∃ b, ∀ x, ∃ p : MvPolynomial κ ℂ, p.totalDegree ≤ b ∧ ∀ y, eval y p = f (x,y) := by
  replace hf : f ∈ Algebra.adjoin ℂ
    ((↑((coords X).map (functionPull (Prod.fst : X × (κ → ℂ) → _))) : Set _) ∪
      (↑((coords (κ → ℂ)).map (functionPull (Prod.snd : X × _ → _))) : Set _)) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_eq]
    exact hf.mem_coords
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨g,_,rfl⟩ | ⟨g,hg,rfl⟩
    · exact ⟨0, fun x => ⟨C (g x), by simp, fun _ => eval_C _⟩⟩
    obtain ⟨p,hp⟩ := (mvPolyEquivCoords κ).surjective ⟨g,hg⟩
    exact ⟨_, fun _ => ⟨p, le_rfl, fun y => by rw [← mvPolyEquivCoords_apply, hp]; rfl⟩⟩
  | algebraMap a => exact ⟨0, fun _ => ⟨C a, by simp, fun _ => eval_C _⟩⟩
  | add f g _ _ hf hg =>
    obtain ⟨a,hf⟩ := hf
    obtain ⟨b,hg⟩ := hg
    refine ⟨max a b, fun x => ?_⟩
    obtain ⟨p,hp,ep⟩ := hf x
    obtain ⟨q,hq,eq⟩ := hg x
    exact ⟨p+q, (totalDegree_add ..).trans (max_le_max hp hq), by simp [ep,eq]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨a,hf⟩ := hf
    obtain ⟨b,hg⟩ := hg
    refine ⟨a+b, fun x => ?_⟩
    obtain ⟨p,hp,ep⟩ := hf x
    obtain ⟨q,hq,eq⟩ := hg x
    exact ⟨p*q, (totalDegree_mul ..).trans (add_le_add hp hq), by simp [ep,eq]⟩

/-- Bounded-degree dependence for an algebraic family. -/
lemma Regular.uniform_relation [ZFiniteType X] [ZFiniteType Y] [Finite κ] {t : Set Y}
    {f : X × Y → κ → ℂ} (hf : Regular f) (hd : zdim t < Nat.card κ) :
    ∃ b, ∀ x, ∃ p : MvPolynomial κ ℂ, p.totalDegree ≤ b ∧ p ≠ 0 ∧
      ∀ y ∈ t, eval (f (x,y)) p = 0 := by
  suffices ∀ u, ZClosed u → ∃ b, ∀ x ∈ u, ∃ p : MvPolynomial κ ℂ,
      p.totalDegree ≤ b ∧ p ≠ 0 ∧ ∀ y ∈ t, eval (f (x,y)) p = 0 by
    simpa using this _ zClosed_univ
  intro u hu
  refine hu.induction (P := fun u => ∃ b, ∀ x ∈ u, ∃ p : MvPolynomial κ ℂ,
    p.totalDegree ≤ b ∧ p ≠ 0 ∧ ∀ y ∈ t, eval (f (x,y)) p = 0) ?_
  intro u hu ih
  rcases eq_empty_or_nonempty u with rfl | hn
  · simp
  let g (z : X × Y) := (z.1, f z)
  have hd' : ¬ u ×ˢ univ ⊆ zClosure (g '' (u ×ˢ t)) := by
    intro h
    have hg : Regular g := regular_fst.prodMk hf
    have hi := ((zdim_le_of_subset_zClosure h).trans hg.zdim_image_le).trans zdim_prod_le
    rw [zdim_prod hn univ_nonempty, zdim_univ_pi_complex] at hi
    omega
  obtain ⟨⟨x,w⟩,⟨hx,-⟩,hz⟩ := not_subset.mp hd'
  rw [mem_zClosure_iff] at hz
  push Not at hz
  obtain ⟨c,hc,hne⟩ := hz
  let v := u ∩ {x | c.val (x,w) = 0}
  obtain ⟨a,ha⟩ := ih v
    (hu.inter (((regular_coord c).comp (regular_id.prodMk regular_const)).zClosed_eq regular_const))
    ⟨inter_subset_left,fun h => hne (h hx).2⟩
  obtain ⟨b,hb⟩ := (regular_coord c).uniform_degree
  refine ⟨max a b, fun x hx => ?_⟩
  by_cases he : c.val (x,w) = 0
  · obtain ⟨p,hp,eq⟩ := ha x ⟨hx,he⟩
    exact ⟨p, hp.trans (le_max_left ..), eq⟩
  obtain ⟨p,hp,eq⟩ := hb x
  exact ⟨p, hp.trans (le_max_right ..),
    by rintro rfl; apply he; rw [← eq,map_zero],
    fun y hy => (eq _).trans (hc _ ⟨(x,y),⟨hx,hy⟩,rfl⟩)⟩

lemma zIrreducible_eval_zero {p : MvPolynomial ι ℂ} (hp : Irreducible p) :
    ZIrreducible {x | eval x p = 0} := by
  have h := (MulEquiv.prime_iff (mvPolyEquivCoords ι)).mpr hp.prime
  simpa [zeroLocus_span, mvPolyEquivCoords_apply] using
    zIrreducible_zeroLocus ((Ideal.span_singleton_prime h.ne_zero).mpr h)

omit [Fintype ι] in
lemma ZIrreducible.exists_irreducible_rel (hs : ZIrreducible s) {p : MvPolynomial ι ℂ}
    (hp : p ≠ 0) (h : ∀ x ∈ s, eval x p = 0) :
    ∃ q : MvPolynomial ι ℂ, q.totalDegree ≤ p.totalDegree ∧
      Irreducible q ∧ ∀ x ∈ s, eval x q = 0 := by
  obtain ⟨l,hl,hd⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  let I := Ideal.comap (mvPolyEquivCoords ι) (vanishingIdeal s)
  have hi : I.IsPrime := (zIrreducible_iff_isPrime.mp hs).comap _
  have mem (q) : q ∈ I ↔ ∀ x ∈ s, eval x q = 0 := by
    simp [I, mem_vanishingIdeal, mvPolyEquivCoords_apply]
  obtain ⟨q,hq,hqi⟩ := (hi.multiset_prod_mem_iff_exists_mem l).mp
    (I.mem_of_dvd hd.dvd_dvd.2 ((mem p).mpr h))
  refine ⟨q, ?_, (hl q hq).irreducible, (mem q).mp hqi⟩
  obtain ⟨r,rfl⟩ := (Multiset.dvd_prod hq).trans hd.dvd_dvd.1
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)]
  exact Nat.le_add_right ..

/-- Certificate for irreducibility and dimension. -/
def IrredCert (s : Set (ι → ℂ)) (d b : ℕ) : Prop :=
  (∃ q : Fin d → ι → ℂ, ∃ p : MvPolynomial (Fin d) ℂ, p.totalDegree ≤ b ∧ p ≠ 0 ∧
    {y | eval y p ≠ 0} ⊆ linearProj q '' s) ∧
  ∀ q : Fin (d+1) → ι → ℂ, ∃ p : MvPolynomial (Fin (d+1)) ℂ, p.totalDegree ≤ b ∧
    Irreducible p ∧ ∀ x ∈ s, eval (linearProj q x) p = 0

lemma exists_dense_linear_iff :
    (∃ q : Fin d → ι → ℂ, zClosure (linearProj q '' s) = univ) ↔
      s.Nonempty ∧ d ≤ zdim s := by
  classical
  refine ⟨fun ⟨q,h⟩ => exists_regular_dense_iff.mp ⟨_,regular_linearProj q,h⟩, fun h => ?_⟩
  obtain ⟨e,he⟩ := zInducing_id.exists_projection_iff.mpr h
  refine ⟨fun j => Pi.single (e j) 1, ?_⟩
  convert he using 3
  ext x
  simp [linearProj]

lemma zClosure_eval_ne_zero (p : MvPolynomial κ ℂ) (hp : p ≠ 0) :
    zClosure {x | eval x p ≠ 0} = univ := by
  have h : ∃ x, eval x p ≠ 0 := by
    by_contra! hh
    exact hp (MvPolynomial.funext (by simpa using hh))
  simpa using zIrreducible_univ_pi_complex.zClosure_inter
    (t := {x | eval x p ≠ 0})
    ((regular_id.mv_eval p).zClosed_eq regular_const).compl
    (by rw [univ_inter]; exact h)

variable {b : ℕ}

lemma IrredCert.hypersurface (h : IrredCert s d b) (q : Fin (d+1) → ι → ℂ) :
    ∃ t, ZClosed t ∧ ZIrreducible t ∧ zdim t ≤ d ∧ linearProj q '' zClosure s ⊆ t := by
  obtain ⟨p,-,hp,he⟩ := h.2 q
  let t := {x | eval x p = 0}
  have hc : ZClosed t := (regular_id.mv_eval p).zClosed_eq regular_const
  have hi := zIrreducible_eval_zero hp
  refine ⟨t,hc,hi,?_,image_subset_iff.mpr
    (zClosure_minimal he (hc.preimage (regular_linearProj q)))⟩
  have ht : t ⊂ univ :=
    ⟨subset_univ _,fun h => hp.ne_zero (MvPolynomial.funext (fun x => by
      rw [map_zero]; exact h (mem_univ x)))⟩
  simpa [zdim_univ_pi_complex, Nat.lt_succ_iff] using
    zIrreducible_univ_pi_complex.zdim_lt hc hi.nonempty ht

lemma IrredCert.correct (h : IrredCert s d b) : ZIrreducible s ∧ zdim s = d := by
  obtain ⟨hn,hd⟩ : s.Nonempty ∧ d ≤ zdim s := by
    obtain ⟨q,p,-,hp,hq⟩ := h.1
    exact exists_dense_linear_iff.mp ⟨q, univ_subset_iff.mp
      ((zClosure_eval_ne_zero p hp) ▸ zClosure_mono hq)⟩
  have hd : zdim s = d := by
    by_contra he
    obtain ⟨q,hq⟩ := exists_dense_linear_iff.mpr ⟨hn,show d+1 ≤ _ by omega⟩
    obtain ⟨t,hc,-,ht,hsub⟩ := h.hypersurface q
    have sub := zClosure_minimal ((image_mono subset_zClosure).trans hsub) hc
    rw [hq,univ_subset_iff] at sub
    simp [sub,zdim_univ_pi_complex] at ht
  refine ⟨?_,hd⟩
  obtain ⟨t,ht,hd'⟩ := exists_component_zdim_eq (hn.mono subset_zClosure)
  have hd' : zdim t = d := by rwa [hd',zdim_zClosure]
  suffices zClosure s ⊆ t by
    rw [← zIrreducible_zClosure_iff, this.antisymm ht.subset]
    exact ht.irreducible
  intro x hx
  by_contra he
  obtain ⟨q,hc,hqd,hxq⟩ :=
    (ht.zClosed zClosed_zClosure).linear_separation ht.irreducible.nonempty hd' he
  obtain ⟨u,-,hi,hu,hsub⟩ := h.hypersurface q
  apply hxq
  rw [hi.eq_of_zdim_le hc (ht.irreducible.nonempty.image _)
    ((image_mono ht.subset).trans hsub) (hu.trans hqd.ge)]
  exact hsub ⟨x,hx,rfl⟩

theorem exists_irredCert_iff (hs : ZConstructible s) :
    (∃ b, IrredCert s d b) ↔ ZIrreducible s ∧ zdim s = d := by
  refine ⟨fun ⟨_,h⟩ => h.correct, ?_⟩
  rintro ⟨hi,hd⟩
  obtain ⟨q,hq⟩ := exists_dense_linear_iff.mpr ⟨hi.nonempty,hd.ge⟩
  obtain ⟨u,ho,hu,hsub⟩ := (hs.image (regular_linearProj q)).exists_dense_open hq
  have hn : u.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact univ_nonempty.ne_empty (hu.symm.trans zClosure_empty)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨f,hf,hfu⟩ := ho.exists_coord hx
  obtain ⟨p,rfl⟩ := (mvPolyEquivCoords _).surjective f
  simp only [mvPolyEquivCoords_apply] at hf hfu
  have hr : Regular (fun z : (Fin (d+1) → ι → ℂ) × (ι → ℂ) =>
      linearProj z.1 z.2) := by unfold linearProj dotProduct; fun_prop
  obtain ⟨b,hb⟩ := hr.uniform_relation (t := s) (by simp [hd])
  refine ⟨max p.totalDegree b,
    ⟨q,p,le_max_left ..,by rintro rfl; simp at hf,hfu.trans hsub⟩, fun q => ?_⟩
  obtain ⟨r,rd,rn,re⟩ := hb q
  obtain ⟨w,wd,wi,we⟩ := (hi.image (regular_linearProj q)).exists_irreducible_rel rn
    (by rintro _ ⟨y,hy,rfl⟩; exact re y hy)
  exact ⟨w,(wd.trans rd).trans (le_max_right ..),wi,fun y hy => we _ ⟨y,hy,rfl⟩⟩

end OAI.NumberTheory.Transcendence.Groups
