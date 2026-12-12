module

public import OAI.NumberTheory.Transcendence.Geo.QC.Cech
public import Mathlib.Data.Int.Interval

/-!
# Laurent coefficient models

This file performs a Čech calculation for an abstract class of sheaves,
capturing both the algebraic and analytic projective-space twist examples.
The common feature is the description of sections on intersections by
Laurent coefficients, with explicit control of negative powers. See
`QC.LaurentCover` for the data, and `stdBasis`, `negBasis`, `finite`,
`vanish`, `compare` for the results. We do not need to explicitly sum
potentially infinite series when calculating cohomology. Instead, one
variable at a time, we project onto the terms with strictly negative
exponent in that variable. This endomorphism acts by 1 on positive
cohomology because the complementary projection factors through
restriction to a chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


namespace QC
open Cech

/-- Homogeneous exponent vectors. -/
@[ext]
structure Exp (ι : Type) [Fintype ι] (d : ℤ) where
  val : ι → ℤ
  sum : ∑ i, val i = d

namespace Exp

variable {ι : Type} [Fintype ι] {d : ℤ}

instance : CoeFun (Exp ι d) (fun _ => ι → ℤ) := ⟨val⟩

/-- Extending over the chart indexed by `s`. -/
def Allowed (s : Finset ι) (e : Exp ι d) : Prop := ∀ i ∉ s, 0 ≤ e i

lemma Allowed.mono {s t : Finset ι} {e : Exp ι d} (h : Allowed s e) (hst : s ⊆ t) : Allowed t e :=
  fun i hi => h i fun his => hi (hst his)

/-- Extending globally (when there is at least one vertex). -/
def Std (e : Exp ι d) : Prop := ∀ i, Allowed {i} e

/-- All exponents strictly negative. -/
def Neg (e : Exp ι d) : Prop := ∀ i, e i < 0

lemma std {e : Exp ι d} (h : ∀ i, 0 ≤ e i) : Std e := fun _ i _ => h i

lemma eq_d [Subsingleton ι] (e : Exp ι d) (i : ι) : e i = d := by
  exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h =>
    (h (Subsingleton.elim ..)).elim)).symm.trans e.sum


lemma Std.nn [Nontrivial ι] {e : Exp ι d} (h : Std e) (i : ι) : 0 ≤ e i := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact h j i (by simpa using Ne.symm hj)

lemma Std.nn_of {e : Exp ι d} (h : Std e) (hd : 0 ≤ d) (i : ι) : 0 ≤ e i := by
  cases subsingleton_or_nontrivial ι
  · rwa [eq_d]
  · exact h.nn i

lemma Std.nonneg [Nontrivial ι] {e : Exp ι d} (h : Std e) : 0 ≤ d :=
  e.sum ▸ Finset.sum_nonneg (fun i _ => h.nn i)

lemma Neg.le {e : Exp ι d} (h : Neg e) : d ≤ -(Nat.card ι : ℤ) := by
  simpa [e.sum] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show e i ≤ -1 from Int.le_sub_one_of_lt (h i))

private lemma finite_of_bounded (P : Exp ι d → Prop) (l u : ℤ)
    (h : ∀ e, P e → ∀ i, e.val i ∈ Finset.Icc l u) :
    Finite {e // P e} :=
  Finite.of_injective
    (β := ι → Finset.Icc l u) (fun e i => ⟨e.val i, h _ e.prop i⟩)
    (fun _ _ h => Subtype.ext (Exp.ext (funext fun i => congrArg Subtype.val (congrFun h i))))


abbrev StdIndex (ι : Type) [Fintype ι] (d : ℤ) := {e : Exp ι d // e.Std}

instance : Finite (StdIndex ι d) := by
  cases subsingleton_or_nontrivial ι
  · exact finite_of_bounded _ d d fun e _ i => by simp [eq_d]
  · exact finite_of_bounded _ 0 d fun e he i =>
      Finset.mem_Icc.mpr ⟨he.nn i,
        (Finset.single_le_sum (fun j _ => he.nn j) (Finset.mem_univ i)).trans_eq e.sum⟩

abbrev NegIndex (ι : Type) [Fintype ι] (d : ℤ) := {e : Exp ι d // e.Neg}

instance : Finite (NegIndex ι d) := by
  refine finite_of_bounded _ d 0 fun e he i =>
    Finset.mem_Icc.mpr ⟨?_,(he i).le⟩
  have := Finset.single_le_sum (fun j _ => neg_nonneg.mpr (he j).le) (Finset.mem_univ i)
  simpa [e.sum] using this

end Exp

variable {ι X : Type} [Fintype ι] [TopologicalSpace X]

namespace Cech
variable (U : ι → Opens X) (F : AbSh (TopSite X))

abbrev Full := Sec U F Finset.univ

def restrict (s : Finset ι) : Sec U F s →+ Full U F :=
  res U F (Finset.subset_univ s)

omit [Fintype ι] in
def fromGlobal (s : Finset ι) : F.Sections →+ Sec U F s :=
  F.res (show (chart U s).Hom (Sh.const _ Unit) from
    ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩)

lemma restrict_res {s t : Finset ι} (h : s ⊆ t) (x) :
    restrict U F t (res U F h x) = restrict U F s x := rfl

lemma restrict_fromGlobal (s : Finset ι) (x) :
    restrict U F s (fromGlobal U F s x) = fromGlobal U F Finset.univ x := rfl

variable {U F} (hc : (⨆ i, U i) = ⊤)
  (hi : ∀ s : Finset ι, s.Nonempty → Injective (restrict U F s))

include hc
omit [Fintype ι] in
lemma exists_chart (x : X) : ∃ i, x ∈ inter U {i} := by
  simp [← Opens.mem_iSup, hc]

include hi

lemma fromGlobal_injective : Injective (fromGlobal U F Finset.univ) := by
  intro z w h
  ext x
  obtain ⟨i,hx⟩ := exists_chart hc x
  have e : fromGlobal U F {i} z = fromGlobal U F {i} w :=
    hi _ (Finset.singleton_nonempty _) h
  exact congrArg (fun s => s x ⟨hx⟩) e


lemma fromGlobal_glue (z : Full U F)
    (hz : ∀ i, ∃ s, restrict U F {i} s = z) :
    ∃ t, fromGlobal U F Finset.univ t = z := by
  classical
  choose s hs using hz
  have eq (i j : ι) (x : X) (hx hy) : s i x hx = s j x hy := by
    have hx' : x ∈ inter U {i,j} := by
      have hx' := hx.down
      have hy' := hy.down
      simp [mem_inter] at hx' hy' ⊢
      exact ⟨hx',hy'⟩
    have e : res U F (show {i} ⊆ ({i,j} : Finset ι) by simp) (s i) =
        res U F (show {j} ⊆ ({i,j} : Finset ι) by simp) (s j) := by
      apply hi _ (by simp)
      rw [restrict_res, restrict_res, hs, hs]
    exact congrArg (fun a => a x ⟨hx'⟩) e
  choose k hk using exists_chart hc
  let t (x : X) := s (k x) x ⟨hk x⟩
  have ht (x : X) : F.sheets.RegAt x t := by
    refine ⟨_,hk x,?_⟩
    have e : (s (k x)).app = fun y _ => t y :=
      funext fun _ => funext fun _ => eq ..
    erw [← e]
    exact Sheets.Hom.good _
  refine ⟨⟨fun x _ => t x, fun _ _ _ => Sheets.RegOn.good (fun x _ => ht x)⟩,?_⟩
  ext x hx
  exact congrArg (fun a => a x hx) (hs (k x))


lemma restrict_injective (s : Finset ι) : Injective (restrict U F s) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · intro z w h
    ext x
    obtain ⟨i,hx⟩ := exists_chart hc x
    have e : res U F (Finset.empty_subset {i}) z = res U F (Finset.empty_subset {i}) w := by
      apply hi _ (Finset.singleton_nonempty _)
      rw [restrict_res, restrict_res]
      exact h
    exact congrArg (fun s => s x ⟨hx⟩) e
  · exact hi s hs

end Cech

open scoped Classical

/-- Laurent coefficient model.

`U` is a good cover for `F`; the key injectivity assumptions are
on restriction from each chart to the full intersection, and on
`coeff`, a system of linear coordinates for sections on that intersection.
The coordinates are indexed by homogeneous exponent tuples. We have
sections giving the unit vectors. The range of the coordinate map
need not be all functions on the index set; we require that it is
stable under projection onto nonnegative powers of each variable.
Finally, on the chart where some variables are inverted, the sections
are precisely those with no negative powers of the other variables. -/
structure LaurentCover (U : ι → Opens X) (F : AbSh (TopSite X))
    (A : Type*) [CommRing A] [F.Scalar A] (d : ℤ) where
  good : Good U F
  inj (s : Finset ι) (hs : s.Nonempty) : Injective (restrict U F s)
  coeff : Full U F →ₗ[A] (Exp ι d → A)
  injective : Injective coeff
  mono : Exp ι d → Full U F
  coeff_mono (e e') : coeff (mono e) e' = if e' = e then 1 else 0
  positive (i : ι) (z) : ∃ w, ∀ e, coeff w e = if 0 ≤ e i then coeff z e else 0

  range_iff (s : Finset ι) (hs : s.Nonempty) (z) :
    (∃ w, restrict U F s w = z) ↔ ∀ e, coeff z e ≠ 0 → Exp.Allowed s e

namespace LaurentCover
variable {U : ι → Opens X} {F : AbSh (TopSite X)}
  {A : Type*} [CommRing A] [F.Scalar A] {d : ℤ} (L : LaurentCover U F A d)

lemma allowed {s : Finset ι} (hs : s.Nonempty) (w : Sec U F s) :
    ∀ e, L.coeff (restrict U F s w) e ≠ 0 → Exp.Allowed s e :=
  (L.range_iff s hs _).mp ⟨_,rfl⟩

lemma range_global_iff (z) :
    (∃ t, fromGlobal U F Finset.univ t = z) ↔ ∀ e, L.coeff z e ≠ 0 → e.Std := by
  constructor
  · rintro ⟨t,rfl⟩ e h i
    rw [← restrict_fromGlobal U F {i}] at h
    exact L.allowed (Finset.singleton_nonempty i) _ e h
  · intro h
    exact fromGlobal_glue L.good.cover L.inj z fun i =>
      (L.range_iff _ (Finset.singleton_nonempty i) z).mpr fun e he => h e he i

/-- A monomial of standard exponent extends globally. -/
lemma global_mono (e : Exp.StdIndex ι d) :
    ∃ t, fromGlobal U F Finset.univ t = L.mono e := by
  refine (L.range_global_iff _).mpr fun j h => ?_
  by_cases hj : j = e.val
  · exact hj.symm ▸ e.prop
  · simp [L.coeff_mono, hj] at h


private lemma surjective_of_units {J V : Type*} [Finite J] [AddCommGroup V] [Module A V]
    (f : V →ₗ[A] (J → A))
    (h : ∀ i, ∃ x, ∀ j, f x j = if j = i then 1 else 0) : Surjective f := by
  let := Fintype.ofFinite J
  choose x hx using h
  intro y
  exact ⟨∑ i, y i • x i, by ext; simp [Finset.sum_apply, hx]⟩

def stdCoeff : F.Sections →ₗ[A] (Exp.StdIndex ι d → A) where
  toFun z e := L.coeff (fromGlobal U F Finset.univ z) e
  map_add' _ _ := by rw [map_add, map_add]; rfl
  map_smul' r z := by
    have h : fromGlobal U F Finset.univ (r • z) = r • fromGlobal U F Finset.univ z := rfl
    rw [h, map_smul]
    rfl

lemma stdCoeff_bijective : Bijective L.stdCoeff := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply fromGlobal_injective L.good.cover L.inj
    rw [map_zero]
    apply L.injective
    rw [map_zero]
    ext e
    change _ = 0
    by_contra he
    exact he (congrFun hx ⟨e,(L.range_global_iff _).mp ⟨_,rfl⟩ e he⟩)
  · refine surjective_of_units _ fun i => ?_
    obtain ⟨t,ht⟩ := L.global_mono i
    refine ⟨t,fun j => ?_⟩
    change L.coeff (fromGlobal U F Finset.univ t) j = _
    rw [ht, L.coeff_mono]
    simp [← Subtype.ext_iff]


def stdBasis : Module.Basis (Exp.StdIndex ι d) A F.Sections :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ L.stdCoeff_bijective)

lemma std_repr (z) (i) :
    L.stdBasis.repr z i = L.coeff (fromGlobal U F Finset.univ z) i :=
  Module.Basis.ofEquivFun_repr_apply _ z i

lemma std_restrict (i) :
    fromGlobal U F Finset.univ (L.stdBasis i) = L.mono i := by
  obtain ⟨t,ht⟩ := L.global_mono i
  rw [← ht]
  congr 1
  apply L.stdBasis.repr.injective
  ext j
  rw [Module.Basis.repr_self, L.std_repr, ht, L.coeff_mono]
  simp [← Subtype.ext_iff, Finsupp.single_apply, eq_comm]


variable [LinearOrder ι]

lemma exists_back (i : ι) (s : Finset ι) (w : Sec U F (insert i s)) :
    ∃ v, ∀ e, L.coeff (restrict U F s v) e =
      if 0 ≤ e i then L.coeff (restrict U F (insert i s) w) e else 0 := by
  obtain ⟨z,hz⟩ := L.positive i (restrict U F (insert i s) w)
  have h (e) (he : L.coeff z e ≠ 0) : Exp.Allowed s e := by
    rw [hz] at he
    split at he
    next hi =>
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ hi
      · exact L.allowed (Finset.insert_nonempty ..) w e he j (by simp [hji,hj])
    next => exact (he rfl).elim
  have : ∃ v, restrict U F s v = z := by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · obtain ⟨t,rfl⟩ := (L.range_global_iff z).mpr
        (fun e he _ => (h e he).mono (Finset.empty_subset _))
      exact ⟨_,restrict_fromGlobal U F _ t⟩
    · exact (L.range_iff s hs z).mpr h
  obtain ⟨v,rfl⟩ := this
  exact ⟨v,hz⟩

omit [LinearOrder ι] in
lemma ext {s : Finset ι} {x y}
    (h : ∀ e, L.coeff (restrict U F s x) e = L.coeff (restrict U F s y) e) :
    x = y :=
  restrict_injective L.good.cover L.inj _ (L.injective (funext h))


def back (i : ι) (s : Finset ι) : Sec U F (insert i s) →+ Sec U F s where
  toFun w := (L.exists_back i s w).choose
  map_zero' := L.ext fun e => by rw [(L.exists_back ..).choose_spec]; simp
  map_add' _ _ := L.ext fun e => by
    rw [(L.exists_back ..).choose_spec, map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply,
      (L.exists_back ..).choose_spec, (L.exists_back ..).choose_spec]
    split
    · rfl
    · rw [add_zero]

lemma coeff_back (i : ι) (s : Finset ι) (w) (e) :
    L.coeff (restrict U F s (L.back i s w)) e =
      if 0 ≤ e i then L.coeff (restrict U F (insert i s) w) e else 0 :=
  (L.exists_back i s w).choose_spec e

def along (i : ι) : Along U F i where
  back := L.back i
  compat _ _ := L.ext fun e => by rw [restrict_res, coeff_back, coeff_back, restrict_res]

def coeffAt (n : ℤ) (s : Finset ι) (hs : s.Nonempty) (e : Exp ι d) :
    (cech U F).E n →+ A where
  toFun x := L.coeff (restrict U F s (coord U F n s hs x)) e
  map_zero' := by simp
  map_add' _ _ := by simp

lemma coeffAt_endo (i : ι) (n : ℤ) (s : Finset ι) (hs : s.Nonempty) (e : Exp ι d) (x) :
    L.coeffAt n s hs e ((L.along i).endo.f n x) =
      if 0 ≤ e i then L.coeffAt n s hs e x else 0 := by
  dsimp only [coeffAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Along.coord_endo]
  dsimp only [along]
  rw [coeff_back, restrict_res]


private lemma exists_trim (t : Finset ι) :
    ∃ p : cech U F ⟶ₖ cech U F, (∀ n, n ≠ 0 → ∀ x, p.H n x = x) ∧
      ∀ n s hs e x, L.coeffAt n s hs e (p.f n x) =
        if ∀ i ∈ t, e.val i < 0 then L.coeffAt n s hs e x else 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨.id _, by simp, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    refine ⟨p - (L.along i).endo.comp p, fun n hn x => ?_, ?_⟩
    · simp [hp n hn, Along.endo_H _ hn]
    · intro n s hs e x
      by_cases h : 0 ≤ e i
      · simp [L.coeffAt_endo, h, not_lt.mpr h]
      · simp [L.coeffAt_endo, h, lt_of_not_ge h, ep]


/-- Project away all but the all-negative terms. -/
private def trim := (L.exists_trim Finset.univ).choose

variable {n : ℤ}

private lemma trim_H (hn : n ≠ 0) (x) : L.trim.H n x = x :=
  (L.exists_trim _).choose_spec.1 n hn x

private lemma coeffAt_trim (s : Finset ι) (hs : s.Nonempty) (e : Exp ι d) (x) :
    L.coeffAt n s hs e (L.trim.f n x) =
      if e.Neg then L.coeffAt n s hs e x else 0 := by
  rw [trim, (L.exists_trim _).choose_spec.2]
  exact if_congr (by simp [Exp.Neg]) rfl rfl

private lemma trim_zero (hn : n ≠ dim ι) (x) : L.trim.f n x = 0 := by
  refine Cech.ext fun s hs h => L.ext fun e => ?_
  change L.coeffAt n s hs e (L.trim.f n x) = L.coeffAt n s hs e 0
  rw [coeffAt_trim, map_zero]
  split
  next he =>
    by_contra hne
    have ha := L.allowed hs (coord U F n s hs x) e hne
    have hall : s = Finset.univ :=
      Finset.eq_univ_of_forall fun i => by_contradiction fun hi => (he i).not_ge (ha i hi)
    exact hn (by rw [← h, hall]; simp [dim])
  next => rfl


include L in
lemma vanish_mid (h₀ : n ≠ 0) (hn : n ≠ dim ι) : Subsingleton (F.H n) := by
  have h (y : (cech U F).H n) : y = 0 := by
    obtain ⟨x,hx,rfl⟩ := (cech U F).cl_surj y
    rw [← L.trim_H h₀ ((cech U F).cl x), Cx.Hom.H_cl _ hx, L.trim_zero hn, Cx.cl_zero]
  have : Subsingleton ((cech U F).H n) := ⟨fun x y => by rw [h x, h y]⟩
  exact (L.good.equiv n).surjective.subsingleton

section Top

variable [Nontrivial ι]

omit [LinearOrder ι] in
lemma dim_pos : 0 < dim ι := by
  rw [dim, Nat.card_eq_fintype_card]
  have := Fintype.one_lt_card (α := ι)
  omega

private lemma cl_zero_iff (x : (cech U F).E (dim ι)) :
    (cech U F).cl x = 0 ↔ L.trim.f _ x = 0 := by
  constructor
  · intro h
    rw [Cx.cl_eq_zero (cycle_dim ..)] at h
    obtain ⟨y,rfl⟩ := h
    rw [← L.trim.comm, L.trim_zero (by omega), map_zero]
  · intro h
    rw [← L.trim_H dim_pos.ne' ((cech U F).cl x), Cx.Hom.H_cl _ (cycle_dim ..), h, Cx.cl_zero]


private lemma coeff_top_trim (e : Exp ι d) (x) :
    L.coeff (topCoord U F (L.trim.f _ x)) e =
      if e.Neg then L.coeff (topCoord U F x) e else 0 :=
  L.coeffAt_trim _ Finset.univ_nonempty e x

/-- Top cohomology detects exactly the all-negative terms. -/
lemma residue_zero_iff (z) :
    L.good.residue z = 0 ↔ ∀ e : Exp.NegIndex ι d, L.coeff z e = 0 := by
  obtain ⟨x,rfl⟩ := (topCoord U F).surjective z
  rw [L.good.residue_topCoord, map_eq_zero_iff _ (L.good.equiv _).injective, L.cl_zero_iff]
  constructor
  · intro h e
    have := L.coeff_top_trim e x
    rwa [ite_eq_left e.prop, h, map_zero, map_zero, Pi.zero_apply, eq_comm] at this
  · intro h
    apply (topCoord U F).injective
    apply L.injective
    ext e
    rw [L.coeff_top_trim, map_zero, map_zero, Pi.zero_apply]
    split
    next he => exact h ⟨e,he⟩
    next => rfl


def negCoeff : Full U F →ₗ[A] (Exp.NegIndex ι d → A) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp L.coeff

omit [LinearOrder ι] [Nontrivial ι] in
lemma negCoeff_surjective : Surjective L.negCoeff := by
  refine surjective_of_units _ fun i => ⟨L.mono i,fun j => ?_⟩
  change L.coeff (L.mono i) j = _
  rw [L.coeff_mono]
  simp [← Subtype.ext_iff]

lemma ker_residueLinear :
    (L.good.residueLinear A).ker = L.negCoeff.ker := by
  ext z
  exact (L.residue_zero_iff z).trans funext_iff.symm

def negBasis : Module.Basis (Exp.NegIndex ι d) A (F.H (dim ι)) :=
  Module.Basis.ofEquivFun <|
    ((L.good.residueLinear A).quotKerEquivOfSurjective L.good.residue_surjective).symm.trans <|
      (Submodule.quotEquivOfEq _ _ L.ker_residueLinear).trans
        (L.negCoeff.quotKerEquivOfSurjective L.negCoeff_surjective)

lemma neg_repr (z) (i) :
    L.negBasis.repr (L.good.residue z) i = L.coeff z i := by
  change L.negBasis.repr (L.good.residueLinear A z) i = _
  rw [negBasis, Module.Basis.ofEquivFun_repr_apply, LinearEquiv.trans_apply]
  let f := L.good.residueLinear A
  let g := (Submodule.quotEquivOfEq f.ker _ L.ker_residueLinear).trans
    (L.negCoeff.quotKerEquivOfSurjective L.negCoeff_surjective)
  have hf : Function.Surjective f := L.good.residue_surjective
  calc
    _ = g (Submodule.Quotient.mk z) i :=
      congrArg (fun u => g u i) (LinearMap.quotKerEquivOfSurjective_symm_apply f hf z)
    _ = _ := by
      dsimp only [g, LinearEquiv.trans_apply]
      rw [Submodule.quotEquivOfEq_mk]
      rfl

lemma negBasis_apply (i) :
    L.negBasis i = L.good.residue (L.mono i) := by
  apply L.negBasis.repr.injective
  ext j
  rw [Module.Basis.repr_self, L.neg_repr, L.coeff_mono]
  simp [← Subtype.ext_iff, Finsupp.single_apply, eq_comm]

end Top

variable [Nonempty ι]

omit [LinearOrder ι] in
private lemma nontrivial_of_dim_ne (h : dim ι ≠ 0) : Nontrivial ι := by
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  rw [dim, Nat.card_eq_fintype_card] at h
  have := Fintype.card_pos (α := ι)
  omega

include L

lemma finite (n : ℤ) : Module.Finite A (F.H n) := by
  by_cases h₀ : n = 0
  · subst n
    exact Module.Finite.of_basis (L.stdBasis.map (F.hZeroLinear A))
  by_cases hn : n = dim ι
  · subst n
    have := nontrivial_of_dim_ne h₀
    exact Module.Finite.of_basis L.negBasis
  have := L.vanish_mid h₀ hn
  infer_instance

lemma vanish (h₀ : n = 0 → d < 0)
    (hn : n = dim ι → -(Nat.card ι : ℤ) < d) : Subsingleton (F.H n) := by
  by_cases h : n = 0
  · subst n
    have hdim : dim ι ≠ 0 := by unfold dim at *; omega
    have := nontrivial_of_dim_ne hdim
    have : IsEmpty (Exp.StdIndex ι d) :=
      ⟨fun e => (h₀ rfl).not_ge e.prop.nonneg⟩
    exact (L.stdBasis.map (F.hZeroLinear A)).equivFun.injective.subsingleton
  by_cases h' : n = dim ι
  · subst n
    have := nontrivial_of_dim_ne h
    have : IsEmpty (Exp.NegIndex ι d) :=
      ⟨fun e => (hn rfl).not_ge e.prop.le⟩
    exact L.negBasis.equivFun.injective.subsingleton
  exact L.vanish_mid h h'


variable {Y : Type} [TopologicalSpace Y] {V : ι → Opens Y}
  {G : AbSh (TopSite Y)} {B : Type*} [CommRing B] [G.Scalar B]
  (M : LaurentCover V G B d) {σ : A →+* B}

/-- Base change for morphisms respecting monomials on the full intersection. -/
lemma compare (u : F.Arrow G) (hs : u.Semilinear σ) (h : Over U V u.base)
    (hm : ∀ i, secMap u h Finset.univ (L.mono i) = M.mono i) (n : ℤ) :
    IsBC σ (u.H n) := by
  by_cases h₀ : n = 0
  · subst n
    refine IsBC.of_basis (L.stdBasis.map (F.hZeroLinear A))
      (M.stdBasis.map (G.hZeroLinear B)) (hs.HLinear 0) fun i => ?_
    rw [Module.Basis.map_apply, Module.Basis.map_apply]
    change u.H 0 (F.hZero _) = G.hZero _
    rw [u.H_hZero]
    congr 1
    apply fromGlobal_injective M.good.cover M.inj
    rw [M.std_restrict, ← hm, ← L.std_restrict]
    rfl
  by_cases hn : n = dim ι
  · subst n
    have := nontrivial_of_dim_ne h₀
    refine IsBC.of_basis L.negBasis M.negBasis (hs.HLinear _) fun i => ?_
    rw [hs.HLinear_apply, L.negBasis_apply, M.negBasis_apply, ← hm]
    exact L.good.residue_nat M.good u h _
  have := L.vanish_mid h₀ hn
  have := M.vanish_mid h₀ hn
  exact IsBC.of_subsingleton ..

end LaurentCover
end QC
end OAI.NumberTheory.Transcendence
