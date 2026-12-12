module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Connection
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Geo.Cx.RBCPrincipal
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.FieldOfDefinition
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Forms
import OAI.NumberTheory.Transcendence.Deep.Frob.Ncf
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Algebraic tools for regularity

* Finitely generated + Leibniz ⇒ free over our line PID.
* RBC: fiber tests for split ranges (cf One/H/IVHS/Calculus).
* Use `PeriodRelations.LogCharts` (including comparison over regular bases)
  to get algebraic regularity on a good base.
* Log compactification gives Hodge filtration, by cutting log
  complexes, checking injectivity on fibers,
  and applying fiber tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open CategoryTheory AlgebraicGeometry

open Polynomial

namespace Leibniz

variable {K : Type} [Field K] {p : K[X]} {M : Type*} [AddCommGroup M] [Module (Loc p) M]
  {d : AddMonoid.End M}

open Loc (pol)

lemma pol_smul (h : Leibniz p d) (a : K[X]) (x : M) :
    d (pol p a • x) = pol p a • d x + pol p (derivative a) • x := by
  obtain ⟨D, hd, -⟩ := Loc.derivative p
  have e (q : K[X]) : pol p q = aeval (coord p) q :=
    RingHom.congr_fun (show pol p = (aeval (coord p)).toRingHom from
      Polynomial.ringHom_ext (by simp [Loc.pol_C, Loc.c]) (by simp)) q
  rw [h D hd, e, D.comp_aeval_eq, hd, smul_eq_mul, mul_one, e]

variable [CharZero K]

lemma stable_zero (h : Leibniz p d) (S : Submodule (Loc p) M)
    (st : ∀ x ∈ S, d x ∈ S)
    (q : K[X]) (nz : q ≠ 0) (hq : ∀ x ∈ S, pol p q • x = 0) :
    ∀ x ∈ S, x = 0 := by
  induction q using WellFounded.induction (measure natDegree).wf with
  | h q ih =>
    by_cases hd : q.natDegree = 0
    · obtain ⟨a, rfl⟩ : ∃ a, q = C a := ⟨_, eq_C_of_natDegree_eq_zero hd⟩
      have u := ((isUnit_iff_ne_zero.mpr (show a ≠ 0 by rintro rfl; simp at nz)).map C).map (pol p)
      exact fun x hx => u.smul_eq_zero.mp (hq x hx)
    refine ih (derivative q) (natDegree_derivative_lt hd) (mt derivative_eq_zero.mp hd)
      (fun x hx => ?_)
    simpa [hq x hx, hq _ (st x hx)] using (h.pol_smul q x).symm

lemma free [Module.Finite (Loc p) M] (h : Leibniz p d) (nz : p ≠ 0) :
    Module.Free (Loc p) M := by
  have := Loc.domain nz
  have := Loc.principal nz
  let k (r : Loc p) := LinearMap.ker (LinearMap.lsmul (Loc p) M r)
  obtain ⟨_, ⟨r, hn, rfl⟩, hr⟩ := wellFounded_gt.has_min (k '' {r | r ≠ 0}) ⟨_, 1, one_ne_zero, rfl⟩
  change r ≠ 0 at hn
  have le (a) (ha : a ≠ 0) : k (a*r) ≤ k r :=
    by
      by_contra notle
      refine hr _ ⟨_, mul_ne_zero ha hn, rfl⟩ (lt_of_le_not_ge ?_ notle)
      exact fun x (hx : r • x = 0) => show (a*r) • x = 0 by rw [mul_smul, hx, smul_zero]
  have st (x) (hx : r • x = 0) : d x ∈ k r := by
    obtain ⟨D, hd, -⟩ := Loc.derivative p
    have e := h D hd r x
    rw [hx, map_zero] at e
    refine le r hn (show (r*r) • d x = 0 from ?_)
    simpa [smul_add, smul_comm r (D r), hx, mul_smul] using congrArg (r • ·) e.symm
  obtain ⟨n, q, e⟩ := IsLocalization.Away.surj p r
  rw [Module.free_iff_isTorsionFree, Module.isTorsionFree_iff_smul_eq_zero]
  intro a x hx
  refine or_iff_not_imp_left.mpr fun ha => ?_
  refine h.stable_zero (k r) st q ?_ ?_ x (le a ha ?_)

  · rintro rfl
    rw [map_zero] at e
    exact mul_ne_zero hn ((Loc.unit p).pow n).ne_zero e
  · exact fun y (hy : r • y = 0) => by rw [← e, mul_comm, mul_smul, hy, smul_zero]
  · exact show (a*r) • x = 0 by rw [mul_comm, mul_smul, hx, smul_zero]

end Leibniz

open Module Function

namespace FiberTest

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma tf (h : ∀ r : R, Irreducible r → ∀ x : M, r • x = 0 → x = 0) :
    IsTorsionFree R M := by
  rw [isTorsionFree_iff_smul_eq_zero]
  intro r
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit _ hu => exact fun _ hx => .inr (hu.smul_eq_zero.mp hx)
  | mul _ i ha hi ih =>
    intro x hx
    rw [mul_smul] at hx
    exact .inr ((ih x (h i hi _ hx)).resolve_left ha)

/-- Modulo each irreducible the map on reductions is injective. -/
def Saturated (f : M →ₗ[R] N) : Prop :=
  ∀ r : R, Irreducible r → ∀ x y, f x = r • y → ∃ x', r • x' = x

variable {f : M →ₗ[R] N} [IsTorsionFree R N]

lemma Saturated.free [Module.Finite R M] (h : Saturated f) : Free R M := by
  rw [free_iff_isTorsionFree]
  apply tf
  intro r hr x hx
  let K := LinearMap.ker f
  have hk (y) (hy : r • y ∈ K) : y ∈ K := by
    change f _ = 0 at hy
    rw [map_smul] at hy
    exact (smul_eq_zero.mp hy).resolve_left hr.ne_zero
  let g := LinearMap.lsmul R K r
  have surj : Surjective g := by
    intro t
    obtain ⟨y,e⟩ := h _ hr t 0 (by rw [smul_zero]; exact t.2)
    exact ⟨⟨y, hk y (e.symm ▸ t.2)⟩, Subtype.ext e⟩
  let x' : K := ⟨x, hk x (hx.symm ▸ K.zero_mem)⟩
  have : x' = 0 := IsNoetherian.injective_of_surjective_endomorphism g surj (by
    rw [map_zero]; exact Subtype.ext hx)
  exact congrArg Subtype.val this

lemma Saturated.coker (h : Saturated f) : IsTorsionFree R (N ⧸ LinearMap.range f) := by
  apply tf
  intro r hr y hy
  obtain ⟨y, rfl⟩ := (LinearMap.range f).mkQ_surjective y
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨x, hx⟩ := hy
  obtain ⟨x', rfl⟩ := h r hr x y hx
  rw [map_smul] at hx
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x', smul_right_injective _ hr.ne_zero hx⟩

lemma Saturated.complement [Module.Finite R N] (h : Saturated f) :
    ∃ W, IsCompl (LinearMap.range f) W := by
  let V := LinearMap.range f
  have : Free R (N ⧸ V) := free_iff_isTorsionFree.mpr h.coker
  obtain ⟨g, hg⟩ := projective_lifting_property V.mkQ .id V.mkQ_surjective
  refine ⟨_, LinearMap.IsProj.isCompl (f := .id - g ∘ₗ V.mkQ) ⟨fun x => ?_, ?_⟩⟩
  · refine (Submodule.Quotient.mk_eq_zero V).mp (show V.mkQ (x - g (V.mkQ x)) = 0 from ?_)
    rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self]
  · intro x hx
    change x - g (V.mkQ x) = x
    rw [show V.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hx, map_zero, sub_zero]

end FiberTest

namespace Vtx

open DiffSpace LogFam LogSch

attribute [local irreducible] derived derivedF incF space Map.space spaceScalar

variable {T : Theory}
variable {R S : Type} [CommRing R] [CommRing S]
  {A : PL R} {B : PL S} {r : R →+* S} {f : Arrow r B A}

def RBC (T : Theory) (f : Arrow r B A) : Prop :=
  letI := A.evalAction T (spScalars R)
  letI := B.evalAction T (spScalars S)
  (f.eval T).RBC r

private def toBase (R : Type) [CommRing R] : (units (Sp R)).X ⟶ Sp R := 𝟙 (Sp R)

private instance : IsIso (toBase R) := inferInstanceAs (IsIso (𝟙 (Sp R)))

lemma rbc [EvalFacts] (t : IsDR T)
    (fl : A.FlatFamily) (ft : IsSFT A.π.hom) (bc : f.IsBC) :
    RBC T f :=
  EvalFacts.vertex_rbc (S := units (Sp S)) (T := units (Sp R)) (f := f) t r (toBase R) (toBase S)
    fl.admissible ft bc
    ((Category.comp_id _).trans (Category.id_comp _).symm) (.inr fl)

lemma finite_dr [EvalFacts] [IsNoetherianRing R] (t : IsDR T)
    (fl : A.FlatFamily) (proj : IsProjective A.π.hom) (i : ℤ) :
    Module.Finite R (M T A i) :=
  letI := A.evalAction T (spScalars R)
  (EvalFacts.vertex_finite (S := units (Sp R)) (A := A) t (toBase R) proj fl.admissible).finite i

namespace RBC

lemma bc (h : RBC T f)
    (flat : r.Flat ∨ ∀ i, Module.Flat R (M T A i)) (i : ℤ) :
    IsBC r (pull T f i) :=
  letI := A.evalAction T (spScalars R)
  letI := B.evalAction T (spScalars S)
  (Cx.Hom.RBC.hbc h flat).isBC i

lemma free_bc (h : RBC T f) (free : ∀ i, Module.Free R (M T A i)) (i : ℤ) :
    IsBC r (pull T f i) :=
  h.bc (.inr (fun i => have := free i; inferInstance)) i

lemma kernel (h : RBC T f) {s : R} (p : Cx.Principal r s)
    {i} (x) : pull T f i x = 0 ↔ ∃ y, s • y = x :=
  letI := A.evalAction T (spScalars R)
  letI := B.evalAction T (spScalars S)
  Cx.Hom.RBC.H_eq_zero_iff h p x

end RBC

variable [IsDomain R] [IsPrincipalIdealRing R] (k : Type) [Field k] [IsAlgClosed k]
  [Algebra k R] [Algebra.FiniteType k R]

private lemma point {s : R} (hs : Irreducible s) :
    ∃ r : R →+* k, Cx.Principal r s := by
  let J := Ideal.span ({s} : Set R)
  have : J.IsPrime := (Ideal.span_singleton_prime hs.ne_zero).mpr hs.prime
  have : J.IsMaximal := Ideal.IsPrime.isMaximal ‹_› (by
    simpa only [J, ne_eq, Ideal.span_singleton_eq_bot] using hs.ne_zero)
  let _ := Ideal.Quotient.field J
  have : Module.Finite k (R ⧸ J) := finite_of_finite_type_of_isJacobsonRing ..
  let f : (R ⧸ J) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk J),
    fun x => ⟨algebraMap k R x, f.commutes x⟩, ?_, IsRegular.of_ne_zero hs.ne_zero⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

end Vtx

/-! ## Open comparison -/

open LogFam LogSch DiffSpace Vtx

attribute [local irreducible] derived derivedF incF space Map.space spaceScalar

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
  {r : R →+* S} {p : K[X]} {i : ℤ}

namespace Vtx

lemma square {A A' : PL R} {B B' : PL S} (T : Theory)
    {a : EndArrow A' A} {b : EndArrow B' B} {f : Arrow r B A} {g : Arrow r B' A'}
    (e : b.hom ≫ f.hom = g.hom ≫ a.hom) (x) :
    pull T b i (pull T f i x) = pull T g i (pull T a i x) := by
  have h : (b.eval T).comp (f.eval T) = (g.eval T).comp (a.eval T) := by
    rw [Map.eval, Map.eval, Map.eval, Map.eval, ← T.map_comp, ← T.map_comp,
      ← Map.space_comp, ← Map.space_comp]
    exact congrArg T.map (Map.space_congr e)
  exact Cx.square_H_apply h x

-- See Geo/Ncf/Smooth
private lemma coord_unimodular {S T : LogSch} (A : LogFam S) (p : S ⟶ T) (w : p.OneForm)
    (ha : A.π.HasCoord) (hp : p.HasCoord)
    (h : ∀ x, ∃ l : (p.family.diff.stalk x).Omega →ₗ[S.X.Os x] S.X.Os x,
      l (w x ()) = 1) :
    A.Unimodular p w :=
  fun x => (ha.stalk x).lift_value (hp.stalk _) (Hom.comp_stalkMap A.π p x)
    (hp.cancel _) (ha.cancel x) (A.allows_base p x) (x := w _ ()) (h _)

end Vtx

namespace Pair

lemma tr [IsRegularRing (Loc p)] (X : SNC (Loc p)) :
    Tr X.family :=
  coord_unimodular _ _ _ (LogCharts.boundary X).hasCoord
    (.units _ (Loc.smooth p)) (Loc.dual p)

/-- Open restriction, as a vertex arrow over the identity ring map. -/
def arr (X : SNC R) : EndArrow (ord X.U) X.family :=
  X.logJ.castBase (by simp)

lemma pull_arr (X : SNC R) (x) :
    pull derived (arr X) i x = (X.logJ.eval derived).H i x := by
  have e : (arr X).eval derived = X.logJ.eval derived :=
    congrArg derived.map (Map.space_congr rfl)
  rw [← e]; rfl

lemma bij [IsRegularRing R] [Algebra ℚ R] (X : SNC R) (i : ℤ) :
    Bijective (pull derived (arr X) i) := by
  have e : ⇑(pull derived (arr X) i) = _ := funext (pull_arr X)
  rw [e]
  exact LogCharts.qiso_app X i

attribute [local irreducible] Vtx.pull Vtx.M Vtx.single

def res (X : SNC R) (i : ℤ) : H X.family i →ₗ[R] (Cell.single X.U).HN i :=
  (single _ _).symm.toLinearMap.comp (pull derived (arr X) i)

lemma single_res (X : SNC R) (x) :
    single _ i (res X i x) = pull derived (arr X) i x :=
  (single _ _).apply_symm_apply _

lemma bijective [IsRegularRing R] [Algebra ℚ R] (X : SNC R) (i : ℤ) :
    Bijective (res X i) :=
  (single _ _).symm.bijective.comp (bij X i)

lemma point_res [IsRegularRing (Loc p)] (X : SNC (Loc p)) (x) :
    pointOp X.U i (res X i x) = res X i (nabla _ _ x) := by
  apply (single _ _).injective
  rw [single_point, single_res, single_res]
  exact nabla_pull (tr X) (Vtx.tr inferInstance) (.mk (fun _ => rfl) rfl) _ _

variable {X : SNC R} {Y : SNC S}

lemma res_pull (c : SnPair.Cart (Sp.map r) Y X) (x) :
    res Y i (pull derived c.log i x) =
      (Cell.Along.singleCart c.U).pullN i (res X i x) := by
  apply (single _ _).injective
  rw [single_pull, single_res, single_res]
  exact square derived (fromUnits_ext c.comm.eq) x

section Fiber

@[implicit_reducible]
def reOpen (X : SNC R) {U : SchFT R} (e : U ≅ X.U) : SNC R :=
  { X with
    U := U
    j := e.hom ≫ X.j
    openImm := by rw [SFT.comp_hom]; infer_instance
    range := by
      intro x
      change x ∈ Set.range (X.j.hom ∘ e.hom.hom) ↔ _
      rw [e.hom.hom.surjective.range_comp, X.range] }

variable (X) {U : SchFT S} (c : SFT.Cart (Sp.map r) U X.U)

abbrev fiber := reOpen (X.baseChange (Sp.map r)) (c.iso (X.cart (Sp.map r)).U)

def fiberCart : SnPair.Cart (Sp.map r) (fiber X c) X where
  bar := (X.cart (Sp.map r)).bar
  U := c
  comm := by
    let b := X.cart (Sp.map r)
    change ((c.iso b.U).hom.hom ≫ (X.baseChange _).j.hom) ≫ b.bar.hom = _
    rw [Category.assoc, b.comm.eq, ← Category.assoc, c.iso_hom]

variable [IsRegularRing R] [IsRegularRing S]

lemma fiberBC : (fiberCart X c).log.IsBC :=
  ⟨(LogCharts.boundary (fiber X c)).strict (LogCharts.boundary X)
      (fiberCart X c).log.hom (fun _ => rfl),
    unitsMap_strict _, (fiberCart X c).bar.pb⟩

end Fiber

section OnGood

variable [EvalFacts] [IsRegularRing R] {T : Theory}

variable (X)

lemma fiberRBC [IsRegularRing S] {U : SchFT S}
    (t : IsDR T) (c : SFT.Cart (Sp.map r) U X.U) :
    RBC T (fiberCart X c).log :=
  Vtx.rbc t (LogCharts.flat X) (inferInstanceAs (IsSFT X.bar.π)) (fiberBC X c)

lemma finite (t : IsDR T) (i : ℤ) : Module.Finite R (M T X.family i) :=
  finite_dr t (LogCharts.flat X) X.projective i

lemma finite_H (i : ℤ) : Module.Finite R (H X.family i) :=
  finite X .all i

lemma finite_N [Algebra ℚ R] (i : ℤ) :
    Module.Finite R ((Cell.single X.U).HN i) :=
  have := finite_H X i
  .of_surjective (res X i) (bijective X i).surjective

end OnGood

end Pair

lemma Loc.regular (p : K[X]) : IsRegularRing (Loc p) := by
  have s := Loc.smooth p
  have : Algebra.Smooth K (Loc p) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp s)
  exact IsRegularRing.of_smooth K (Loc p)

namespace Pair

attribute [local instance] Loc.regular

section
variable [EvalFacts] [CharZero K]

lemma tidy (nz : p ≠ 0) {U : SchFT (Loc p)} (h : HasGoodPair U) :
    Tidy (Cell.single U) := by
  obtain ⟨X, rfl⟩ := (good_iff U).mp h
  refine ⟨fun _ => inferInstanceAs (Smooth X.U.π), finite_N X, fun i => ?_⟩
  have := finite_N X i
  exact (point_leibniz inferInstance i).free nz

end

end Pair

theorem Regularity.of_hypotheses [EvalFacts] : Regularity where
  tidy F := Pair.tidy F.nonzero

/-! ## Hodge filtration -/

namespace Vtx

attribute [local irreducible] leF

variable (A : PL R) {m n : ℤ}

lemma lower (e : m ≤ n) (x) : ∃ y, inc m A i y = inc n A i x := by
  have h : ((incF m).app A.space).comp ((leF e).app A.space) = (incF n).app A.space :=
    congrArg (fun f => f.app A.space) (incF_leF e)
  refine ⟨((leF e).app A.space).H i x, ?_⟩
  have h' := congrArg (fun f => f.H i x) h
  rw [Cx.Hom.comp_H] at h'
  exact h'

lemma top (i : ℤ) : Surjective (inc 0 A i) :=
  (incF_qiso A.space le_rfl i).surjective

lemma bot (h : i < m) : Subsingleton (Cut m A i) :=
  (derivedF_isGE A.space m).H i h

end Vtx

namespace Pair

attribute [local instance] Loc.regular

def edge (X : SNC R) (i m : ℤ) :
    Cut m X.family i →ₗ[R] (Cell.single X.U).HN i :=
  (res X i).comp (inc m _ i)

def fil (X : SNC R) (i m : ℤ) : Submodule R ((Cell.single X.U).HN i) :=
  LinearMap.range (edge X i m)

section Field
open Geo
attribute [local irreducible] Cell.coh Cx.Hom.H res Deligne.extend

lemma from_res (X : SNC K) (x) :
    (Cell.single X.U).fromN i (res X i x) = Cell.singleFromLog i X x := by
  apply (Cell.singleD i X.U).injective
  refine (Cell.singleD_fromN ..).trans (Eq.trans ?_ (Cell.singleFromLog_eq i X x).symm)
  exact congrArg (((dRunit K).app (.op X.U)).H i) ((single_res X x).trans (pull_arr X x))

variable [HodgeComparison] (s : K →+* ℂ) (X : SNC K) (i m : ℤ)
include s

lemma inj : Injective (inc m X.family i) :=
  Cell.injective_Loginc s i m X

lemma fil_field :
    (Cell.single X.U).FD i m =
      LinearMap.range (((Cell.single X.U).fromN i).comp (edge X i m)) :=
  Submodule.ext fun x =>
    (Cell.sn_single_mem_FD s i m X x).trans (exists_congr fun y =>
      eq_iff_eq_cancel_right.mpr ((from_res X (inc m _ i y)).symm))

end Field

attribute [local irreducible] res Vtx.inc Vtx.pull Vtx.M

variable {m : ℤ}

lemma edge_pull {X : SNC R} {Y : SNC S} (c : SnPair.Cart (Sp.map r) Y X) (x) :
    edge Y i m (pull (derivedF m) c.log i x) =
      (Cell.Along.singleCart c.U).pullN i (edge X i m x) := by
  rw [edge, edge, LinearMap.comp_apply, LinearMap.comp_apply, ← pull_inc, res_pull]

lemma edge_mk (X : SNC R) (x) : edge X i m x = res X i (inc m _ _ x) := rfl

lemma transverse (X : SNC (Loc p)) :
    ∀ x ∈ fil X i m, pointOp X.U i x ∈ fil X i (m-1) := by
  rintro _ ⟨x,rfl⟩
  rw [edge_mk, point_res]
  obtain ⟨y,h⟩ := griffiths (tr X) m x
  exact ⟨y, by rw [edge_mk, h]⟩

section
variable (X : SNC R) (i : ℤ)

lemma anti : Antitone (fil X i) := by
  intro a b e
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,h⟩ := lower _ e x
  exact ⟨y, by rw [edge_mk, edge_mk, h]⟩

lemma fil_top [IsRegularRing R] [Algebra ℚ R] : fil X i 0 = ⊤ :=
  LinearMap.range_eq_top.mpr ((bijective X i).surjective.comp (Vtx.top _ _))

lemma fil_bot : fil X i (i+1) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨x,rfl⟩
  rw [(Vtx.bot _ (lt_add_one i)).allEq x 0, map_zero]; exact Submodule.zero_mem _

end

attribute [local irreducible] edge

variable [EvalFacts] [Geo.HodgeComparison]

/-- Injectivity on fibers from Hodge truncation on the base-changed good pair;
principal fiber sequence detects controls over the base. -/
lemma sat [IsRegularRing R] [IsPrincipalIdealRing R] [IsDomain R]
    [IsAlgClosed K] [Algebra K R] [Algebra.FiniteType K R] (ι : K →+* ℂ)
    (X : SNC R) (i m : ℤ) :
    FiberTest.Saturated (edge X i m) := by
  intro s hs x y h
  have := ι.charZero
  obtain ⟨r,hr⟩ := Vtx.point K hs
  have zero : r s = 0 := hr.zero
  let c := X.U.cart (Sp.map r)
  rw [← (fiberRBC X (.cut m) c).kernel hr]
  have hi : Injective (edge (fiber X c) i m) :=
    fun _ _ e => inj ι _ _ _ ((bijective (fiber X c) i).injective
      (by simpa only [edge_mk] using e))
  apply hi
  rw [edge_pull, h, map_zero, map_smulₛₗ, zero, zero_smul]

omit [EvalFacts] [Geo.HodgeComparison] in
private lemma span_transfer {A B C : Type} {D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module S C] [AddCommGroup D] [Module S D]
    (u : A →ₗ[R] B) (v : C →ₗ[S] D) {x : A → C} (bc : IsBC r x)
    (y : B → D) (e : ∀ a, v (x a) = y (u a)) :
    LinearMap.range v = Submodule.span S (y '' (LinearMap.range u : Set B)) := by
  rw [LinearMap.range_eq_map, ← bc.span_range, Submodule.map_span]
  congr 1
  change _ = y '' (Set.range u)
  rw [← Set.range_comp, ← Set.range_comp,
    show v ∘ x = y ∘ u from funext e]

lemma spec [IsRegularRing R] (X : SNC R)
    (free : ∀ i, Free R (Cut m X.family i))
    {ρ : R →+* ℂ} {Y : SchFT ℂ} (c : SFT.Cart (Sp.map ρ) Y X.U) :
    (Cell.single Y).FD i m =
      Submodule.span ℂ (((Cell.single Y).fromN i ∘ (Cell.Along.singleCart c).pullN i) ''
        (fil X i m : Set _)) :=
  (fil_field (RingHom.id _) (fiber X c) i m).trans
    (span_transfer (edge X i m) _
      ((fiberRBC X (.cut m) c).free_bc free i) _
      (fun x => congrArg ((Cell.single Y).fromN i) (edge_pull (fiberCart X c) x)))

lemma split {q : qbar[X]} (nz : q ≠ 0) (X : SNC (Loc q)) (i m : ℤ) :
    Free (Loc q) (Cut m X.family i) ∧ ∃ W, IsCompl (fil X i m) W :=
  have t := tidy nz ((good_iff X.U).mpr ⟨X,rfl⟩)
  have := t.finite i
  have := t.free i
  have := finite X (.cut m) i
  have := Loc.domain nz
  have := Loc.principal nz
  have h := sat (algebraMap qbar ℂ) X i m
  ⟨h.free,h.complement⟩

end Pair

open Pair

theorem Family.hasFiltration [EvalFacts] [Geo.HodgeComparison] {d : ℕ}
    (F : Family qbar d) (g : F.Good) : F.HasFiltration F.op := by
  obtain ⟨q,nz,U,aff,sm⟩ := F
  obtain ⟨X,rfl⟩ := (good_iff U).mp g
  have := Loc.regular q
  exact ⟨fil X d, anti X d, ⟨_,fil_top X d⟩, ⟨_,fil_bot X d⟩,
    fun m => (split nz X d m).2,
    fun m _ _ c => Pair.spec X (fun i => (split nz X i m).1) c,
    fun _ => Pair.transverse X⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
