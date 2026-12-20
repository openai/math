module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Covers
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.ValuativePairs
import Mathlib.Algebra.Category.Ring.FinitePresentation

/-!
# Reaching a post

Given an activity, take a schedule solving all elementary tasks, and
pass to the limit of rings. This gives a post; to see this we use the
valuation-pair criterion, along with approximation for finite
presentation. In particular we deduce `EnoughPosts`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open CategoryTheory Function Polynomial

variable {R : Type} [CommRing R] {p : ℕ}

/-! ## Two elementary tasks -/

/-- Trim a p-torsion element. -/
lemma trim_torsion (D : PolynomialModel R p) (x : D.A) (hx : PairJ p D.A x = 0) :
    ∃ (E : PolynomialModel R p) (f : E ⟶ D), Trim f ∧ f.rh x = 0 := by
  let I := Ideal.span {x}
  let Q := Ideal.Quotient.mk I
  have gi : GI p Q := by
    intro T _ hp
    refine ⟨fun _ _ h ↦ RingHom.ext ?_, ?_⟩
    · intro y; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact RingHom.congr_fun h y
    · intro g
      obtain ⟨l, rfl⟩ := (GI.loc p D.A hp).surjective g
      have h : I ≤ RingHom.ker (l.comp (PairJ p D.A)) := (Ideal.span_singleton_le_iff_mem _).mpr
        (by rw [RingHom.mem_ker, RingHom.comp_apply, hx, map_zero])
      exact ⟨Ideal.Quotient.lift I _ h, rfl⟩
  have : Algebra.FinitePresentation D.A (D.A ⧸ I) :=
    .quotient (Submodule.fg_span_singleton x)
  exact ⟨D.over (D.A ⧸ I) gi.ge.1, hom (Ideal.Quotient.mkₐ R I),
    ⟨Ideal.Quotient.mk_surjective, gi⟩,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)⟩

namespace RootChart

variable {A : Type} [CommRing A] (q : A[X])

abbrev ad := AdjoinRoot q
def d : ad q := ((derivative q).map (AdjoinRoot.of q)).eval (AdjoinRoot.root q)
abbrev B := Localization.Away (d q)

abbrev j : ad q →+* B q := algebraMap _ _
abbrev f : A →+* B q := algebraMap _ _
abbrev x := j q (AdjoinRoot.root q)

variable {T : Type} [CommRing T]

lemma lift (a : A →+* T) (y : T)
    (hy : (q.map a).eval y = 0) (u : IsUnit ((derivative (q.map a)).eval y)) :
    ∃ b : B q →+* T, b.comp (f q) = a ∧ b (x q) = y := by
  rw [eval_map] at hy
  let k := AdjoinRoot.lift a y hy
  have e : k.comp (AdjoinRoot.of q) = a := AdjoinRoot.lift_comp_of ..
  have e' : k (AdjoinRoot.root q) = y := AdjoinRoot.lift_root ..
  have v : IsUnit (k (d q)) := by
    rwa [d, ← eval_map_apply, map_map, e, e', ← derivative_map]
  let b : B q →+* T := IsLocalization.Away.lift _ v
  have s : b.comp (j q) = k := RingHom.ext (IsLocalization.Away.lift_eq _ v)
  exact ⟨b, show (b.comp (j q)).comp (AdjoinRoot.of q) = a by rw [s, e],
    (RingHom.congr_fun s _).trans e'⟩

lemma uniq {b c : B q →+* T} (e : b.comp (f q) = c.comp (f q)) (e' : b (x q) = c (x q)) :
    b = c :=
  IsLocalization.ringHom_ext (Submonoid.powers (d q)) (AdjoinRoot.ringHom_ext e e')

lemma spec (b : B q →+* T) (a : A →+* T) (e : b.comp (f q) = a) :
    (q.map a).eval (b (x q)) = 0 ∧ IsUnit ((derivative (q.map a)).eval (b (x q))) := by
  rw [← e]
  change (q.map ((b.comp (j q)).comp (AdjoinRoot.of q))).eval
      ((b.comp (j q)) (AdjoinRoot.root q)) = 0 ∧
    IsUnit ((derivative (q.map ((b.comp (j q)).comp (AdjoinRoot.of q)))).eval
      ((b.comp (j q)) (AdjoinRoot.root q)))
  constructor
  · rw [← map_map, eval_map_apply, eval_map, AdjoinRoot.eval₂_root, map_zero]
  · rw [derivative_map, ← map_map, eval_map_apply]
    exact (IsLocalization.Away.algebraMap_isUnit (d q)).map b

private lemma sq_zero (I : Ideal T) (hI : I^2=⊥) (a : T) (e : Ideal.Quotient.mk I a = 0) :
    a^2 = 0 := by
  have := Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp e) 2
  rwa [hI] at this

lemma smooth : GS p (f q) := by
  intro T _ _ I hI a b h
  let k := Ideal.Quotient.mk I
  let t := q.map a
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (b (x q))
  obtain ⟨eb, u⟩ := spec q b (k.comp a) h.symm
  have err : k (t.eval z) = 0 := by
    dsimp [t]
    rwa [← eval_map_apply, hz, map_map]
  have up (y : T) (hy : k y = b (x q)) : IsUnit ((derivative t).eval y) := by
    rw [← (show IsNilpotent I from ⟨2, hI⟩).isUnit_quotient_mk_iff, ← eval_map_apply, hy, ← derivative_map]
    simpa [t, map_map] using u
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (up z hz)
  let r := -(v * t.eval z)
  have hr : k r = 0 := by simp [r, err]
  have hy : k (z+r) = b (x q) := by rw [map_add, hr, add_zero, hz]
  have et : t.eval (z+r) = 0 := by
    rw [eval_add_of_sq_eq_zero _ _ _ (sq_zero I hI _ hr)]
    dsimp [r]; rw [mul_neg, ← mul_assoc, hv, one_mul, add_neg_cancel]
  obtain ⟨c, e, e'⟩ := lift q a _ et (up _ hy)
  exact ⟨c, e, uniq q (by rw [RingHom.comp_assoc, e, h]) (by rwa [RingHom.comp_apply, e'])⟩

lemma unramified : GU p (f q) := by
  intro T _ _ I hI b c e e'
  obtain ⟨ec, uc⟩ := spec q c _ rfl
  obtain ⟨eb, -⟩ := spec q b _ e
  let a := b (x q) - c (x q)
  have ha : Ideal.Quotient.mk I a = 0 := by
    dsimp [a];rw [map_sub, sub_eq_zero]
    exact RingHom.congr_fun e' _
  rw [show b (x q) = c (x q) + a by simp [a],
    eval_add_of_sq_eq_zero _ _ _ (sq_zero I hI _ ha), ec, zero_add] at eb
  have : a = 0 := uc.mul_left_cancel (by rwa [mul_zero])
  exact uniq q e (sub_eq_zero.mp this)

lemma etale : Algebra.Etale A (B q) := by
  have ge : GE 1 (f q) := ⟨smooth q, unramified q⟩
  exact ⟨ge.formallyEtale (by simp), .of_isLocalizationAway (d q)⟩

lemma iso (hx : ∀ a : A →+* T, q.map a = X) :
    Bijective (fun b : B q →+* T ↦ b.comp (f q)) := by
  constructor
  · intro b c h
    have eb := (spec q b _ rfl).1
    have ec := (spec q c _ rfl).1
    rw [hx, eval_X] at eb ec
    exact uniq q h (eb.trans ec.symm)
  · intro a
    obtain ⟨b, e, -⟩ := lift q a 0 (by simp [hx]) (by simp [hx])
    exact ⟨b, e⟩

end RootChart

open RootChart in
lemma nis_contract (D : PolynomialModel R p) (q : D.A[X]) :
    ∃ (E : PolynomialModel R p) (g : E ⟶ D), Nis g ∧ ∃ y, y = p * (q.map g.rh).eval y := by
  let t := X - C (p:D.A) * q
  have := etale t
  let E := D.over (B t) (RootChart.smooth t)
  let g : E ⟶ D := hom (IsScalarTower.toAlgHom R D.A (B t))
  refine ⟨E, g, ⟨?_, ?_⟩, x t, ?_⟩
  · change (algebraMap D.A (B t)).Etale; exact RingHom.etale_algebraMap.mpr (etale t)
  · intro T _ h
    apply iso
    intro a
    dsimp [t]
    rw [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, map_natCast, h, map_zero, zero_mul, sub_zero]
  · have eq := (spec t (RingHom.id _) (f t) rfl).1
    rw [RingHom.id_apply] at eq
    change ((X-C (p:D.A) * q).map (f t)).eval _ = 0 at eq
    rw [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, map_natCast, eval_sub,
      eval_X, eval_mul, eval_C, sub_eq_zero] at eq
    exact eq

namespace Activity.Stage

variable {D : PolynomialModel R p} {A : Activity D}

structure Apex (S : A.Stage) where
  B : Type
  [comm : CommRing B]
  [alg : Algebra R B]
  π (i) : (S.obj i).A →ₐ[R] B
  w {i j} (h : i ≤ j) : (π j).comp (S.map h).algh = π i
  factor {T : Type} [CommRing T] [Algebra R T] [Algebra.FinitePresentation R T]
    (g : T →ₐ[R] B) : ∃ i f, (π i).comp f = g
  eq {i} (x y : (S.obj i).A) :
    π i x = π i y → ∃ j, ∃ h : i ≤ j, (S.map h).rh x = (S.map h).rh y

attribute [instance] Apex.comm Apex.alg

open CategoryTheory Limits

lemma apex (S : A.Stage) : Nonempty (Apex S) := by
  let F : S.I ⥤ CommRingCat.{0} := {
    obj i := .of (S.obj i).A
    map f := CommRingCat.ofHom (S.map (leOfHom f)).rh
    map_id i := by
      change CommRingCat.ofHom (S.map (le_refl i)).rh = _
      rw [S.id]; rfl
    map_comp f g := by
      change CommRingCat.ofHom (S.map ((leOfHom f).trans (leOfHom g))).rh = _
      rw [← S.comp]; rfl }
  let O := CommRingCat.of R
  let α : (Functor.const _).obj O ⟶ F := {
    app i := CommRingCat.ofHom (algebraMap R (S.obj i).A)
    naturality := by
      intro i j f
      apply CommRingCat.hom_ext
      exact (S.map (leOfHom f)).comm.symm }
  obtain ⟨C, hC⟩ : ∃ C : Cocone F, Nonempty (IsColimit C) :=
    ⟨colimit.cocone F, ⟨colimit.isColimit F⟩⟩
  obtain ⟨hC⟩ := hC
  let base (i) := α.app i ≫ C.ι.app i
  have eq {i j} (h : i ≤ j) : base i = base j := by
    dsimp only [base]
    have nat := (α ≫ C.ι).naturality (homOfLE h)
    change 𝟙 O ≫ base j = base i ≫ 𝟙 C.pt at nat
    exact ((Category.comp_id (base i)).symm.trans nat.symm).trans (Category.id_comp (base j))
  let o : S.I := Classical.ofNonempty
  have toBase (i) : base i = base o := by
    obtain ⟨k, a, b⟩ := exists_ge_ge i o
    exact (eq a).trans (eq b).symm
  let := (show R →+* C.pt from (base o).hom).toAlgebra
  let π (i) : (S.obj i).A →ₐ[R] C.pt :=
    ⟨(C.ι.app i).hom, ConcreteCategory.congr_hom (toBase i)⟩
  refine ⟨⟨C.pt, π, ?_, ?_, ?_⟩⟩
  · intro i j h
    exact AlgHom.ext (ConcreteCategory.congr_hom (C.w (homOfLE h)))
  · intro T _ _ _ g
    obtain ⟨i, f, h, e⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit O F α
      (CommRingCat.ofHom (algebraMap R T)) C hC
      (show (algebraMap R T).FinitePresentation from RingHom.finitePresentation_algebraMap.mpr inferInstance)
      (CommRingCat.ofHom g.toRingHom)
      (fun i ↦ Eq.trans (by ext; exact g.commutes _) (toBase i).symm)
    exact ⟨i, ⟨f.hom, ConcreteCategory.congr_hom h⟩, AlgHom.ext (ConcreteCategory.congr_hom e.symm)⟩
  · intro i x y e
    let c := isColimitOfPreserves (forget CommRingCat) hC
    obtain ⟨j, f, g, t⟩ := (Types.FilteredColimit.isColimit_eq_iff _ c
      (i:=i) (j:=i) (xi:=x) (xj:=y)).mp e
    obtain rfl := Subsingleton.elim f g
    exact ⟨j, leOfHom f, t⟩

def Solved (S : A.Stage) : Prop := ∀ (i : S.I) (t : A.Task (S.obj i)),
  ∃ j, ∃ h : i ≤ j, A.solved t (S.map h)

namespace Apex
open Filter

variable {S : A.Stage} (P : S.Apex) {i j : S.I}

abbrev jRing (i) := (P.π i).toRingHom

lemma map (h : i ≤ j) (x : (S.obj i).A) :
    P.jRing j ((S.map h).rh x) = P.jRing i x :=
  AlgHom.congr_fun (P.w h) x

lemma eventually_eq {x y : (S.obj i).A} (e : P.jRing i x = P.jRing i y) :
    ∀ᶠ j in atTop, ∀ h : i ≤ j, (S.map h).rh x = (S.map h).rh y := by
  obtain ⟨j, h, t⟩ := P.eq x y e
  filter_upwards [eventually_ge_atTop j] with k a b
  rw [← S.comp h a, comp_rh, RingHom.comp_apply, t, RingHom.comp_apply]

lemma eventually_range (x : P.B) : ∀ᶠ i in atTop, ∃ y, P.jRing i y = x := by
  obtain ⟨i, f, e⟩ := P.factor (aeval x)
  filter_upwards [eventually_ge_atTop i] with j h
  exact ⟨(S.map h).rh (f X), (P.map h _).trans ((AlgHom.congr_fun e X).trans (aeval_X ..))⟩

lemma lift_dvd {x y : (S.obj i).A} (h : P.jRing i x ∣ P.jRing i y) :
    ∃ j, ∃ w : i ≤ j, (S.map w).rh x ∣ (S.map w).rh y := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨j, a, z, rfl⟩ := ((eventually_ge_atTop i).and (P.eventually_range z)).exists
  obtain ⟨k, b, e⟩ := P.eq ((S.map a).rh y) ((S.map a).rh x * z) (by
    change P.jRing j _ = P.jRing j _
    rwa [map_mul, P.map, P.map])
  exact ⟨k, a.trans b, (S.map b).rh z, by rw [← S.comp a b]; rw [map_mul] at e; exact e⟩

lemma nunit : ¬ IsUnit (p : P.B) := by
  intro h
  obtain ⟨i⟩ := S.ne
  obtain ⟨j, a, e⟩ := P.lift_dvd (x := (p : (S.obj i).A)) (y := 1)
    (by rwa [map_natCast, map_one, ← isUnit_iff_dvd_one])
  exact A.not_null (S.supported j) (by rwa [map_natCast, map_one, ← isUnit_iff_dvd_one] at e)

lemma poly (q : P.B[X]) : ∃ i, q ∈ lifts (P.jRing i) := by
  obtain ⟨i, h⟩ := ((eventually_all_finset q.support).mpr (fun n _ ↦ P.eventually_range (q.coeff n))).exists
  refine ⟨i, (lifts_iff_coeff_lifts q).mpr (fun n ↦ ?_)⟩
  by_cases e : q.coeff n = 0
  · exact ⟨0, by rw [map_zero, e]⟩
  · exact h n (mem_support_iff.mpr e)

lemma solve (s : Solved S) (t : A.Task (S.obj i)) :
    ∃ b, ∃ g : (t.S b).A →+* P.B, g.comp (t.f b).rh = P.jRing i := by
  obtain ⟨j, h, b, k, e⟩ := s i t
  refine ⟨b, (P.jRing j).comp k.rh, ?_⟩
  rw [RingHom.comp_assoc, ← comp_rh, e]
  exact RingHom.ext (P.map h)

lemma inj (s : Solved S) : Injective (PairJ p P.B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨i, y, rfl⟩ := (P.eventually_range x).exists
  obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (p:P.B)) _ _).mp hx
  obtain ⟨j, a, t⟩ := P.eq ((p:(S.obj i).A)^n * y) 0 (by rw [map_zero, map_mul, map_pow, map_natCast];exact e)
  obtain ⟨E, f, hf, ef⟩ := trim_torsion (S.obj j) ((S.map a).rh y) (by
    apply (IsLocalization.map_eq_zero_iff (Submonoid.powers (p:(S.obj j).A)) _ _).mpr
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    rwa [map_mul, map_pow, map_natCast, map_zero] at t)
  obtain ⟨b, g, w⟩ := P.solve s (A.trimTask hf)
  change E.A →+* P.B at g
  change g.comp f.rh = P.jRing j at w
  rw [← P.map a, ← w, RingHom.comp_apply, ef, map_zero]

private lemma side {x y : (S.obj i).A} (t : Cut _ x y)
    (g : t.L.A →+* P.B) (w : g.comp t.l.rh = P.jRing i) :
    P.jRing i x ∣ P.jRing i y :=
  ⟨g t.t, by rw [← w, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, t.left.eqn]⟩

lemma pair (s : Solved S) : ValPair p P.B := by
  apply valPair_of_comparable P.nunit (P.inj s)
  intro x n
  obtain ⟨i, y, rfl⟩ := (P.eventually_range x).exists
  obtain ⟨t⟩ : Nonempty (Cut (S.obj i) (p^n) y) := exists_cut (by
    rw [GC, map_pow, map_natCast]
    obtain ⟨z, e⟩ := isUnit_iff_exists_inv.mp ((unit_loc p (S.obj i).A).pow n)
    exact ⟨z, 0, by rw [zero_mul, add_zero, mul_comm z, e]⟩)
  obtain ⟨b, g, w⟩ := P.solve s (A.cutTask t)
  rw [← map_natCast (P.jRing i), ← map_pow]
  cases b with
  | true => exact .inl (P.side t g w)
  | false => exact .inr (P.side t.flip g w)

lemma contraction (s : Solved S) : contracts p P.B := by
  intro q
  obtain ⟨i, q, rfl⟩ := P.poly q
  change ∃ x, x = _ * (q.map (P.jRing i)).eval x
  obtain ⟨E, f, hf, y, ey⟩ := nis_contract (S.obj i) q
  obtain ⟨b, g, w⟩ := P.solve s (A.nisTask hf)
  change E.A →+* P.B at g
  change g.comp f.rh = P.jRing i at w
  refine ⟨g y, ?_⟩
  rw [← w, ← Polynomial.map_map, eval_map_apply, ← map_natCast g, ← map_mul, ← ey]

lemma roots (s : Solved S) : hasRoots p P.B := by
  have := (P.pair s).nontrivial_B
  have := (P.pair s).nontrivial_eta
  intro q hm hd sep
  obtain ⟨i, h⟩ := P.poly q
  obtain ⟨q, rfl, e, m⟩ := lifts_and_natDegree_eq_and_monic h hm
  rw [Polynomial.map_map, ← MixedTate.BG.Refine.sep_map m, RingHom.comp_apply] at sep
  obtain ⟨n, d⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (p:P.B)).mp sep
  rw [← map_natCast (P.jRing i) p, ← map_pow] at d
  obtain ⟨j, a, d'⟩ := P.lift_dvd d
  rw [map_pow, map_natCast] at d'
  have sig : GSep p (q.map (S.map a).rh) := by
    obtain ⟨l, _⟩ := (GI.loc p (S.obj j).A (unit_loc p P.B)).surjective
      ((PairJ p P.B).comp (P.jRing j))
    have := l.domain_nontrivial
    rw [GSep, Polynomial.map_map, ← MixedTate.BG.Refine.sep_map m, RingHom.comp_apply,
      IsLocalization.Away.algebraMap_isUnit_iff (p:(S.obj j).A)]
    exact ⟨n, d'⟩
  obtain ⟨t⟩ := exists_splitter ((ofDeg.of_monic m).map _) sig
  obtain ⟨b, g, w⟩ := P.solve s (A.splitTask t)
  change t.E.A →+* P.B at g
  change g.comp t.f.rh = _ at w
  let k : Fin q.natDegree := ⟨0, Nat.pos_of_ne_zero (e.trans_ne hd)⟩
  refine ⟨g (t.z k), ?_⟩
  have r : P.jRing i = (P.jRing j).comp (S.map a).rh :=
    (RingHom.ext (P.map a)).symm
  rw [r, ← Polynomial.map_map, ← w, ← Polynomial.map_map, eval_map_apply, t.orders.fac, eval_prod]
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp), map_zero]

lemma strict (s : Solved S) (g : Ground R p) : StrictPair p P.B :=
  (P.pair s).strict g (algebraMap R P.B) (P.contraction s) (P.roots s)

abbrev root (i) := (P.π i).comp (S.root i).algh

lemma root_eq (i j) : P.root i = P.root j := by
  have mono {i j} (h : i ≤ j) : P.root i = P.root j := by
    unfold root
    rw [← S.w h, comp_algh, ← AlgHom.comp_assoc, P.w]
  obtain ⟨k, a, b⟩ := exists_ge_ge i j
  exact (mono a).trans (mono b).symm

lemma support (i) {E : PolynomialModel R p} (f : E ⟶ D) (x : E.A →ₐ[R] P.B)
    (e : x.comp f.algh = P.root i) : A.Support f := by
  obtain ⟨j, u, rfl⟩ := P.factor x
  rw [P.root_eq i j, AlgHom.comp_assoc] at e
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R:=R) (A:=D.A)
  have ev (a : D.A) : ∀ᶠ k in atTop, ∀ h : j ≤ k,
      (S.map h).rh ((u.comp f.algh) a) = (S.map h).rh ((S.root j).algh a) :=
    P.eventually_eq (AlgHom.congr_fun e a)
  obtain ⟨k, h, t⟩ := ((eventually_ge_atTop j).and
    ((eventually_all_finset s).mpr (fun a _ ↦ ev a))).exists
  have fac : S.map h ≫ hom u ≫ f = S.root k := by
    rw [← S.w h]
    exact hom_ext (AlgHom.ext_of_adjoin_eq_top hs (fun a ha ↦ t a ha h))
  obtain ⟨Y, y, hy⟩ := S.supported k
  exact ⟨Y, y ≫ S.map h ≫ hom u, by rwa [Category.assoc, Category.assoc, fac]⟩

end Apex
end Activity.Stage

lemma Activity.post (g : Ground R p) {D : PolynomialModel R p} (A : Activity D) :
    ∃ (P : Post R p) (x : P.Pt D), ∀ (E : PolynomialModel R p) (f : E ⟶ D) (y : P.Pt E),
      y.comp f.algh = x → A.Support f := by
  obtain ⟨S, s⟩ := A.schedule
  obtain ⟨M⟩ := S.apex
  have h := M.strict s g
  let P : Post R p := {
    B := M.B
    hen := h.hen
    hen' := h.hen'
    closed := h.closed
    closed' := h.closed'
    nunit := h.nunit
    injective := h.inj
    test := h.test
    approx := by
      intro _ _ _ _ x
      obtain ⟨i, f, e⟩ := M.factor x
      exact ⟨S.obj i, f, M.π i, e⟩ }
  obtain ⟨i⟩ := S.ne
  exact ⟨P, M.root i, fun _ f y ↦ M.support i f y⟩

theorem EnoughPosts.assemblyStep : EnoughPosts := by
  intro R _ p g D S h
  by_contra e
  let A : Activity D := {
    active := fun f ↦ ¬ S.hit f
    start := e
    null := fun n x hx ↦ hx (S.null x n)
    trim := fun t x hx hy ↦ hx (S.trim x t hy)
    nis := fun n x hx hy ↦ hx (S.nis x n hy)
    cut := fun t x hx ↦ by
      by_contra! c
      exact hx (S.cut x t c.1 c.2)
    split := fun t x hx hy ↦ hx (S.split x t hy) }
  obtain ⟨P, x, k⟩ := A.post g
  obtain ⟨E, f, y, e', hit⟩ := h P x
  obtain ⟨_, a, ha⟩ := k E f y e'
  exact ha (S.mono a hit)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
