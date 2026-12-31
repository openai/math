module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ApproxArc.Polynomial
import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Inspection.Verify
import OAI.NumberTheory.Langlands.AG.ChartFin
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.EtaleVClosed
import OAI.NumberTheory.Langlands.AG.Equiv
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Verification of inspections under finite control

Passage from polynomial approximation to a charted-test version
with linear bound. Work with a finitely generated subalgebra
containing all coordinates and price tests of interest and such that
the chart is then obtained by perfection. The actual prices then
agree if below the target precision.

1. Algebra of a single chart (Gloss).
2. Equation test and generator control there (patch).
3. Equality of low prices via comparability of ideals (price).
4. Globalization to an inspection on an arbitrary wall.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ApproxArc
open _root_.CategoryTheory AG Space MvPolynomial

noncomputable section

variable {k : Type} [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

lemma valPerf (A : ValEnv k) (h : IsAlgClosed A.K) : PerfectRing A.R p := by
  have := ZeroCast.charP A.R p
  exact (VClosed.of_frac A.K).perfect p

/-- Adjoin all roots to the coordinate ring. -/
structure Gloss {C B : CommAlgCat.{0} k} (f : C →ₐ[k] B) : Prop where
  power (b) : ∃ n : ℕ, ∃ x, b ^ p ^ n = f x
  extend (A : ValEnv k) (h : IsAlgClosed A.K) (a : C →ₐ[k] A.R) :
    ∃ g : B →ₐ[k] A.R, g.comp f = a

lemma gloss (C : CommAlgCat.{0} k) [Nontrivial C] :
    ∃ B : CommAlgCat.{0} k, PerfectRing B p ∧ ∃ f, Gloss p (C := C) (B := B) f := by
  have := ZeroCast.charP C p
  let r := PerfectClosure.of C p
  let := (r.comp (algebraMap k C)).toAlgebra
  let B := CommAlgCat.of k (PerfectClosure C p)
  let f : C →ₐ[k] B := {r with commutes' := fun _ => rfl}
  refine ⟨B, inferInstanceAs (PerfectRing (PerfectClosure C p) p), f, ⟨?_,?_⟩⟩
  · intro b
    obtain ⟨⟨n,x⟩,rfl⟩ := PerfectClosure.mk_surjective C p b
    refine ⟨n,x,?_⟩
    change PerfectClosure.mk C p _ ^ p ^ n = _
    rw [← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]; rfl
  intro A h a
  have := valPerf p A h
  have := ZeroCast.charP A.R p
  let g : B →+* A.R := PerfectClosure.lift C p A.R a.toRingHom
  have hg (x) : g (f x) = a x :=
    DFunLike.congr_fun ((PerfectClosure.lift _ p _).symm_apply_apply a.toRingHom) x
  exact ⟨{g with commutes' := fun z => (hg _).trans (a.commutes z)}, DFunLike.ext _ _ hg⟩

variable {p} {C B : CommAlgCat.{0} k} {f : C →ₐ[k] B} (gl : Gloss p f)

lemma powinj (p : ℕ) [Fact p.Prime] [CharP k p]
    (D : CommAlgCat.{0} k) [IsDomain D] (n : ℕ) :
    Function.Injective (fun x : D => x ^ p ^ n) := by
  have := ZeroCast.charP D p
  simp only [← iterate_frobenius]
  exact (frobenius_inj D p).iterate n

section
include gl

lemma sweep {T : Type} (q : MvPolynomial T k →ₐ[k] B)
    (surj : ∀ x, f x ∈ q.range) (J : Ideal B)
    (A : ValEnv k) (h : IsAlgClosed A.K) (y : MvPolynomial T k →ₐ[k] A.R)
    (hy : J.comap q ≤ RingHom.ker y) :
    ∃ g : B →ₐ[k] A.R, J.map g = ⊥ ∧ ∀ t, g (q t) = y t := by
  let u := f.codRestrict q.range surj
  let v : q.range →ₐ[k] A.R := q.rangeRestrict.liftOfSurjective
    (by rintro ⟨_,t,rfl⟩; exact ⟨t,rfl⟩)
    y (by intro x hx; exact hy (show q x ∈ J from by
      rw [show q x = 0 from congrArg Subtype.val (show q.rangeRestrict x = 0 from hx)]
      exact J.zero_mem))
  obtain ⟨g,e⟩ := gl.extend A h (v.comp u)
  have same (z : q.range) : g z.val = v z := by
    obtain ⟨n,x,hx⟩ := gl.power z.val
    apply powinj p A.R n
    dsimp only
    rw [← map_pow, ← map_pow, hx, show z ^ p ^ n = u x from Subtype.ext hx]
    exact DFunLike.congr_fun e x
  have eval (t) : g (q t) = y t :=
    (same (q.rangeRestrict t)).trans (AlgHom.liftOfSurjective_apply ..)
  refine ⟨g,(Ideal.map_eq_bot_iff_le_ker g).mpr ?_,eval⟩
  intro z hz
  obtain ⟨n,x,hx⟩ := gl.power z
  obtain ⟨t,ht⟩ := surj x
  have ne : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  change g z = 0
  apply powinj p A.R n
  dsimp only
  change q t = _ at ht
  rw [← map_pow,hx,← ht,eval,zero_pow ne]
  exact hy (show q t ∈ J from ht.symm ▸ (hx ▸ J.pow_mem_of_mem hz _ (Nat.pos_of_ne_zero ne)))

open IsLocalRing

lemma reach {T : Type} (z : T → B)
    (surj : ∀ x, f x ∈ (aeval z : MvPolynomial T k →ₐ[k] B).range)
    (A : ValEnv k) (a b : B →ₐ[k] A.R)
    {d} (pos : 0 < d) (h : ∀ i, Deep A d (A.ι (b (z i) - a (z i)))) (x) :
    ¬ IsUnit (b x - a x) := by
  let m := maximalIdeal A.R
  let D := CommAlgCat.of k (A.R ⧸ m)
  have : IsDomain D := inferInstanceAs (IsDomain (A.R ⧸ m))
  let r : A.R →ₐ[k] D := Ideal.Quotient.mkₐ k m
  have e (y w) : r y = r w ↔ ¬ IsUnit (y - w) := Ideal.Quotient.eq
  have same : (r.comp b).comp (aeval z) = ((r.comp a).comp (aeval z) :
      MvPolynomial T k →ₐ[k] D) := by
    ext i
    simp only [AlgHom.comp_apply,aeval_X,e]
    intro u
    have lt := pos.trans_le ((h i).ord (mt A.ι_eq_zero.mp u.ne_zero))
    rw [A.val_isUnit u] at lt
    exact lt.false
  obtain ⟨n,y,hy⟩ := gl.power x
  obtain ⟨t,ht⟩ := surj y
  apply (e ..).mp
  apply powinj p D n
  dsimp only
  simp only [← map_pow,hy,← ht]
  exact DFunLike.congr_fun same t
lemma patch [Algebra.FiniteType k C] (J : Ideal B)
    {z : Set B} (hz : z.Finite) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A : ValEnv k), IsAlgClosed A.K →
      ∀ (a : B →ₐ[k] A.R) (d : ℝ), 0 < d → D * d ≤ A.vIdeal (J.map a) →
      ∃ b : B →ₐ[k] A.R, J.map b = ⊥ ∧ (∀ x, ¬ IsUnit (b x - a x)) ∧
        ∀ x ∈ z, Deep A d (A.ι (b x - a x)) := by
  obtain ⟨s,hs⟩ := (Algebra.FiniteType.out (R:=k) (A:=C))
  let t := z ∪ f '' (s : Set C)
  have : Finite t := (hz.union (s.finite_toSet.image f)).to_subtype
  let q : MvPolynomial t k →ₐ[k] B := aeval Subtype.val
  have surj x : f x ∈ q.range := by
    have : Algebra.adjoin k (s : Set C) ≤ q.range.comap f :=
      Algebra.adjoin_le (fun y hy => show f y ∈ q.range from
        ⟨X ⟨_,Or.inr ⟨y,hy,rfl⟩⟩,aeval_X ..⟩)
    rw [hs] at this
    exact this (show x ∈ (⊤ : Subalgebra k C) from trivial)
  obtain ⟨u,hu⟩ := IsNoetherian.noetherian (J.comap q)
  obtain ⟨D,hD,h⟩ := polynomial u.finite_toSet
  refine ⟨D,hD,?_⟩
  intro A alg a d pos depth
  have test r (hr : r ∈ (u : Set (MvPolynomial t k))) :
      Deep A (D * d) (A.ι (aeval (fun x : t => a x.val) r)) := by
    rw [← comp_aeval_apply]
    have qm : q r ∈ J := show r ∈ J.comap q from hu ▸ Ideal.subset_span hr
    rcases eq_or_ne (a (q r)) 0 with e|ne
    · exact .inl (A.ι_eq_zero.mpr e)
    · exact .inr (depth.trans (A.vIdeal_le (Ideal.mem_map_of_mem _ qm) ne))
  obtain ⟨y,ye,yn⟩ := h A alg d pos _ test
  obtain ⟨b,v,e⟩ := sweep gl q surj J A alg (aeval y)
    (by rw [← hu]; exact Ideal.span_le.mpr ye)
  have near (x : t) : Deep A d (A.ι (b x.val - a x.val)) := by
    have := e (X x)
    simp only [q,aeval_X] at this
    rw [this]
    exact yn x
  exact ⟨b,v,reach gl Subtype.val surj A a b pos near,fun x hx => near ⟨x,Or.inl hx⟩⟩

end

section

variable (A : ValEnv k) (d : ℝ)

def cut : Ideal A.R where
  carrier := {x | Deep A d (A.ι x)}
  zero_mem' := .inl A.ι.hom.map_zero
  add_mem' {x y} hx hy := by
    change Deep A d (A.ι.hom _)
    rw [map_add]
    exact Deep.add hx hy
  smul_mem' x y hy := by
    change Deep A d (A.ι (x * y))
    rw [mul_comm,A.ι_mul]
    exact Deep.mul_right hy (deep_int _)

lemma price {I : Ideal B} {z : Set B} (hz : Ideal.span z = I)
    {a b : B →ₐ[k] A.R}
    (h : ∀ x ∈ z, Deep A d (A.ι (b x - a x)))
    (ne : I.map a ≠ ⊥) (lt : A.vIdeal (I.map a) < d) :
    I.map b = I.map a := by
  have not_cut : ¬ I.map a ≤ cut A d := by
    intro e
    obtain ⟨x,xm,xn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    refine lt.not_ge (le_csInf ⟨_,x,xm,xn,rfl⟩ ?_)
    rintro _ ⟨y,ym,yn,rfl⟩
    exact Deep.ord (e ym) (mt A.ι_eq_zero.mp yn)
  have agree (H : Ideal A.R) (ge : cut A d ≤ H) :
      I.map a ≤ H ↔ I.map b ≤ H := by
    rw [Ideal.map_le_iff_le_comap,Ideal.map_le_iff_le_comap,← hz,
      Ideal.span_le,Ideal.span_le]
    constructor
    · intro e x hx
      have : b x - a x ∈ H := ge (h x hx)
      exact (H.sub_mem_iff_left (e hx : a x ∈ H)).mp this
    · intro e x hx
      have : b x - a x ∈ H := ge (h x hx)
      exact (H.sub_mem_iff_right (e hx : b x ∈ H)).mp this
  have mono (H : Ideal A.R) (ne : ¬ H ≤ cut A d) : cut A d ≤ H :=
    (total_of (· ≤ ·) H _).resolve_left ne
  exact le_antisymm ((agree _ (mono _ not_cut)).mp le_rfl)
    ((agree _ (mono _ (mt (agree _ le_rfl).mpr not_cut))).mpr le_rfl)

end
variable {X : Space k} (q : Inspection X)
variable (J : QIdeal X) (s : Set (QIdeal X))

def Need (D : ℝ) (A : ValEnv k) (x : q.space A.R) :=
  ∀ d : ℝ, 0 < d → D * d ≤ A.vIdeal (J.val (q.over.app x)) →
    ∃ y : q.space A.R, q.Near A d x y ∧ J.val (q.over.app y) = ⊥ ∧
      ∀ I ∈ s, I.val (q.over.app x) ≠ ⊥ → A.vIdeal (I.val (q.over.app x)) < d →
        I.val (q.over.app y) = I.val (q.over.app x)

include gl

lemma check [Algebra.FiniteType k C] (fin : s.Finite) (fg : ∀ I ∈ s, (I : QIdeal X).FG)
    (x : q.space B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A : ValEnv k), IsAlgClosed A.K →
      ∀ a : B ⟶ A.R, Need q J s D A (q.space.map a x) := by
  choose z hz using fun i : s => fg i.val i.property (q.over.app x)
  have := fin.to_subtype
  have := q.finite
  have zfin : (Set.range (fun i => q.coord i x) ∪ ⋃ i, (z i : Set B)).Finite :=
    (Set.finite_range _).union (Set.finite_iUnion fun i => (z i).finite_toSet)
  obtain ⟨D,pos,act⟩ := patch gl (J.val (q.over.app x)) zfin
  refine ⟨D,pos,?_⟩
  intro A alg a d hd depth
  rw [q.over.naturality,J.naturality] at depth
  obtain ⟨b,zero,agree,h⟩ := act A alg a.hom d hd depth
  refine ⟨q.space.map (CommAlgCat.ofHom b) x,⟨?_,?_⟩,?_,?_⟩
  · intro i
    rw [← q.map,← q.map]
    rcases h (q.coord i x) (.inl ⟨_,rfl⟩) with e|e
    · exact .inl (sub_eq_zero.mp (A.ι_eq_zero.mp e)).symm
    · exact .inr e
  · intro _ φ kill
    rw [← q.space.map_comp,← q.space.map_comp]
    congr 1
    ext w
    have eq : φ.hom (b w - a.hom w) = 0 := kill _ (agree w)
    rw [map_sub,sub_eq_zero] at eq
    exact eq.symm
  · rw [q.over.naturality,J.naturality]
    exact zero
  · intro I mem
    rw [q.over.naturality,q.over.naturality,I.naturality,I.naturality]
    exact price A d (a:=a.hom) (b:=b) (hz ⟨I,mem⟩) (fun w hw => h w
      (.inr (Set.mem_iUnion.mpr ⟨⟨I,mem⟩,hw⟩)))

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ApproxArc

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space ApproxArc IsLocalRing

public theorem Inspection.verifyAPI (k : Type) [Field k] : Inspection.VerifyAPI k where
  replaceMany := by
    intro X q J _ s fin fg
    obtain ⟨U,g,chart,surj⟩ := q.charted.atlas
    obtain ⟨p,pr,ch,perf,Y,qp,⟨e⟩⟩ := chart.domain
    let m := e.hom ≫ perfection.proj p Y
    have mPerf : PerfectEquiv p m :=
      (PerfectEquiv.of_isIso p _).comp (PerfectEquiv.proj p Y)
    have localD (c : Chart Y) : ∃ D : ℝ, ∀ (A : ValEnv k), IsAlgClosed A.K →
        ∀ (x : U A.R) (a : c.A ⟶ A.R), Y.map a c.x = m.app x →
        Need q J s D A (g.app x) := by
      cases subsingleton_or_nontrivial c.A
      · refine ⟨1,fun A _ x a => ?_⟩
        exact (zero_ne_one (α:=A.R) (by
          rw [← map_zero a.hom,← map_one a.hom,Subsingleton.elim (0:c.A) 1])).elim
      obtain ⟨B,bperf,f,gl⟩ := gloss p c.A
      have := (QP.finiteType Y).locallyFiniteType.ft_chart_rat c.isChart
      obtain ⟨w,ew⟩ := (mPerf B).surjective (Y.map (CommAlgCat.ofHom f) c.x)
      obtain ⟨D,_,works⟩ := check gl q J s fin fg (g.app w)
      refine ⟨D,?_⟩
      intro A alg x a hx
      have := valPerf p A alg
      obtain ⟨b,hb⟩ := gl.extend A alg a.hom
      have eb : CommAlgCat.ofHom f ≫ CommAlgCat.ofHom b = a := by
        ext
        exact DFunLike.congr_fun hb _
      have eq : U.map (CommAlgCat.ofHom b) w = x := by
        apply (mPerf A.R).injective
        rw [m.naturality,ew,← Y.map_comp,eb,hx]
      rw [← eq,g.naturality]
      exact works A alg _
    obtain ⟨n,c,cover⟩ := Chart.fin_cover Y
    choose D works using fun i => localD (c i)
    obtain ⟨r,bdd⟩ := (Set.finite_range D).bddAbove
    refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
    intro A alg x d hd depth
    obtain ⟨u,hu⟩ := surj (point x (closedPoint A.R))
    obtain ⟨w,rfl,_⟩ := chart.etale.lift_vClosed (VClosed.of_frac A.K) x u hu
    obtain ⟨i,mem⟩ := cover (point (m.app w) (closedPoint A.R))
    have incl : Set.range (point (m.app w)) ⊆ (c i).range := by
      rintro _ ⟨t,rfl⟩
      exact ((specializes_closedPoint t).map (continuous_point _)).mem_open (c i).isOpen_range mem
    obtain ⟨a,ea⟩ := (c i).isChart.factor _ incl
    exact works i A alg w a ea d hd ((mul_le_mul_of_nonneg_right
      ((bdd ⟨i,rfl⟩).trans (le_max_left r 1)) hd.le).trans depth)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
