module

import Mathlib.AlgebraicGeometry.AffineScheme

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Center
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Varying points of a scheme

Let R be a sheaf of local rings. Over a site chart, `R.GoodPoints` expresses regular
variation of a family of points of a scheme, valued in R. The definition is very minimal:
allow any affine parametrizations, then saturate by locality.
For a global family this is equivalent to `RegularCenter`.

We provide two main results, used for mapping this site to sites associated with schemes
(e.g. the étale site).
* `lift`: any lift at one site point along an lfp scheme morphism spreads to a neighborhood.
* `local_eq`: lifts that coincide at a site point agree locally.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {U V : S.Obj} {p : S.pt}

/-! ### Finite tuples -/

lemma Site.refine_finset {I : Type*} (u : S.ptOver U p) (s : Finset I)
    (P : I → ∀ {V : S.Obj}, S.ptOver V p → (V ⟶ U) → Prop)
    (res : ∀ i {V W : S.Obj} (w : S.ptOver W p) (a : W ⟶ V) (b : V ⟶ U),
      P i (S.map a p w) b → P i w (a ≫ b))
    (h : ∀ i ∈ s, ∃ (V : S.Obj) (v : S.ptOver V p) (a : V ⟶ U), S.map a p v = u ∧ P i v a) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (a : V ⟶ U), S.map a p v = u ∧ ∀ i ∈ s, P i v a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, u, 𝟙 U, S.map_id .., by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V, v, a, rfl, hs⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨W, w, b, hb, hi⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨Z, z, d, c, rfl, rfl, sq⟩ := S.refine_square b a w v hb
    refine ⟨Z, z, c ≫ a, S.map_comp .., fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [← sq]
      exact res _ _ _ _ hi
    · exact res _ _ _ _ (hs _ hj)

namespace Sheets
variable {M : S.pt → Type*} (a : Sheets M) {I : Type*}

lemma exists_good_tuple [Finite I] (u : S.ptOver U p) (x : I → M p) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (j : V ⟶ U), S.map j p v = u ∧
      ∃ s : I → S.Fam M V, (∀ i, a.Good (s i)) ∧ ∀ i, s i p v = x i := by
  let := Fintype.ofFinite I
  obtain ⟨V, v, j, hj, h⟩ := Site.refine_finset u Finset.univ
    (fun i V v _ => ∃ s : S.Fam M V, a.Good s ∧ s p v = x i)
    (by rintro i _ _ _ f _ ⟨s, hs, h⟩; exact ⟨_, hs.res f, h⟩)
    (fun i _ => a.exists_good_over u (x i))
  choose s hs hs' using fun i => h i (Finset.mem_univ _)
  exact ⟨V, v, j, hj, s, hs, hs'⟩

lemma local_eq_finset (F : Finset I) {s t : I → S.Fam M U}
    (hs : ∀ i, a.Good (s i)) (ht : ∀ i, a.Good (t i))
    (u : S.ptOver U p) (he : ∀ i ∈ F, s i p u = t i p u) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (a : V ⟶ U), S.map a p v = u ∧
      ∀ i ∈ F, ∀ q z, s i q (S.map a q z) = t i q (S.map a q z) :=
  Site.refine_finset u F
    (fun i _ _ f => ∀ q z, s i q (S.map f q z) = t i q (S.map f q z))
    (fun i _ _ _ f g h q z => by rw [S.map_comp]; exact h q _)
    (fun i hi => a.local_eq (hs i) (ht i) u (he i hi))

end Sheets

namespace RingSh

/-! ### Affine points -/

section Algebra
variable {A B : Type*} [CommRing A] [CommRing B]

/-- Regular variation for maps into the stalks. -/
def GoodEval (R : RingSh S) (x : S.Fam (fun q => A →+* R q) U) : Prop :=
  ∀ a, R.sheets.Good (fun q t => x q t a)

namespace GoodEval

variable {R : RingSh S} {x : S.Fam (fun q => A →+* R q) U}

lemma res (hx : R.GoodEval x) (i : V ⟶ U) :
    R.GoodEval (fun q t => x q (S.map i q t)) :=
  fun a => (hx a).res i

open MvPolynomial in
lemma eval₂ (hx : R.GoodEval x) {I : Type*} {s : I → S.Fam R U}
    (hs : ∀ i, R.sheets.Good (s i)) :
    R.GoodEval (fun q t => eval₂Hom (x q t) (fun i => s i q t)) := by
  intro P
  induction P using induction_on with
  | C a => simp_rw [eval₂Hom_C]; exact hx a
  | add _ _ h k => simp_rw [map_add]; exact h.add k
  | mul_X _ i h => simp_rw [map_mul, eval₂Hom_X']; exact h.mul (hs i)

/-- Lifts through f spread locally. -/
def Lifts (R : RingSh S) (f : A →+* B) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃x : S.Fam (fun q => A →+* R q) U⦄, R.GoodEval x →
    ∀ {p : S.pt} (u : S.ptOver U p) (y : B →+* R p), y.comp f = x p u →
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∃ z : S.Fam (fun q => B →+* R q) V, R.GoodEval z ∧ z p v = y ∧
        ∀ q t, (z q t).comp f = x q (S.map i q t)

lemma Lifts.comp {D : Type*} [CommRing D] {f : A →+* B} {g : B →+* D}
    (hg : Lifts R g) (hf : Lifts R f) : Lifts R (g.comp f) := by
  intro U x hx p u y hy
  obtain ⟨V, v, i, rfl, z, hz, hzy, hzx⟩ := hf hx u (y.comp g) hy
  obtain ⟨W, w, j, rfl, z', hz', hzy', hz'z⟩ := hg hz v y hzy.symm
  refine ⟨W, w, j ≫ i, S.map_comp .., z', hz', hzy', fun q t => ?_⟩
  rw [← RingHom.comp_assoc, hz'z, hzx, S.map_comp]

open MvPolynomial in
lemma Lifts.poly {I : Type*} [Finite I] : Lifts R (C : A →+* MvPolynomial I A) := by
  intro U x hx p u y hy
  obtain ⟨V, v, i, rfl, s, hs, hsy⟩ := R.sheets.exists_good_tuple u (fun j => y (X j))
  refine ⟨V, v, i, rfl, _, (hx.res i).eval₂ hs, ?_,
    fun q t => RingHom.ext fun a => eval₂Hom_C _ _ a⟩
  refine ringHom_ext (fun a => ?_) (fun j => ?_)
  · rw [eval₂Hom_C, ← hy]; rfl
  · rw [eval₂Hom_X', hsy]

lemma Lifts.quot {f : A →+* B} (hf : Function.Surjective f) (fg : (RingHom.ker f).FG) :
    Lifts R f := by
  intro U x hx p u y hy
  obtain ⟨F, hF⟩ := fg
  change Ideal.span (F : Set A) = _ at hF
  have e : ∀ a ∈ F, x p u a = 0 := by
    intro a ha
    have hm : a ∈ RingHom.ker f := hF ▸ Ideal.subset_span ha
    rw [← hy, RingHom.comp_apply, RingHom.mem_ker.mp hm, map_zero]
  obtain ⟨V, v, i, rfl, h⟩ := R.sheets.local_eq_finset F hx (fun _ => R.good_zero) u e
  have l (q) (t : S.ptOver V q) :
      RingHom.ker f ≤ RingHom.ker (x q (S.map i q t)) := by
    rw [← hF]
    exact Ideal.span_le.mpr fun a ha => RingHom.mem_ker.mpr (h a ha q t)
  let z q t := f.liftOfSurjective hf ⟨_, l q t⟩
  have hz (q t) : (z q t).comp f = x q (S.map i q t) := f.liftOfSurjective_comp ..
  refine ⟨V, v, i, rfl, z, fun b => ?_, ?_, hz⟩
  · obtain ⟨a, rfl⟩ := hf b
    exact (hx.res i a).congr fun q t => DFunLike.congr_fun (hz q t).symm a
  · apply RingHom.ext
    intro b
    obtain ⟨a, rfl⟩ := hf b
    exact DFunLike.congr_fun ((hz p v).trans hy.symm) a

lemma lifts {f : A →+* B} (hf : f.FinitePresentation) : Lifts R f := by
  let := f.toAlgebra
  obtain ⟨n, g, surj, fg⟩ := (show Algebra.FinitePresentation A B from hf).out
  have h : g.toRingHom.comp MvPolynomial.C = f :=
    RingHom.ext fun a => g.commutes a
  exact h ▸ Lifts.comp (Lifts.quot surj fg) Lifts.poly

lemma local_eq {f : A →+* B} (hf : f.FiniteType) {s t : S.Fam (fun q => B →+* R q) U}
    (hs : R.GoodEval s) (ht : R.GoodEval t)
    (hc : ∀ q z, (s q z).comp f = (t q z).comp f)
    (u : S.ptOver U p) (he : s p u = t p u) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∀ q z, s q (S.map i q z) = t q (S.map i q z) := by
  let := f.toAlgebra
  obtain ⟨F, hF⟩ := (show Algebra.FiniteType A B from hf).out
  obtain ⟨V, v, i, rfl, h⟩ := R.sheets.local_eq_finset F hs ht u fun b _ => DFunLike.congr_fun he b
  refine ⟨V, v, i, rfl, fun q z => RingHom.ext fun b => ?_⟩
  have hb : b ∈ Algebra.adjoin A (F : Set B) := hF.symm ▸ trivial
  induction hb using Algebra.adjoin_induction with
  | mem b hb => exact h b hb q z
  | algebraMap a => exact DFunLike.congr_fun (hc q _) a
  | add _ _ _ _ hl hr => rw [map_add, map_add, hl, hr]
  | mul _ _ _ _ hl hr => rw [map_mul, map_mul, hl, hr]

end GoodEval
end Algebra

/-! ### Definition -/

universe w

variable {A B : Type w} [CommRing A] [CommRing B] {X Y : Scheme.{w}}

/-- A family of points of X over the site chart U varies regularly if locally it can be
parametrized from an affine scheme. -/
def GoodPoints (R : RingSh S) (x : S.Fam (fun q => X.pt (R q)) U) : Prop :=
  ∀ p (u : S.ptOver U p),
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∃ (A : Type w) (_ : CommRing A) (a : Sp A ⟶ X)
        (s : S.Fam (fun q => (Sp A).pt (R q)) V),
        R.GoodEval (fun q z => (s q z).toRingHom) ∧ ∀ q z, a.pt (s q z) = x q (S.map i q z)

namespace GoodPoints

variable {R : RingSh S} {x : S.Fam (fun q => X.pt (R q)) U}

lemma congr (hx : R.GoodPoints x) {y : S.Fam (fun q => X.pt (R q)) U}
    (e : ∀ q z, x q z = y q z) : R.GoodPoints y :=
  (show x = y from funext fun q => funext (e q)) ▸ hx

lemma post (hx : R.GoodPoints x) (f : X ⟶ Y) :
    R.GoodPoints (fun q z => f.pt (x q z)) := by
  intro p u
  obtain ⟨V, v, i, rfl, A, _, a, s, hs, e⟩ := hx p u
  exact ⟨V, v, i, rfl, A, _, a ≫ f, s, hs, fun q z => by rw [Scheme.pt.pt_comp, e]⟩

lemma locality (h : ∀ p (u : S.ptOver U p),
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      R.GoodPoints (fun q z => x q (S.map i q z))) : R.GoodPoints x := by
  intro p u
  obtain ⟨V, v, i, rfl, h'⟩ := h p u
  obtain ⟨W, w, j, rfl, h''⟩ := h' p v
  exact ⟨W, w, j ≫ i, S.map_comp .., by simpa only [S.map_comp] using h''⟩

lemma res (hx : R.GoodPoints x) (f : V ⟶ U) :
    R.GoodPoints (fun q z => x q (S.map f q z)) := by
  intro p v
  obtain ⟨W, w, i, h, A, _, a, s, hs, e⟩ := hx p (S.map f p v)
  obtain ⟨Z, z, k, j, rfl, rfl, sq⟩ := S.refine_square i f w v h
  exact ⟨Z, z, j, rfl, A, _, a, fun q t => s q (S.map k q t), hs.res k,
    fun q t => by rw [e, ← S.map_comp, sq, S.map_comp]⟩

section Sp

variable {s : S.Fam (fun q => (Sp A).pt (R q)) U}

lemma of_sp (hs : R.GoodEval (fun q z => (s q z).toRingHom)) : R.GoodPoints s :=
  fun p u => ⟨U, u, 𝟙 _, S.map_id .., A, _, 𝟙 _, s, hs, fun q z => by simp⟩

private lemma comp_pre {D : Type w} [CommRing D] (a : Sp B ⟶ Sp A) (s : (Sp B).pt D) :
    s.toRingHom.comp (Sp.pre a) = (a.pt s).toRingHom := by
  nth_rw 2 [← Sp.map_pre a]
  rw [Sp.map_pt, Sp.toRingHom_pt]

lemma sp (hs : R.GoodPoints s) : R.GoodEval (fun q z => (s q z).toRingHom) := by
  intro b
  apply R.sheets.locality
  intro p u
  obtain ⟨V, v, i, rfl, B, _, a, t, ht, e⟩ := hs p u
  refine ⟨V, v, i, rfl, (ht (Sp.pre a b)).congr fun q z => ?_⟩
  dsimp only
  rw [← e]
  exact DFunLike.congr_fun (comp_pre a _) b

end Sp

/-! ### Functoriality -/

lemma map (hx : R.GoodPoints x) {R' : RingSh S} (i : R.Hom R') :
    R'.GoodPoints (fun q z => (x q z).map (i q)) := by
  intro p u
  obtain ⟨V, v, j, rfl, A, _, a, s, hs, e⟩ := hx p u
  refine ⟨V, v, j, rfl, A, _, a, fun q z => (s q z).map (i q), fun b => ?_,
    fun q z => by rw [Scheme.pt.pt_map, e]⟩
  simp_rw [Sp.toRingHom_map]
  exact i.good (hs b)

section
variable {T : Site} {g : Geom T S} {W : T.Obj} {t : T.Fam (fun q => S.ptOver U (g q)) W}

lemma pull (hx : R.GoodPoints x) (ht : (g.over U).Good t) :
    (g.pullRing R).GoodPoints (fun q z => x (g q) (t q z)) := by
  intro p u
  let t' := (g.over U).mkSec t ht
  obtain ⟨V, v, i, hi, A, _, a, s, hs, e⟩ := hx _ (t' p u)
  obtain ⟨Z, z, j, l, rfl, -, h, -⟩ := g.lift_pair t' t' u i i v hi.symm hi.symm
  refine ⟨Z, z, j, rfl, A, _, a, fun q k => s (g q) (l q k),
    fun b => g.pull_good l.good (hs b), fun q k => ?_⟩
  exact (e _ _).trans (congrArg (x _) (h q k).symm)

lemma along (hx : R.GoodPoints x) {R' : RingSh T} (i : RingSh.Map g R R')
    (ht : (g.over U).Good t) :
    R'.GoodPoints (fun q z => (x (g q) (t q z)).map (i q)) :=
  (hx.pull ht).map i.toHom

end

/-! ### Spreading lifts -/

private lemma lift_sp {s : S.Fam (fun q => (Sp A).pt (R q)) U} (hs : R.GoodPoints s)
    (f : Sp B ⟶ Sp A) [LocallyOfFinitePresentation f]
    (u : S.ptOver U p) (y : (Sp B).pt (R p)) (hy : f.pt y = s p u) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∃ z : S.Fam (fun q => (Sp B).pt (R q)) V, R.GoodPoints z ∧ z p v = y ∧
        ∀ q t, f.pt (z q t) = s q (S.map i q t) := by
  have hf : LocallyOfFinitePresentation (Sp.map (Sp.pre f)) := by
    rw [Sp.map_pre]; infer_instance
  have hf' : (Sp.pre f).FinitePresentation :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hf
  obtain ⟨V, v, i, rfl, z, hz, hzy, e⟩ := GoodEval.lifts hf' hs.sp u y.toRingHom
    ((comp_pre ..).trans (congrArg Scheme.pt.toRingHom hy))
  refine ⟨V, v, i, rfl, fun q t => Sp.pt (z q t), of_sp ?_, ?_, fun q t => ?_⟩
  · simpa only [Sp.toRingHom_pt]
  · dsimp only
    rw [hzy, Sp.pt_toRingHom]
  · nth_rw 1 [← Sp.map_pre f]
    rw [Sp.map_pt, Sp.toRingHom_pt, e, Sp.pt_toRingHom]

open Limits

section Aff

variable {D : Type w} [CommRing D] [IsLocalRing D]

private lemma aff_open (x : X.pt D) :
    ∃ (A : Type w) (_ : CommRing A) (a : Sp A ⟶ X) (_ : IsOpenImmersion a)
      (s : (Sp A).pt D), a.pt s = x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.mem_nhds_iff.mp (Filter.univ_mem (f := nhds x.support))
  rw [← hU.range_fromSpec] at hx
  let : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  exact ⟨Γ(X, U), inferInstance, hU.fromSpec, inferInstance, _, x.pt_lift _ hx⟩

private lemma aff_pull (a : Sp A ⟶ X) (f : Y ⟶ X)
    (s : (Sp A).pt D) (y : Y.pt D) (h : a.pt s = f.pt y) :
    ∃ (B : Type w) (_ : CommRing B) (b : Sp B ⟶ pullback a f) (_ : IsOpenImmersion b)
      (t : (Sp B).pt D),
      (b ≫ pullback.fst a f).pt t = s ∧ (b ≫ pullback.snd a f).pt t = y := by
  obtain ⟨B, _, b, _, t, ht⟩ := aff_open (X := pullback a f)
    ⟨pullback.lift s.hom y.hom (congrArg Scheme.pt.hom h)⟩
  exact ⟨B, _, b, inferInstance, t,
    by rw [Scheme.pt.pt_comp, ht]; exact Scheme.pt.ext (pullback.lift_fst ..),
    by rw [Scheme.pt.pt_comp, ht]; exact Scheme.pt.ext (pullback.lift_snd ..)⟩

end Aff

private lemma sq {D : Type w} [CommRing D] {a : Sp A ⟶ X} {f : Y ⟶ X}
    (b : Sp B ⟶ pullback a f) (t : (Sp B).pt D) :
    a.pt ((b ≫ pullback.fst a f).pt t) = f.pt ((b ≫ pullback.snd a f).pt t) := by
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, Category.assoc, pullback.condition, Category.assoc]

/-- A lift through an lfp morphism spreads locally. -/
lemma lift [IsLocalRing (R p)] (hx : R.GoodPoints x) (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (u : S.ptOver U p) (y : Y.pt (R p)) (hy : f.pt y = x p u) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∃ z : S.Fam (fun q => Y.pt (R q)) V, R.GoodPoints z ∧ z p v = y ∧
        ∀ q t, f.pt (z q t) = x q (S.map i q t) := by
  obtain ⟨V, v, i, rfl, A, _, a, s, hs, e⟩ := hx p u
  obtain ⟨B, _, b, _, t, h₁, h₂⟩ := aff_pull a f _ y ((e p v).trans hy.symm)
  obtain ⟨W, w, j, rfl, z, hz, rfl, e'⟩ := (of_sp hs).lift_sp _ v t h₁
  refine ⟨W, w, j ≫ i, S.map_comp .., _, hz.post (b ≫ pullback.snd a f), h₂, fun q k => ?_⟩
  rw [← sq, e', e, S.map_comp]

/-- Goodness reflected by monomorphisms locally of finite presentation
(e.g. open immersions). -/
lemma of_post [∀ p, IsLocalRing (R p)] (f : X ⟶ Y) [LocallyOfFinitePresentation f] [Mono f]
    (hx : R.GoodPoints (fun q t => f.pt (x q t))) :
    R.GoodPoints x := by
  refine locality fun p u => ?_
  obtain ⟨V, v, i, rfl, z, hz, -, e⟩ := hx.lift f u (x p u) rfl
  exact ⟨V, v, i, rfl, hz.congr fun q t => f.pt_injective (e q t)⟩

/-! ### Local equality -/

private lemma local_eq_sp {s t : S.Fam (fun q => (Sp B).pt (R q)) U}
    (hs : R.GoodPoints s) (ht : R.GoodPoints t)
    (f : Sp B ⟶ Sp A) [LocallyOfFiniteType f]
    (hc : ∀ q z, f.pt (s q z) = f.pt (t q z))
    (u : S.ptOver U p) (he : s p u = t p u) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∀ q z, s q (S.map i q z) = t q (S.map i q z) := by
  have hf : LocallyOfFiniteType (Sp.map (Sp.pre f)) := by rw [Sp.map_pre]; infer_instance
  have hf' : (Sp.pre f).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf
  obtain ⟨V, v, i, rfl, h⟩ := GoodEval.local_eq hf' hs.sp ht.sp
    (fun q z => by rw [comp_pre, hc, comp_pre]) u (congrArg Scheme.pt.toRingHom he)
  exact ⟨V, v, i, rfl, fun q z => Sp.ptEquiv.injective (h q z)⟩

lemma local_eq [IsLocalRing (R p)] {s t : S.Fam (fun q => Y.pt (R q)) U}
    (hs : R.GoodPoints s) (ht : R.GoodPoints t)
    (f : Y ⟶ X) [LocallyOfFiniteType f]
    (hc : ∀ q z, f.pt (s q z) = f.pt (t q z))
    (u : S.ptOver U p) (he : s p u = t p u) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∀ q z, s q (S.map i q z) = t q (S.map i q z) := by
  obtain ⟨A, _, a, _, x, hx⟩ := aff_open (f.pt (s p u))
  obtain ⟨B, _, b, _, y, -, hy⟩ := aff_pull a f x _ hx
  obtain ⟨V, v, i, rfl, s', hs', hsy, es⟩ := hs.lift _ u y hy
  obtain ⟨W, w, j, rfl, t', ht', hty, et⟩ := (ht.res i).lift _ v y (hy.trans he)
  obtain ⟨Z, z, k, rfl, h⟩ := local_eq_sp (hs'.res j) ht' (b ≫ pullback.fst a f)
    (fun q l => a.pt_injective (by rw [sq, sq, es, et, hc])) w (hsy.trans hty.symm)
  refine ⟨Z, z, k ≫ j ≫ i, by simp, fun q l => ?_⟩
  rw [S.map_comp, S.map_comp, ← es, h, et]

/-! ### Support and evaluation -/

variable [∀ p, IsLocalRing (R p)]

lemma support (hx : R.GoodPoints x)
    (u : S.ptOver U p) {N : Set X} (hm : N ∈ nhds (x p u).support) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∀ q z, (x q (S.map i q z)).support ∈ N := by
  obtain ⟨N', hN, ho, hm'⟩ := mem_nhds_iff.mp hm
  let W : X.Opens := ⟨N', ho⟩
  obtain ⟨V, v, i, rfl, z, -, -, e⟩ := hx.lift _ u _ ((x p u).pt_restrict W hm')
  exact ⟨V, v, i, rfl, fun q t => by rw [← e]; exact hN (z q t).support.property⟩

lemma eval (hx : R.GoodPoints x) {s : X.Raw} (hs : ∀ q t, X.RegAt (x q t).support s) :
    R.sheets.Good (fun q t => (x q t).eval s) := by
  refine R.sheets.locality fun p u => ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hm, h⟩ :=
    X.isBasis_affineOpens.mem_nhds_iff.mp (hs p u).eventually
  rw [← hW.range_fromSpec] at hm h
  let : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  obtain ⟨V, v, i, rfl, z, hz, -, e⟩ := hx.lift _ u _ ((x p u).pt_lift _ hm)
  obtain ⟨a, ha⟩ := Sp.exists_raw (hW.fromSpec.rawMap s)
    (fun y _ => Scheme.RegAt.map _ _ (h ⟨y, rfl⟩))
  refine ⟨V, v, i, rfl, (hz.sp a).congr fun q t => ?_⟩
  rw [← e, Scheme.pt.eval_pt, ← ha, Sp.eval_raw]

end GoodPoints
end RingSh

/-! ### Global points -/

namespace RegularCenter
variable {R : RingSh S} [∀ p, IsLocalRing (R p)] {X : Scheme.{0}}
    {c : ∀ p, X.pt (R p)}

lemma of_goodPoints (h : ∀ U, R.GoodPoints (U := U) (fun q _ => c q)) :
    RegularCenter R c where
  tendsto p _ hm := by
    obtain ⟨U, ⟨u⟩⟩ := S.inhabited p
    obtain ⟨V, v, i, -, hV⟩ := (h U).support u hm
    exact ⟨V, v, hV⟩
  wholeAt p s hs := by
    obtain ⟨U, ⟨u⟩⟩ := S.inhabited p
    obtain ⟨V, v, i, -, hV⟩ := (h U).support u hs.eventually
    exact ⟨V, v, (h V).eval hV⟩

lemma goodPoints (h : RegularCenter R c) (U : S.Obj) :
    R.GoodPoints (U := U) (fun q _ => c q) := by
  intro p u
  obtain ⟨_, ⟨W, hW, rfl⟩, hm, -⟩ :=
    X.isBasis_affineOpens.mem_nhds_iff.mp (Filter.univ_mem (f := nhds (c p).support))
  obtain ⟨V, v, hV⟩ := h.tendsto p (W.isOpen.mem_nhds hm)
  obtain ⟨Z, z, i, j, rfl, -⟩ := S.refine_pair u v
  have hw q (t : S.ptOver Z q) : (c q).support ∈ W := hV q (S.map j q t)
  have hr q (t : S.ptOver Z q) : (c q).support ∈ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]; exact hw q t
  let : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  refine ⟨Z, z, i, rfl, _, _, hW.fromSpec, fun q t => (c q).lift _ (hr q t), fun a => ?_,
    fun q t => (c q).pt_lift _ _⟩
  simp_rw [← eval_fromSpec hW, Scheme.pt.pt_lift]
  exact Sheets.good_of_wholeAt fun q t => h.wholeAt q _ (X.regOn_rawOf _ _ _ (hw q t))

lemma sp_iff {A : Type} [CommRing A] {c : ∀ p, (Sp A).pt (R p)} :
    RegularCenter R c ↔ ∀ a, R.sheets.Global (fun p => (c p).toRingHom a) :=
  ⟨fun h a U => (h.goodPoints U).sp a,
   fun h => of_goodPoints fun U => .of_sp fun a => h a U⟩

lemma mapPts (h : RegularCenter R c) {R' : RingSh S} [∀ p, IsLocalRing (R' p)]
    (i : R.Hom R') : RegularCenter R' (fun p => (c p).map (i p)) :=
  of_goodPoints fun U => (h.goodPoints U).map i

lemma along (h : RegularCenter R c) {T : Site} {g : Geom T S}
    {R' : RingSh T} [∀ p, IsLocalRing (R' p)]
    (i : RingSh.Map g R R') : RegularCenter R' (fun p => (c (g p)).map (i p)) := by
  refine of_goodPoints fun U => .locality fun p u => ?_
  obtain ⟨W, ⟨w⟩⟩ := S.inhabited (g p)
  obtain ⟨V, v, j, hj, t, ht, -⟩ := (g.over W).exists_good_over u w
  exact ⟨V, v, j, hj, (h.goodPoints W).along i ht⟩

/-- Sheets of lifts of a global point through an lfp morphism. -/
def liftSheets (h : RegularCenter R c) {Y : Scheme} (f : Y ⟶ X)
    [LocallyOfFinitePresentation f] {L : S.pt → Type*} (y : ∀ p, L p → Y.pt (R p))
    (hy : ∀ p l, f.pt (y p l) = c p) (inj : ∀ p, Function.Injective (y p))
    (surj : ∀ p z, f.pt z = c p → ∃ l, y p l = z) :
    Sheets L where
  Good s := R.GoodPoints (fun p t => y p (s p t))
  res i _ hs := hs.res i
  locality hs := .locality hs
  exists_good {p} l := by
    obtain ⟨U, ⟨u⟩⟩ := S.inhabited p
    obtain ⟨V, v, i, -, z, hz, hzl, e⟩ := (h.goodPoints U).lift f u _ (hy p l)
    choose s hs using fun q t => surj q _ (e q t)
    exact ⟨V, v, s, hz.congr (fun q t => (hs q t).symm), inj p ((hs p v).trans hzl)⟩
  local_eq hs ht _ u he := by
    obtain ⟨V, v, i, hi, h⟩ := hs.local_eq ht f (fun _ _ => by rw [hy, hy]) u (congrArg _ he)
    exact ⟨V, v, i, hi, fun q t => inj q (h q t)⟩

end RegularCenter
end OAI.NumberTheory.Transcendence
