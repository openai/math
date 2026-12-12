module

public import OAI.NumberTheory.Transcendence.Geo.Ncf.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference
import Mathlib.RingTheory.Flat.EquationalCriterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Flatness of normal-crossings families

Over a locally Noetherian base, absolute smoothness and the monomial
condition imply relative flatness at points over the boundary.
(Here "absolute" refers to the ultimate base of the relative curve.)

We argue via the graph in the absolute product, locally a hypersurface. At a
boundary point its equation is the difference between a relative
normal-crossings monomial (times a unit) and a parameter from the base.
We show it is regular on any pullback at an infinitesimal point, where
the second term is nilpotent. A local flatness criterion then applies.
-/

open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- A relative nonzerodivisor in a flat ring cuts a flat quotient. -/
public lemma Flat.comp_of_principal {f : R →+* A} {q : A →+* B} (hf : f.Flat)
    (hq : Function.Surjective q) {d : A} (e : RingHom.ker q = Ideal.span {d})
    (h : ∀ (I : Ideal R) (a : A), d * a ∈ I.map f → a ∈ I.map f) :
    (q.comp f).Flat := by
  let := f.toAlgebra
  let := (q.comp f).toAlgebra
  have : Module.Flat R A := hf
  change Module.Flat R B
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l t y hy
  choose x hx using fun i ↦ hq (y i)
  have map (r : R) (a : A) : q (r • a) = r • q a := map_mul q _ _
  have hy' : (∑ i, t i • x i) ∈ RingHom.ker q := by simp [map, hx, hy]
  rw [e, Ideal.mem_span_singleton] at hy'
  obtain ⟨a,ha⟩ := hy'
  have ha' := h (Ideal.span (Set.range t)) a (by
    rw [← ha, Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun]
    exact ⟨x, Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩)
  rw [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at ha'
  obtain ⟨c,rfl⟩ := ha'
  have hz : ∑ i, t i • (x i - d * c i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ha, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc ..).symm.trans (mul_comm ..)
  have hd : q d = 0 := by rw [← mem_ker, e]; exact Ideal.subset_span rfl
  obtain ⟨n,b,z,hz,hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hz
  refine ⟨n,b,fun j ↦ q (z j),fun i ↦ ?_,hb⟩
  simpa [map, hd, hx] using congrArg q (hz i)

end RingHom

namespace AlgebraicGeometry.Ncf

universe u
open IsLocalRing

private lemma test_nil {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {I : Ideal A} {a t : A} (ht : t ∈ maximalIdeal A)
    (h : ∀ {B : Type u} [CommRing B] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ],
      I ≤ RingHom.ker φ → IsNilpotent (φ t) → φ a = 0) : a ∈ I := by
  by_cases hi : I = ⊤
  · exact hi ▸ trivial
  let B := A ⧸ I
  let q := Ideal.Quotient.mk I
  have := Ideal.Quotient.nontrivial_iff.mpr hi
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q hq
  have := IsLocalRing.of_surjective q hq
  let m := maximalIdeal B
  have qt : q t ∈ m := fun hu ↦ ht ((isUnit_map_iff q t).mp hu)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q a ∈ (⊥ : Ideal B)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing m Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro n
  by_cases hn : m ^ n = ⊤
  · exact hn ▸ trivial
  let r := Ideal.Quotient.mk (m ^ n)
  have hr : Function.Surjective r := Ideal.Quotient.mk_surjective
  have := Ideal.Quotient.nontrivial_iff.mpr hn
  have := IsLocalHom.of_surjective r hr
  have := IsLocalRing.of_surjective r hr
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine h (r.comp q) (fun b hb ↦ RingHom.mem_ker.mpr ?_) ⟨n,?_⟩
  · rw [RingHom.comp_apply, (Ideal.Quotient.eq_zero_iff_mem.mpr hb : q b = 0), map_zero]
  · rw [RingHom.comp_apply, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow qt n)

open Scheme.pt

/-- Base change along the base-component of a local point. On stalks,
this factors the evaluation map through a stalk where the base-component
goes via B. -/
private lemma factor {S W : Scheme.{u}} (g : W ⟶ S) (w : W)
    {B : Type u} [CommRing B] [IsLocalRing B] (φ : W.Os w →+* B) [IsLocalHom φ] :
    ∃ (W' : Scheme.{u}) (y : Sp B ⟶ S) (i : W' ⟶ W) (j : W' ⟶ Sp B),
      IsPullback i j g y ∧
      ∃ (z : W') (e : i z = w) (a : W'.Os z →+* B) (b : B →+* W'.Os z),
        a.comp (i.mapOs' z w e) = φ ∧
        (i.mapOs' z w e).comp (g.mapOs w) =
          b.comp (φ.comp (g.mapOs w)) := by
  let p := (W.ptOs w).map φ
  let y := g.pt p
  obtain ⟨W',i,j,sq⟩ : ∃ W', ∃ i : W' ⟶ W, ∃ j, IsPullback i j g y.hom :=
    ⟨_, _, _, .of_hasPullback ..⟩
  let q : W'.pt B := ⟨sq.lift p.hom (𝟙 _) (Category.id_comp y.hom).symm⟩
  have hq : i.pt q = p := Scheme.pt.ext (sq.lift_fst ..)
  let z := q.support
  have e : i z = w := by
    rw [show i z = (i.pt q).support from rfl, hq]
    simp [p, support_map]
  let b := (j.pt (W'.ptOs z)).toRingHom
  have ei (w : W) (e : i z = w) :
      i.pt (W'.ptOs z) = (W.ptOs w).map (i.mapOs' z w e) := by
    subst w
    exact Scheme.pt_ptOs ..
  refine ⟨_,_,_,_,sq,z,e,q.evalOs,b,?_,?_⟩
  · apply Scheme.ptOs_map_injective
    rw [← Scheme.pt.map_map, ← ei, ← pt_map, q.ptOs_map_evalOs, hq]
  · apply Scheme.ptOs_map_injective
    rw [← Scheme.pt.map_map, ← Scheme.pt.map_map, ← Scheme.pt.map_map,
      ← Scheme.pt_ptOs, ← pt_map, ← pt_map, ← ei, ← pt_comp, sq.w, pt_comp]
    rw [← show Sp.pt b = j.pt (W'.ptOs z) from Sp.pt_toRingHom _]
    rfl

private lemma reg_nil {A : Type*} [CommRing A] {x y c : A} (hx : x ∈ A⁰)
    (hy : IsNilpotent y) (h : (y - x) * c = 0) : c = 0 := by
  obtain ⟨n,hn⟩ := hy
  obtain ⟨z,hz⟩ := sub_dvd_pow_sub_pow x y n
  rw [hn, sub_zero, ← neg_sub y x] at hz
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem hx n)).mp
  rw [mul_zero, hz, mul_comm _ z, mul_assoc, neg_mul, h, neg_zero, mul_zero]

/-- At a Noetherian stalk, subtracting a base nonunit from a universally
regular element leaves an element regular modulo any extended ideal.
By Krull intersection, one can check membership in the extended ideal at
local test points where this nonunit is nilpotent. Base change to such a
test ring and apply regularity on the stalk there. -/
private lemma regular {S W : Scheme.{u}} (g : W ⟶ S) (w : W)
    [IsNoetherianRing (W.Os w)] (x : W.Os w)
    (hx : ∀ {S' W' : Scheme.{u}} {y : S' ⟶ S} {i : W' ⟶ W} {j : W' ⟶ S'},
      IsPullback i j g y → ∀ (z : W') (e : i z = w), i.mapOs' z w e x ∈ (W'.Os z)⁰)
    (t : S.Os (g w)) (ht : ¬ IsUnit t)
    (I : Ideal (S.Os (g w))) (c : W.Os w)
    (h : (g.mapOs w t - x) * c ∈ I.map (g.mapOs w)) :
    c ∈ I.map (g.mapOs w) := by
  refine test_nil (t := g.mapOs w t) (fun hu ↦ ht ((isUnit_map_iff ..).mp hu)) ?_
  intro B _ _ φ _ hφ hn
  obtain ⟨W',y,i,j,sq,z,e,a,b,ea,eb⟩ := factor g w φ
  have hi : I.map (g.mapOs w) ≤ RingHom.ker (i.mapOs' z w e) := by
    rw [Ideal.map_le_iff_le_comap] at hφ ⊢
    intro u hu
    have : φ (g.mapOs w u) = 0 := hφ hu
    change i.mapOs' z w e (g.mapOs w u) = 0
    rw [← RingHom.comp_apply, eb, RingHom.comp_apply, RingHom.comp_apply, this, map_zero]
  have := RingHom.mem_ker.mp (hi h)
  rw [map_mul, map_sub, ← RingHom.comp_apply, eb, RingHom.comp_apply, RingHom.comp_apply] at this
  rw [← ea, RingHom.comp_apply, reg_nil (hx sq z e) (hn.map b) this, map_zero]

open Scheme.Hom

private lemma section_kernel {X W : Scheme.{u}} (s : X ⟶ W) (p : W ⟶ X)
    (e : s ≫ p = 𝟙 _) (x : X) (t : W.Raw)
    (c : p.Chart (s x) (fun _ : Unit ↦ t (s x))) :
    RingHom.ker (s.mapOs x) = Ideal.span {t (s x) - p.rawMap (s.rawMap t) (s x)} := by
  have ret (a : X.Raw) : s.rawMap (p.rawMap a) = a := by
    rw [← RingHom.comp_apply, ← comp_rawMap, e, id_rawMap, RingHom.id_apply]
  apply le_antisymm
  · intro b hb
    obtain ⟨r,-,rfl⟩ := W.exists_regAt b
    have hr : p.rawMap (s.rawMap r) (s x) = 0 := by
      have : s.rawMap r (p (s x)) = 0 := by rw [← comp_apply, e]; exact hb
      rw [rawMap_apply, this, map_zero]
    simpa only [Set.range_const, eval_pt, eval_ptOs, hr, sub_zero] using
      c.eval_sub_mem (fun _ : Unit ↦ t) (p := W.ptOs (s x)) (q := s.pt (p.pt (W.ptOs (s x))))
        (r := s.mapOs x) (support_ptOs _) (by
          rw [← pt_map, ← pt_map, ← Scheme.pt_ptOs, ← pt_comp s p, e, pt_id])
        (by rw [← pt_comp s p, e, pt_id]) r
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub,
      ← rawMap_apply, ← rawMap_apply, ret, sub_self]

open Scheme.IdealSheafData

variable {S T X W : Scheme.{0}} {s : S ⟶ T} {D : S.IdealSheafData}
  {ι : Type} [Fintype ι] {m : ι → ℕ} {f : X ⟶ S} {V : ι → X.IdealSheafData}

public lemma isCartier_divisor_pull (h : Ncf s D m f V)
    {Y U : Scheme.{0}} {p : Y ⟶ X} {q : Y ⟶ U} {b : U ⟶ T}
    (sq : IsPullback p q (f ≫ s) b) :
    (D.comap (p ≫ f)).IsCartier := by
  rw [comap_comp, h.divisor, comap_prod]
  simp only [comap_pow]
  exact Finset.prod_induction _ IsCartier (fun _ _ ↦ IsCartier.mul) isCartier_top
    (fun i _ ↦ ((h.snc.baseChange sq).isCartier i).pow _)

private lemma chart (h : NcfBase s D) (x : S) (hx : x ∈ D.support) :
    ∃ t : S.Raw, s.Chart x (fun _ : Unit ↦ t x) ∧ D.stalk x = Ideal.span {t x} := by
  obtain ⟨z,c,e⟩ := (h.snc.sncAt x).coord
  obtain ⟨t,-,ht⟩ := S.exists_regAt (z ⟨(),hx⟩)
  refine ⟨t, ?_, by rw [ht]; exact e _⟩
  rw [ht]
  exact (c.restrict (e := fun _ : Unit ↦ ⟨(),hx⟩)
    (Function.injective_of_subsingleton _)).chart (by simp [h.rdim])

private lemma graph [IsLocallyNoetherian S] (h : Ncf s D m f V)
    {p : W ⟶ X} {g : W ⟶ S} (sq : IsPullback p g (f ≫ s) s)
    (i : X ⟶ W) (ip : i ≫ p = 𝟙 X) (ig : i ≫ g = f)
    (x : X) (hx : f x ∈ D.support) :
    (f.mapOs x).Flat := by
  have eq : g (i x) = f x := by rw [← comp_apply, ig]
  obtain ⟨t,c,e⟩ := chart h.shape.base (g (i x)) (eq ▸ hx)
  have : Smooth g := MorphismProperty.of_isPullback sq h.snc.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherianRing (W.Os (i x)) :=
    inferInstanceAs (IsNoetherianRing (W.presheaf.stalk (i x)))
  have sur : Function.Surjective (i.mapOs x) := by
    have : Function.Surjective ((i ≫ p).mapOs x) := by
      rw [ip, id_mapOs]; exact Function.surjective_id
    rw [comp_mapOs] at this
    exact Function.Surjective.of_comp this
  have ker := section_kernel i p ip x (g.rawMap t) (c.baseChange_raw (fun _ : Unit ↦ t) sq.flip)
  rw [← RingHom.comp_apply _ _ t, ← comp_rawMap, ig,
    ← RingHom.comp_apply, ← comp_rawMap, g.rawMap_apply] at ker
  rw [← ig, comp_mapOs]
  refine (g.smoothAt _).flat.comp_of_principal sur ker
    (regular _ _ _ ?_ _ ?_)
  · intro S' W' y a j sq' z ez
    have hc := h.isCartier_divisor_pull (sq'.paste_horiz sq)
    rw [Category.assoc] at hc
    have eq' : (a ≫ p ≫ f) z = g (i x) := by
      rw [comp_apply, ez, comp_apply, ← comp_apply i p, ip, eq]
      rfl
    rw [← rawMap_apply' _ _ _ _ ez, ← RingHom.comp_apply, ← comp_rawMap]
    apply (hc.principal z).of_le_span
    rw [stalk_comap' _ _ _ _ eq', e, Ideal.map_span, Set.image_singleton,
      rawMap_apply' _ _ _ _ eq']
  · rw [← eq, mem_support_iff_stalk_ne_top, e] at hx
    exact fun hu ↦ hx (Ideal.span_singleton_eq_top.mpr hu)

public theorem flat (h : Ncf s D m f V) [IsLocallyNoetherian S] : Flat f := by
  apply Flat.of_stalkMap
  intro x
  by_cases hx : f x ∈ D.support
  · have sq := IsPullback.of_hasPullback (f ≫ s) s
    exact graph h sq (sq.lift (𝟙 X) f (Category.id_comp _)) (sq.lift_fst ..) (sq.lift_snd ..) x hx
  · exact (h.smooth x hx).flat

end AlgebraicGeometry.Ncf
