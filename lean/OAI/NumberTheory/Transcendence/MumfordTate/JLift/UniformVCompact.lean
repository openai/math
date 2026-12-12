module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVSpec
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.ZeroIdeal
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# One-sided compactification of the node

Over Spec A[X], take the hypersurface in the projective line
with equation X·Y₁ = a·Y₀. It is trivial over the complement of
V(X, a); over V(X, a) it is the whole projective line. Its two charts
are the node and an affine line.

See `Node.exists_compactification`.
-/

open CategoryTheory Limits AlgebraicGeometry Scheme Hom
open AlgebraicGeometry.PSpace hiding X

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

open Polynomial

variable {A R : Type} [CommRing A] [CommRing R] (a : A)

namespace Compact

local notation "P" => PSpace (Fin 2)
local notation "S" => Sp A[X]

variable {N : Scheme}

def Incidence (i : N ⟶ S ⨯ P) : Prop :=
  ∀ {R : Type} [CommRing R] (w : (S ⨯ P).pt R) (v : Fin 2 → R),
    Rep ((prod.snd : S ⨯ P ⟶ _).pt w) v →
    let f := ((prod.fst : S ⨯ P ⟶ _).pt w).toRingHom
    w ∈ Set.range i.pt ↔ f X * v 1 = f (C a) * v 0

lemma existsModel :
    ∃ (N : Scheme) (i : N ⟶ S ⨯ P), IsClosedImmersion i ∧ Incidence a i := by
  let q : Unit → MvPolynomial (Fin 2) A[X] := fun _ =>
    MvPolynomial.C X * MvPolynomial.X 1 -
    MvPolynomial.C (C a) * MvPolynomial.X 0
  have h : ∀ j, ∃ d, (q j).IsHomogeneous d := by
    intro j
    exact ⟨1, ((MvPolynomial.isHomogeneous_X _ _).C_mul _).sub
      ((MvPolynomial.isHomogeneous_X _ _).C_mul _)⟩
  refine ⟨_, (zeroIdeal q h).subschemeι, inferInstance, ?_⟩
  intro R _ w v hv
  rw [hv.mem_range_zeroIdeal_iff]
  simp [q, sub_eq_zero]

variable {a} {i : N ⟶ Sp A[X] ⨯ P}

abbrev p (i : N ⟶ S ⨯ P) := i ≫ prod.fst

abbrev u (i : N ⟶ S ⨯ P) := i ≫ prod.snd

def r (i : N ⟶ S ⨯ P) (y : N.pt R) := ((p i).pt y).toRingHom

lemma uniquePt [IsClosedImmersion i] {y z : N.pt R} (hr : r i y = r i z)
    (hu : (u i).pt y = (u i).pt z) : y = z := by
  refine i.pt_injective (Scheme.pt.ext (prod.hom_ext ?_ ?_))
  · exact congrArg Scheme.pt.hom (Sp.ptEquiv.injective hr)
  · exact congrArg Scheme.pt.hom hu

lemma eqn (h : Incidence a i) (y : N.pt R) {v : Fin 2 → R}
    (hv : Rep ((u i).pt y) v) :
    r i y X * v 1 = r i y (C a) * v 0 :=
  (h (i.pt y) v hv).mp ⟨y, rfl⟩

lemma liftPt (h : Incidence a i) (f : A[X] →+* R)
    {v : Fin 2 → R} (hv : Unimod v) (eq : f X * v 1 = f (C a) * v 0) :
    ∃ y : N.pt R, r i y = f ∧ Rep ((u i).pt y) v := by
  obtain ⟨x, hx⟩ := hv.exists_pt
  let w : (S ⨯ P).pt R := ⟨prod.lift (Sp.pt f).hom x.hom⟩
  have hf : ((prod.fst : S ⨯ P ⟶ _).pt w).toRingHom = f := by
    have : (prod.fst : S ⨯ P ⟶ _).pt w = Sp.pt f :=
      Scheme.pt.ext (prod.lift_fst ..)
    rw [this, Sp.toRingHom_pt]
  have hr : Rep ((prod.snd : S ⨯ P ⟶ _).pt w) v := by
    have : (prod.snd : S ⨯ P ⟶ _).pt w = x := Scheme.pt.ext (prod.lift_snd ..)
    rwa [this]
  obtain ⟨y, hy⟩ := (h w v hr).mpr (by rwa [hf])
  rw [← hy] at hf hr
  exact ⟨y, hf, hr⟩

abbrev chart (i : N ⟶ S ⨯ P) (j : Fin 2) : N.Opens :=
  u i ⁻¹ᵁ PSpace.chart j

lemma chartIso [IsClosedImmersion i] (h : Incidence a i)
    {B : Type} [CommRing B] (f : A[X] →+* B)
    (j : Fin 2) (w : Fin 2 → B) (hj : w j = 1)
    (eq : f X * w 1 = f (C a) * w 0)
    (univ : ∀ {R : Type} [CommRing R] (g : A[X] →+* R) (v : Fin 2 → R), v j = 1 →
      g X * v 1 = g (C a) * v 0 →
      ∃! b : B →+* R, b.comp f = g ∧ ∀ l, b (w l) = v l) :
    ∃ e : Sp B ⟶ (chart i j).toScheme,
      IsIso e ∧ e ≫ (chart i j).ι ≫ p i = Sp.map f := by
  have hu : IsUnit (w j) := by rw [hj]; exact isUnit_one
  obtain ⟨z, hz, hw⟩ := liftPt h f (unimod_of_isUnit hu) eq
  have hs : Set.range z.hom ⊆ Set.range (chart i j).ι := by
    rw [Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact (hw.inChart_iff.mpr hu) (x := x) trivial
  let e := IsOpenImmersion.lift _ _ hs
  have he : e ≫ (chart i j).ι = z.hom := IsOpenImmersion.lift_fac ..
  refine ⟨e, ?_, ?_⟩
  case refine_2 =>
    rw [← Category.assoc, he, ← hz]
    exact congrArg Scheme.pt.hom (Sp.pt_toRingHom ((p i).pt z)).symm
  apply isIso_of_pt
  intro R _
  rw [Function.bijective_iff_existsUnique]
  intro y
  let t := (chart i j).ι.pt y
  have ht : InChart ((u i).pt t) j := fun x _ => (y.hom x).2
  obtain ⟨b, hb, uniq⟩ := univ (r i t) _ ht.normVec_self (eqn h t ht.rep)
  have val (c : B →+* R) : (chart i j).ι.pt (e.pt (Sp.pt c)) = z.map c := by
    rw [← pt.pt_comp, he]
    rfl
  have base (c : B →+* R) : r i (z.map c) = c.comp f := by
    rw [← hz, r, pt.pt_map, Sp.toRingHom_map]
    rfl
  have coord (c : B →+* R) : Rep ((u i).pt (z.map c)) (c ∘ w) := by
    rw [pt.pt_map]
    exact hw.map c
  refine ⟨Sp.pt b, (chart i j).ι.pt_injective ?_, ?_⟩
  · rw [val]
    refine uniquePt (i := i) ((base b).trans hb.1) ?_
    have hz' := coord b
    have : b ∘ w = _ := funext hb.2
    rw [this] at hz'
    exact hz'.unique ht.rep
  · intro v hv
    have hzt : z.map v.toRingHom = t := by rw [← val, Sp.pt_toRingHom, hv]
    have hh := coord v.toRingHom
    rw [hzt] at hh
    have : v.toRingHom = b := uniq _ ⟨by rw [← base, hzt], fun l => by
      simpa only [Function.comp_apply, hj, map_one, one_mul] using
        ((ht.rep_iff.mp hh).2 l).symm⟩
    rw [← this, Sp.pt_toRingHom]

lemma nodeIso [IsClosedImmersion i] (h : Incidence a i) :
    ∃ e : Sp (Node a) ⟶ (chart i 0).toScheme,
      IsIso e ∧ e ≫ (chart i 0).ι ≫ p i = Sp.map (Node.proj a) := by
  let w (j : Fin 2) := if j = 0 then 1 else Node.y a
  refine chartIso h _ _ w (by simp [w]) (by simp [w, Node.xy]) ?_
  intro R _ g v hv he
  rw [hv, mul_one] at he
  let c := Node.eval a (g.comp C) (g X) (v 1) he
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · apply Polynomial.ringHom_ext <;> simp [c]
  · intro j
    fin_cases j <;> simp [w, c, hv]
  · intro b hb
    apply Node.hom_ext
    · simpa [c] using DFunLike.congr_fun hb.1 X
    · simpa [c, w] using hb.2 1
    · intro x
      simpa [c] using DFunLike.congr_fun hb.1 (C x)

lemma lineIso [IsClosedImmersion i] (h : Incidence a i) :
    ∃ e : S ⟶ (chart i 1).toScheme,
      IsIso e ∧ e ≫ (chart i 1).ι ≫ p i ≫ Sp.map C = Sp.map C := by
  let w (j : Fin 2) : A[X] := if j = 0 then X else 1
  let f := eval₂RingHom C (C a * X)
  obtain ⟨e, hi, he⟩ := chartIso h f 1 w (by simp [w]) (by simp [w, f]) (by
    intro R _ g v hv hg
    rw [hv, mul_one] at hg
    refine ⟨eval₂RingHom (g.comp C) (v 0), ⟨?_, ?_⟩, ?_⟩
    · apply Polynomial.ringHom_ext <;> simp [f, hg]
    · intro j
      fin_cases j <;> simp [w, hv]
    · intro b hb
      apply Polynomial.ringHom_ext
      · intro x
        simpa [f] using DFunLike.congr_fun hb.1 (C x)
      · simpa [w] using hb.2 0)
  have hf : f.comp C = C := RingHom.ext (by simp [f])
  refine ⟨e, hi, ?_⟩
  calc
    _ = (e ≫ (chart i 1).ι ≫ p i) ≫ Sp.map C := by simp only [Category.assoc]
    _ = Sp.map f ≫ Sp.map C := congrArg (· ≫ Sp.map C) he
    _ = Sp.map C := by rw [← Sp.map_comp, hf]

lemma lfp [IsClosedImmersion i] (h : Incidence a i) :
    LocallyOfFinitePresentation (p i) := by
  have hcover : (⨆ j, chart i j) = ⊤ := by
    refine top_le_iff.mp (fun x _ => ?_)
    obtain ⟨j, hj⟩ := PSpace.exists_mem_chart (u i x)
    exact (le_iSup (chart i) j : chart i j ≤ _) hj
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  let : MorphismProperty.IsStableUnderBaseChange (@LocallyOfFinitePresentation.{0}) :=
    locallyOfFinitePresentation_isStableUnderBaseChange
  let : MorphismProperty.RespectsIso (@LocallyOfFinitePresentation.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine IsZariskiLocalAtSource.of_iSup_eq_top («P» := @LocallyOfFinitePresentation) _ hcover ?_
  intro j
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · obtain ⟨e, hi, he⟩ := nodeIso h
    rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation e, he]
    exact (LocallyOfFinitePresentation.SpecMap_iff _).mpr (Node.proj_fp a)
  · obtain ⟨e, hi, he⟩ := lineIso h
    have hC : LocallyOfFinitePresentation (Sp.map (C (R := A))) :=
      (LocallyOfFinitePresentation.SpecMap_iff _).mpr affineLine_fp
    have : LocallyOfFinitePresentation (((chart i 1).ι ≫ p i) ≫ Sp.map C) := by
      rwa [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation e,
        Category.assoc, he]
    exact locallyOfFinitePresentation_of_comp_ft _ (Sp.map C)

variable (a)

def ideal : Ideal A[X] := Ideal.span {X, C a}

def d : Sp (A[X] ⧸ ideal a) ⟶ S := Sp.map (Ideal.Quotient.mk _)

instance : IsClosedImmersion (d a) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

instance : LocallyOfFinitePresentation (d a) := by
  apply (LocallyOfFinitePresentation.SpecMap_iff _).mpr
  refine RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective ?_
  change (RingHom.ker (Ideal.Quotient.mk _)).FG
  rw [Ideal.mk_ker]
  exact Submodule.fg_span (by simp)

variable {a}

lemma exceptional [IsClosedImmersion i] (h : Incidence a i) :
    ∃ e, IsPullback e (ProjectiveLine.π _) (p i) (d a) := by
  obtain ⟨e, he⟩ := i.lifts_of_localPt (ProjectiveLine.map (d a)) (by
    intro R _ _ z
    let w := (ProjectiveLine.map (d a)).pt z
    obtain ⟨v, hv⟩ := exists_rep ((prod.snd : S ⨯ P ⟶ _).pt w)
    apply (h w v hv).mpr
    have eq0 (x : A[X]) (hx : x ∈ ({X, C a} : Set A[X])) :
        ((ProjectiveLine.π S).pt w).toRingHom x = 0 := by
      unfold w
      rw [← pt.pt_comp, ProjectiveLine.map_π, pt.pt_comp, d, Sp.map_pt, Sp.toRingHom_pt,
        RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (show x ∈ ideal a from Ideal.subset_span hx), map_zero]
    unfold ProjectiveLine.π at eq0
    rw [eq0 X (by simp), eq0 (C a) (by simp), zero_mul, zero_mul])
  have pb : IsPullback e (𝟙 _) i (ProjectiveLine.map (d a)) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [he, Category.id_comp]⟩
  exact ⟨e, by simpa using! pb.paste_vert (ProjectiveLine.isPullback_map (d a))⟩

lemma oneUnit [IsLocalRing R] {x : (S).pt R} (hx : x.support ∉ Set.range (d a)) :
    IsUnit (x.toRingHom X) ∨ IsUnit (x.toRingHom (C a)) := by
  obtain ⟨f, rfl⟩ : ∃ f, Sp.pt f = x := ⟨_, Sp.pt_toRingHom x⟩
  rw [Sp.toRingHom_pt]
  by_contra! hh
  apply hx
  change _ ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (ideal a)))
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, ideal,
    PrimeSpectrum.zeroLocus_span]
  intro z hz
  rcases hz with rfl|hz
  · exact hh.1
  · rw [Set.mem_singleton_iff] at hz
    subst z
    exact hh.2

lemma uniqueAway [IsClosedImmersion i] (h : Incidence a i)
    [IsLocalRing R] {x : (S).pt R} (hx : x.support ∉ Set.range (d a)) :
    ∃! y, (p i).pt y = x := by
  let v (j : Fin 2) := x.toRingHom (if j = 0 then X else C a)
  have hu : Unimod v := (oneUnit hx).elim
    (fun h => unimod_of_isUnit (show IsUnit (v 0) from h))
    (fun h => unimod_of_isUnit (show IsUnit (v 1) from h))
  obtain ⟨y, hy, hv⟩ := liftPt h x.toRingHom hu (mul_comm _ _)
  refine ⟨y, Sp.ptEquiv.injective hy, fun z hz => (uniquePt (i := i) ?_ ?_).symm⟩
  · rw [hy, r, hz]
  obtain ⟨w, hw⟩ := exists_rep ((u i).pt z)
  have he := eqn h z hw
  rw [r, hz] at he
  rw [hv.eq_iff_cross hw]
  intro j k
  fin_cases j <;> fin_cases k
  · rfl
  · exact he
  · exact he.symm
  · rfl

instance [IsClosedImmersion i] : IsProper (p i) := by unfold p; infer_instance

lemma isoAway [IsClosedImmersion i] (h : Incidence a i)
    (U : (S).Opens) (hU : ∀ x ∈ U, x ∉ Set.range (d a)) :
    IsIso (p i ∣_ U) := by
  apply isIso_of_localPt
  intro R _ _
  rw [Function.bijective_iff_existsUnique]
  intro x
  obtain ⟨y, hy, uniq⟩ := uniqueAway h (x := U.ι.pt x)
    (hU _ (by rw [pt.support_pt]; exact x.support.2))
  let pb := isPullback_morphismRestrict (p i) U
  refine ⟨pb.ptLift x y hy.symm, pb.ptLift_fst .., fun z hz => pb.pt_ext ?_ ?_⟩
  · rw [pb.ptLift_fst]; exact hz
  · rw [pb.ptLift_snd]
    apply uniq
    rw [← pb.pt_comm, hz]

lemma injOn [IsClosedImmersion i] :
    Set.InjOn (p i) (↑(chart i 1) : Set N)ᶜ := by
  let s := ProjectiveLine.center S 0
  have hs : s ≫ ProjectiveLine.π S = 𝟙 _ := ProjectiveLine.center_π ..
  have hi (x : N) (hx : x ∉ chart i 1) : s (p i x) = i x := by
    obtain ⟨y, hy⟩ : i x ∈ Set.range s :=
      (ProjectiveLine.range_center S (by decide : (0 : Fin 2) ≠ 1)).symm.subset hx
    change s (ProjectiveLine.π S (i x)) = _
    rw [← hy, ← Scheme.Hom.comp_apply s, hs]
    rfl
  exact fun x hx y hy e => i.isClosedEmbedding.injective
    (by rw [← hi x hx, ← hi y hy, e])

end Compact

open Compact

public theorem Node.exists_compactification :
    ∃ (N : Scheme) (p : N ⟶ Sp A[X]) (j : Sp (Node a) ⟶ N) (k : Sp A[X] ⟶ N)
      (D : Scheme) (d : D ⟶ Sp A[X]) (e : ProjectiveLine D ⟶ N),
      IsProper p ∧ LocallyOfFinitePresentation p ∧
      IsOpenImmersion j ∧ j ≫ p = Sp.map (Node.proj a) ∧
      IsOpenImmersion k ∧ k ≫ p ≫ Sp.map C = Sp.map C ∧
      Set.InjOn p (Set.range k)ᶜ ∧
      IsClosedImmersion d ∧ LocallyOfFinitePresentation d ∧
      IsPullback e (ProjectiveLine.π D) p d ∧
      ∀ U : (Sp A[X]).Opens, (∀ x ∈ U, x ∉ Set.range d) → IsIso (p ∣_ U) := by
  obtain ⟨N, i, hi, h⟩ := existsModel a
  obtain ⟨f, hf, fe⟩ := nodeIso h
  obtain ⟨g, hg, ge⟩ := lineIso h
  obtain ⟨e, he⟩ := exceptional h
  refine ⟨N, p i, f ≫ (Compact.chart i 0).ι, g ≫ (Compact.chart i 1).ι, _, d a, e,
    inferInstance, lfp h, inferInstance, by rwa [Category.assoc],
    inferInstance, by rwa [Category.assoc], ?_, inferInstance, inferInstance, he, isoAway h⟩
  change Set.InjOn _ (Set.range ((Compact.chart i 1).ι ∘ g))ᶜ
  rw [Set.range_comp, (show Function.Surjective g from g.surjective).range_eq,
    Set.image_univ, Opens.range_ι]
  exact injOn

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V
