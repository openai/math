module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Generator
public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Constructing the hyperplane class

From a Kummer symbol, we construct the class c as the Mayer–Vietoris
boundary on the standard overlap of the symbol of the coordinate.
The diagonal support formula follows from the units computation in
`Apart.pair`.

To propagate nonvanishing from ℂ to arbitrary algebraically closed
fields, lift the primitive root to a strict localization of Spec ℤ,
and generize to ℂ. This uses proper base change.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveLine

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] CxSh.Arrow.rg

namespace EtLineSymbol

variable {n : ℕ} [NeZero n]
variable {X Y S : Scheme.{0}}

private lemma step12 : (1 : ℤ) + 1 = 2 := rfl

private lemma torsion (n : ℕ) [NeZero n] : IsAddTorsion (ZMod n) :=
  isAddTorsion_of_finite

variable [EtExcision.{0}]

private lemma cart (n : ℕ) [NeZero n] (C : TwoCover X) :
    Cx.IsCart (Et.pull (ZMod n) C.U.ι) (Et.pull _ C.V.ι)
      (Et.pull _ C.left) (Et.pull _ C.right) := by
  refine EtExcision.isCart C.isPullback (.inr ?_) (torsion n)
  refine (IsOpenExcision.of_or _ _ ?_).isNisExcision
  intro x
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  change x ∈ C.U ⊔ C.V
  rw [C.sup_eq]
  trivial

variable (k : EtLineSymbol n)

private def classOf (C : TwoCover X) (z : KummerRoot.On n X) (t : C.Units) :
    Et.cohom (ZMod n) X 2 :=
  (cart n C).δ step12 (k.κ (z.pull C.W.ι) t)

private lemma classOf_mul (C : TwoCover X) (z : KummerRoot.On n X) (t u : C.Units) :
    k.classOf C z (t * u) = k.classOf C z t + k.classOf C z u := by
  rw [classOf, k.mul, map_add]; rfl

private lemma classOf_flip (C : TwoCover X) (z : KummerRoot.On n X) (t : C.Units) :
    k.classOf C.flip z t = - k.classOf C z t :=
  (cart n C).flip_δ rfl (k.κ (z.pull C.W.ι) t)

private lemma classOf_right (C : TwoCover X) (z : KummerRoot.On n X)
    (t : Γ(C.V.toScheme, ⊤)ˣ) : k.classOf C z (C.right.unitMap t) = 0 := by
  rw [classOf, (cart n C).right_exact step12]
  refine ⟨0, -k.κ (z.pull C.V.ι) t, ?_⟩
  rw [map_zero, map_neg, zero_sub, neg_neg, k.natural, ← KummerRoot.pull_comp, C.right_ι]

private lemma classOf_neg (C : TwoCover X) (z : KummerRoot.On n X) (t : C.Units) :
    k.classOf C z (-t) = k.classOf C z t := by
  have e : -t = C.right.unitMap (-1) * t := by ext; simp
  rw [e, k.classOf_mul, k.classOf_right, zero_add]

private lemma pull_classOf {C : TwoCover X} {D : TwoCover Y} {f : X ⟶ Y}
    (m : C.Maps D f) (z : KummerRoot.On n Y) (t : D.Units) :
    (Et.pull _ f).H 2 (k.classOf D z t) =
      k.classOf C (z.pull f) (m.resW.unitMap t) := by
  rw [classOf, classOf, ← (cart n D).naturality (h := step12) (cart n C) _ (Et.pull _ m.resU)
    (Et.pull _ m.resV) (Et.pull _ m.resW), k.natural, ← KummerRoot.pull_comp,
    m.resW_ι, KummerRoot.pull_comp]
  all_goals rw [← Et.pull_comp, ← Et.pull_comp]
  · rw [m.resU_ι]
  · rw [m.resV_ι]
  · rw [m.resW_left]
  · rw [m.resW_right]

private def c (z : KummerRoot.On n S) : Et.cohom (ZMod n) (ProjectiveLine S) 2 :=
  k.classOf (cover S) (z.pull (π S)) (overlap S)

private lemma c_natural (z : KummerRoot.On n S) (f : X ⟶ S) :
    (Et.pull _ (map f)).H 2 (k.c z) = k.c (z.pull f) := by
  rw [c, k.pull_classOf (cover_map f), ← KummerRoot.pull_comp,
    map_π, map_overlap, KummerRoot.pull_comp, c]

private lemma c_adjusts (z : KummerRoot.On n S) {x : X ⟶ ProjectiveLine S}
    {C : TwoCover X} {u : C.Units} (h : Adjusts x C u) :
    (Et.pull _ x).H 2 (k.c z) = k.classOf C (z.pull (x ≫ π S)) u := by
  obtain ⟨D, g, f, v, e⟩ := h
  have hg := k.pull_classOf g (z.pull (x ≫ π S)) u
  rw [Et.pull_id, Cx.Hom.id_H, AddMonoidHom.id_apply, KummerRoot.pull_id, e,
    k.classOf_mul, k.classOf_right, add_zero] at hg
  rw [c, k.pull_classOf f, hg, ← KummerRoot.pull_comp]

private lemma c_apart (z : KummerRoot.On n S) {x y : X ⟶ ProjectiveLine S}
    (h : Apart x y) :
    (Et.pull _ x).H 2 (k.c z) + (Et.pull _ y).H 2 (k.c z) = 0 := by
  obtain ⟨C, u, hx, hy⟩ := h.pair
  rw [k.c_adjusts z hx, k.c_adjusts z hy, h.over, k.classOf_flip,
    k.classOf_neg, add_neg_cancel]

private lemma c_lands (z : KummerRoot.On n S) {x : X ⟶ ProjectiveLine S}
    {i : Fin 2} (h : Lands x i) : (Et.pull _ x).H 2 (k.c z) = 0 := by
  have hi : (Et.pull _ (chart S i).ι).H 2 (k.c z) = 0 := by
    have both := ((cart n (cover S)).left_exact step12
      (k.c z)).mpr ⟨_, rfl⟩
    fin_cases i
    · exact both.1
    · exact both.2
  have factors : Set.range x ⊆ Set.range (chart S i).ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.range_subset_iff.mpr h.mem
  rw [← IsOpenImmersion.lift_fac _ _ factors, Et.pull_comp, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, hi, map_zero]

private lemma c_complex (z : KummerRoot n ℂ) : k.c z.sp ≠ 0 := by
  intro h
  rw [c, classOf, (cart n _).right_exact step12] at h
  obtain ⟨a, b, he⟩ := h
  exact k.ne_complex z a b he

variable {K : Type} [Field K] [IsAlgClosed K]

omit [EtExcision] in
private lemma val_local (x : (Sp ℤ).GeomPt) : IsLocalHom x.val := inferInstance

omit [EtExcision] in
private lemma bridge (K : Type) [Field K] [IsAlgClosed K] :
    ∃ (R : Type) (_ : CommRing R) (_ : StrictHenselian R)
      (f : R →+* K), IsLocalHom f ∧ Nonempty (R →+* ℂ) := by
  let x : (Sp ℤ).GeomPt := ⟨⟨K⟩, Sp.map (Int.castRingHom K)⟩
  let y : (Sp ℤ).GeomPt := ⟨⟨ℂ⟩, Sp.map (Int.castRingHom ℂ)⟩
  have s : y.center ⤳ x.center := by
    apply (PrimeSpectrum.le_iff_specializes (R := ℤ) _ _).mp
    intro a ha
    let P : PrimeSpectrum ℂ := (default : Sp y.Ω)
    change (a : ℂ) ∈ P.asIdeal at ha
    rw [P.asIdeal.eq_bot_of_prime, Ideal.mem_bot, Int.cast_eq_zero] at ha
    rw [ha]; exact Ideal.zero_mem _
  obtain ⟨g⟩ := (Site.Gen.nonempty_et x y).mpr s
  exact ⟨x.O, inferInstance, inferInstance, x.val,
    val_local x, ⟨y.val.comp g.onO⟩⟩

variable [EtProperBaseChange.{0}]

private lemma c_ne (z : KummerRoot.On n (Sp K)) : k.c z ≠ 0 := by
  obtain ⟨z, rfl⟩ : ∃ w : KummerRoot n K, w.sp = z :=
    ⟨z.map Sp.global.symm.toRingHom, KummerRoot.ext (Sp.global.apply_symm_apply _)⟩
  obtain ⟨R, _, _, f, _, g⟩ := bridge K
  obtain ⟨g⟩ := g
  obtain ⟨w, rfl⟩ := KummerRoot.exists_of_map f z
  intro h
  have pb := EtProperBaseChange.qiso (isPullback_map (Sp.map f))
    (isStrictCenter_closedPoint R) (isStrictCenter_field default)
    (spMap_field_closed f default) (torsion n)
  have hw : k.c w.sp = 0 := by
    apply (pb 2).1
    rw [map_zero, k.c_natural, KummerRoot.pull_sp]
    exact h
  apply k.c_complex (w.map g)
  rw [← KummerRoot.pull_sp, ← k.c_natural, hw, map_zero]

private def generator : EtLineGenerator n where
  c z := k.c z
  natural := k.c_natural
  lands := k.c_lands
  apart := k.c_apart
  ne := k.c_ne

end EtLineSymbol

public theorem EtHasLineGenerator.assemblyStep
    [EtExcision.{0}] [EtProperBaseChange.{0}] [EtHasLineSymbol] :
    EtHasLineGenerator where
  nonempty n h := by
    have : NeZero n := ⟨(zero_lt_one.trans h).ne'⟩
    obtain ⟨k⟩ := EtHasLineSymbol.nonempty n h
    exact ⟨k.generator⟩

end OAI.NumberTheory.Transcendence
