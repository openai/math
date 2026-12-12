module

public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import OAI.NumberTheory.Transcendence.Deep.PBC.ProperBC
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Edge

/-!
# Low-degree Hochschild–Serre descent via a section

Based on Edge and PBC. Relative descent theorem:
for a map over a field between proper schemes inducing
cohomology isomorphisms geometrically in all degrees below `i`,
degree-`i` cohomology over the field and over the algebraic closure
(Galois invariants) form a cartesian square.

Also record an integral descent observation: if a family of stalk elements
is a section after pulling back along an integral surjection, then it
is already a section. (Even arbitrary stalk-families!)
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {K Ω : Type} [Field K] [Field Ω]

namespace OverPoint

private lemma rational_sp [IsAlgClosed Ω] {A : Type} [CommRing A]
    (f : Sp A ⟶ Sp Ω) [IsIntegralHom f] (a : Sp A) :
    ∃ p : Sp Ω ⟶ Sp A, p ≫ f = 𝟙 _ ∧ p default = a := by
  let g := Sp.pre f
  have hg : IsIntegralHom (Sp.map g) := (Sp.map_pre f).symm ▸ inferInstanceAs (IsIntegralHom f)
  have : a.asIdeal.IsPrime := (show PrimeSpectrum _ from a).isPrime
  let r := Ideal.Quotient.mk a.asIdeal
  have hi : (r.comp g).IsIntegral :=
    RingHom.IsIntegral.trans _ _ (IsIntegralHom.SpecMap_iff.mp hg)
      (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).to_isIntegral
  let e := RingEquiv.ofBijective (r.comp g) (IsAlgClosed.ringHom_bijective_of_isIntegral _ hi)
  let k := e.symm.toRingHom.comp r
  have hk : k.comp g = RingHom.id _ := RingHom.ext (e.symm_apply_apply)
  refine ⟨Sp.map k, ?_, ?_⟩
  · rw [← show Sp.map g = f from Sp.map_pre f, ← Sp.map_comp, hk, Sp.map_id]
  · refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
    let d : Sp Ω := default
    change e.symm (r x) ∈ d.asIdeal ↔ x ∈ a.asIdeal
    have : d.asIdeal.IsPrime := (show PrimeSpectrum Ω from d).isPrime
    have hz : d.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [hz, Ideal.mem_bot, map_eq_zero_iff _ e.symm.injective]
    exact Ideal.Quotient.eq_zero_iff_mem

private lemma rational [IsAlgClosed Ω] (f : X ⟶ Sp Ω) [IsIntegralHom f] (a : X) :
    ∃ p : Sp Ω ⟶ X, p ≫ f = 𝟙 _ ∧ p default = a := by
  have := isAffine_of_isAffineHom f
  obtain ⟨p, hp, ha⟩ := rational_sp (X.isoSpec.inv ≫ f) (X.isoSpec.hom a)
  refine ⟨p ≫ _, (Category.assoc ..).trans hp, ?_⟩
  rw [Scheme.Hom.comp_apply, ha]
  simp

public lemma exists_lift_integral (x : X.GeomPt) (f : Y ⟶ X) [IsIntegralHom f]
    (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨z, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback y _
    (show f y = x.hom default from h)
  obtain ⟨p, hp, hz⟩ := rational (pullback.snd f x.hom) z
  refine ⟨⟨p ≫ _, by rw [Category.assoc, pullback.condition, ← Category.assoc, hp,
    Category.id_comp]⟩, congrArg (pullback.fst f x.hom) hz⟩

end OverPoint

namespace EtSite

open OverPoint
variable {A : X.GeomPt → Type*} {a : Sheets (S := EtSite X) A}
variable (i : Y ⟶ X)

lemma reflect_open_integral [IsIntegralHom i] [Surjective i] (P : X.GeomPt → Prop)
    (W : Y.Opens) (h : ∀ y : Y.GeomPt, P (y.push i) ↔ y.center ∈ W) :
    ∃ V : X.Opens, ∀ x : X.GeomPt, P x ↔ x.center ∈ V := by
  refine ⟨⟨(i '' W.carrierᶜ)ᶜ, (i.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩,
    fun x => ⟨?_, ?_⟩⟩
  · rintro hx ⟨y, hy, e⟩
    obtain ⟨t, rfl⟩ := x.exists_lift_integral i y e
    exact hy ((h t.up).mp (by simpa only [t.push_up]))
  · intro hx
    obtain ⟨y, e⟩ := i.surjective x.center
    obtain ⟨t, rfl⟩ := x.exists_lift_integral i y e
    rw [← t.push_up, h]
    exact not_not.mp fun n => hx ⟨_, n, e⟩

public lemma reflect_global_integral [IsIntegralHom i] [Surjective i] {s : ∀ x, A x}
    (h : ((map i).pullSheets a).Global (fun y => s (map i y))) :
    a.Global s := by
  refine Sheets.global_of_wholeAt fun x => ?_
  obtain ⟨U, t, r, hr, he⟩ := a.exists_good (s x)
  let j := pullback.fst U.hom i
  let b := (map U.hom).pullSheets a
  have hs : ((map j).pullSheets b).Global (fun y => s (map U.hom (map j y))) := by
    unfold b
    rw [← Geom.pull_comp]
    change (((map U.hom).comp (map j)).pullSheets a).Global
      (fun y => s (((map U.hom).comp (map j)) y))
    rw [← map_comp, show j ≫ _ = _ from pullback.condition, map_comp, Geom.pull_comp]
    exact (map _).pull_global h
  have hr' : b.Global (fun y => r _ (y.taut U.hom)) :=
    fun V => (map _).pull_good (OverSite.taut_global U V) hr
  obtain ⟨W, hW⟩ := eq_global_open ((map j).pull_global hr') hs
  obtain ⟨V, hV⟩ := reflect_open_integral j (fun y => r _ (y.taut U.hom) =
    s (map U.hom y)) W hW
  have H (x) (t : (EtSite X).ptOver U x) : r x t = s x ↔ t.up.center ∈ V := by
    induction x,t using Lift.induction with | taut y => exact hV y
  obtain ⟨u,_⟩ := t.refine_open V ((H _ _).mp he)
  have he : MorphismProperty.IsMultiplicative @Etale.{0} :=
    HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities
  have : MorphismProperty.IsStableUnderComposition @Etale.{0} := he.toIsStableUnderComposition
  exact ⟨_, u, (hr.res (OverChart.joinHom U _)).congr fun y v =>
    (H _ _).mpr v.up.center.property⟩

lemma gal_transitive [Algebra K Ω] [Normal K Ω] (x y : (Sp Ω).GeomPt)
    (e : map (Sp.map (algebraMap K Ω)) x = map (Sp.map (algebraMap K Ω)) y) :
    ∃ σ : Gal(Ω/K), map (Sp.map σ.toAlgHom.toRingHom) x = y := by
  obtain ⟨I,x⟩ := x
  obtain ⟨J,y⟩ := y
  obtain ⟨rfl,e⟩ := OverPoint.mk.inj e
  let := (Sp.pre x).toAlgebra
  let := ((Sp.pre x).comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω I.carrier := IsScalarTower.of_algebraMap_eq' rfl
  let g : Ω →ₐ[K] I.carrier :=
    { Sp.pre y with
      commutes' := fun a => DFunLike.congr_fun
        (show (Sp.pre y).comp (algebraMap K Ω) = (Sp.pre x).comp (algebraMap K Ω) by
          apply Function.LeftInverse.injective Sp.pre_map
          rw [Sp.map_comp, Sp.map_comp, Sp.map_pre, Sp.map_pre]
          exact (eq_of_heq e).symm) a }
  use g.restrictNormal' Ω
  refine congrArg (OverPoint.mk I) ?_
  rw [← Sp.map_pre x, ← Sp.map_comp, ← Sp.map_pre y]
  exact congrArg Sp.map (RingHom.ext (g.restrictNormal_commutes Ω))

end EtSite

lemma AbSh.Arrow.lift_fixed {A : AbSh (EtSite X)} {B : AbSh (EtSite Y)}
    (u : A.Arrow B) {i : Y ⟶ X} [IsIntegralHom i] [Surjective i]
    (hi : u.base = EtSite.map i) (hu : ∀ y, Function.Bijective (u.app y))
    (s : B.Sections)
    (deck : ∀ y z, u.base y = u.base z → ∃ v : B.Arrow B,
      v.comp u = u ∧ v.base y = z ∧ v.app y (s (v.base y) ()) = s y ()) :
    ∃ t : A.Sections, ∀ y, u.app y (t (u.base y) ()) = s y () := by
  classical
  have surj : Function.Surjective u.base := by
    rw [hi]
    intro x
    obtain ⟨y, e⟩ := i.surjective x.center
    obtain ⟨t,-⟩ := x.exists_lift_integral i y e
    exact ⟨t.up, t.push_up⟩
  have (x : X.GeomPt) : ∃ t : (∀ x, A.stalk x), ∀ y, u.base y = x → u.app y (t _) = s y () := by
    obtain ⟨z, rfl⟩ := surj x
    obtain ⟨a, ha⟩ := (hu z).2 (s z ())
    let t : ∀ x, A.stalk x := Pi.single (u.base z) a
    refine ⟨t, fun y e => ?_⟩
    obtain ⟨v, h, hv, hs⟩ := deck y z e
    rw [← h, ← hs]
    exact congrArg (v.app y)
      (show u.app (v.base y) (t _) = s _ _ by
        rw [hv, show t (u.base z) = a from Pi.single_eq_same ..]; exact ha)

  choose t ht using this
  let a x := t x x
  have ga : A.sheets.Global a := by
    apply EtSite.reflect_global_integral i
    rw [← hi]
    exact fun U => u.map.reflect (fun y => (hu y).1)
      ((s.isGlobal U).congr fun y _ => (ht _ y rfl).symm)
  exact ⟨A.sheets.mkGlobal a ga, fun y => ht _ y rfl⟩

namespace Et.Direct

open EtSite (map)

universe u
variable {M : Type u} [AddCommGroup M]
variable {S X' Y' S' : Scheme.{0}}
variable {a : X ⟶ S} {b : Y ⟶ S} {a' : X' ⟶ S'} {b' : Y' ⟶ S'}
variable {d : ℤ}

attribute [local irreducible] CxSh.Hom.rg CxSh.Arrow.rg

variable {f : Y ⟶ X} {f' : Y' ⟶ X'} {i : S' ⟶ S}
variable {j : X' ⟶ X} {k : Y' ⟶ Y}

abbrev probe (a : X ⟶ S) (d : ℤ) :
    cohom M X d →+ ((Direct M a).H d).Sections :=
  ((Direct M a).edge d).comp (((map a).leray _).H d)

-- edge_leray of MixedTate.Andre.Rf (avoid Betti import).
lemma probe_eval (a : X ⟶ S) (x : cohom M X d) (p : S.GeomPt) :
    probe a d x p () = ((map a).toStalk _ p).H d x := by
  let F := Direct M a
  have w : ((F.coEdge _ _ ()).comp ((map a).leray _)) = (map a).toStalk _ p := by
    change ((F.stalkRetraction p).comp (F.god.globalEval p)).comp _ = _
    rw [Cx.Hom.comp_assoc, Geom.globalEval_leray, ← Cx.Hom.comp_assoc,
      CxSh.stalkRetraction_augment]; rfl
  rw [← w, Cx.Hom.comp_H]; rfl

lemma probe_bc (s : IsPullback j a' a i) (x : cohom M X d) (p : S'.GeomPt) :
    ((bc M j s).app p).H d (probe a d x (map i p) ()) =
      probe a' d ((pull M j).H d x) p () := by
  rw [probe_eval, probe_eval]
  unfold bc
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, CxSh.Arrow.toStalk, Cx.Hom.comp_H]
  rfl

lemma res_toStalk (e : f ≫ a = b) (p : S.GeomPt) :
    ((res M f e).app p).comp ((map a).toStalk _ p) =
      ((map b).toStalk _ p).comp (pull M f) :=
  (coeffArrow M f).toStalk (f := map a) (g := map b) (i := .id _)
    (by rw [Geom.id_comp, ← e, EtSite.map_comp]; rfl) p

lemma probe_res (e : f ≫ a = b) (x : cohom M X d) (p : S.GeomPt) :
    ((res M f e).app p).H d (probe a d x p ()) =
      probe b d ((pull M f).H d x) p () := by
  rw [probe_eval, probe_eval, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    res_toStalk, Cx.Hom.comp_H]
  rfl

lemma probe_injective (a : X ⟶ S) (p : S.GeomPt) (hp : IsStrictCenter p.center) :
    Function.Injective (fun x : cohom M X d => probe a d x p ()) := by
  simp only [probe_eval]
  exact ((map a).toStalk_qiso _ hp.etCenter d).1

lemma probe_cartesian (e : f ≫ a = b)
    (he : ∀ p n, n < d → Function.Bijective (((res M f e).app p).H n))
    (r : ((Direct M a).H d).Sections) (y : cohom M Y d)
    (h : ∀ p, ((res M f e).app p).H d (r p ()) = probe b d y p ()) :
    ∃! x, probe a d x = r ∧ (pull M f).H d x = y := by
  obtain ⟨z, ⟨hz, hz'⟩, huniq⟩ :=
    (res M f e).edge_lift he r (((map b).leray _).H d y) h
  obtain ⟨x, rfl⟩ := (leray_qiso M a d).2 z
  have comm (w) : (res M f e).rg.H d (((map a).leray _).H d w) =
      ((map b).leray _).H d ((pull M f).H d w) := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, res_leray, Cx.Hom.comp_H]; rfl
  rw [comm] at hz'
  refine ⟨x, ⟨hz, (leray_qiso M b d).1 hz'⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact (leray_qiso M a d).1 (huniq _ ⟨hw, by rw [comm, hw']⟩)

variable [EtProperBaseChange.{u}] [IsProper a] [IsProper b]
variable [IsIntegralHom i] [Surjective i]

lemma probe_descend (hM : IsAddTorsion M) (s : IsPullback j a' a i) (z : cohom M X' d)
    (deck : ∀ y y', map i y = map i y' →
      ∃ (u : S' ⟶ S') (v : X' ⟶ X'), u ≫ i = i ∧ v ≫ j = j ∧ IsPullback v a' a' u ∧
      map u y = y' ∧ (pull M v).H d z = z) :
    ∃ r : ((Direct M a).H d).Sections, ∀ p,
      ((bc M j s).app p).H d (r (map i p) ()) = probe a' d z p () := by
  refine ((bc M j s).H d).lift_fixed (i := i) rfl
    (fun p => bc_proper M s hM p d) (probe a' d z) (fun y y' e => ?_)
  obtain ⟨u,v,hu,hv,t,he,hz⟩ := deck y y' e
  refine ⟨(bc M v t).H d, ?_, he, (probe_bc t z y).trans (by rw [hz])⟩
  rw [← CxSh.Arrow.comp_H]
  refine congrArg (fun u => CxSh.Arrow.H u d) ?_
  simp only [bc, CxSh.Arrow.Rpush_comp]
  exact CxSh.Arrow.Rpush_congr (by rw [← coeffArrow_comp, hv]) (by rw [← EtSite.map_comp, hu]) _ _

lemma cart_integral
    (hM : IsAddTorsion M) (s : IsPullback j a' a i) (t : IsPullback k b' b i)
    [Nonempty S'] (hc : ∀ p : S', IsStrictCenter p)
    (e : f ≫ a = b) (e' : f' ≫ a' = b') (w : k ≫ f = f' ≫ j)
    (low : ∀ n, n < d → Function.Bijective ((pull M f').H n))
    (z : cohom M X' d)
    (deck : ∀ y y', map i y = map i y' →
      ∃ (u : S' ⟶ S') (v : X' ⟶ X'), u ≫ i = i ∧ v ≫ j = j ∧ IsPullback v a' a' u ∧
      map u y = y' ∧ (pull M v).H d z = z)
    (y : cohom M Y d) (hy : (pull M k).H d y = (pull M f').H d z) :
    ∃! x, (pull M j).H d x = z ∧ (pull M f).H d x = y := by
  have surj : Function.Surjective (map i) := by
    intro p
    obtain ⟨q, eq⟩ := i.surjective p.center
    obtain ⟨u,-⟩ := p.exists_lift_integral i q eq
    exact ⟨u.up, u.push_up⟩
  obtain ⟨r, hr⟩ := probe_descend hM s z deck

  have iff (x : cohom M X d) : (pull M j).H d x = z ↔ probe a d x = r := by
    constructor
    · intro hx
      ext p
      obtain ⟨p, rfl⟩ := surj p
      apply (bc_proper M s hM p d).1
      rw [probe_bc, hx, hr]
    · intro hx
      exact probe_injective a' (OverPoint.ofPoint (Classical.ofNonempty : S')) (hc _)
        ((probe_bc s x _).symm.trans (by rw [hx, hr]))
  simp only [iff]
  refine probe_cartesian e ?_ r y ?_
  · intro p n hn
    obtain ⟨p, rfl⟩ := surj p
    apply (Cx.bijective_H_iff_square (bc_res M e e' s t w p).symm (bc_proper M s hM p n)
      (bc_proper M t hM p n)).mpr
    exact (Cx.bijective_H_iff_square (res_toStalk e' p)
      ((map a').toStalk_qiso _ (hc _).etCenter n)
      ((map b').toStalk_qiso _ (hc _).etCenter n)).mp (low n hn)
  · intro p
    obtain ⟨p, rfl⟩ := surj p
    apply (bc_proper M t hM p d).1
    rw [probe_bc, hy, ← probe_res e',
      ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, bc_res M e e' s t w,
      Cx.Hom.comp_H, AddMonoidHom.comp_apply, hr]

end Et.Direct

namespace Et

universe u
variable {M : Type u} [AddCommGroup M] [EtProperBaseChange.{u}]
variable {X' Y' : Scheme.{0}} [Algebra K Ω] [IsAlgClosure K Ω]
variable {a : X ⟶ Sp K} {b : Y ⟶ Sp K} {a' : X' ⟶ Sp Ω} {b' : Y' ⟶ Sp Ω}
variable {f : Y ⟶ X} {f' : Y' ⟶ X'} {j : X' ⟶ X} {k : Y' ⟶ Y}
variable [IsProper a] [IsProper b]

/-- Relative descent using the geometric low-degree comparison of `f`. -/
public theorem descent_field
    (s : IsPullback j a' a (Sp.map (algebraMap K Ω)))
    (t : IsPullback k b' b (Sp.map (algebraMap K Ω)))
    (e : f ≫ a = b) (e' : f' ≫ a' = b') (w : k ≫ f = f' ≫ j)
    (hM : IsAddTorsion M)
    {d : ℤ} (low : ∀ n, n < d → Function.Bijective ((pull M f').H n))
    (z : cohom M X' d)
    (hz : ∀ σ : Gal(Ω/K), ∃ v : X' ⟶ X', v ≫ j = j ∧
      v ≫ a' = a' ≫ Sp.map σ.toAlgHom.toRingHom ∧ (pull M v).H d z = z)
    (y : cohom M Y d) (hy : (pull M k).H d y = (pull M f').H d z) :
    ∃! x, (pull M j).H d x = z ∧ (pull M f).H d x = y := by

  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Surjective (Sp.map (algebraMap K Ω)) :=
    ⟨fun _ => ⟨default, Subsingleton.elim ..⟩⟩
  have : IsIntegralHom (Sp.map (algebraMap K Ω)) :=
    IsIntegralHom.SpecMap_iff.mpr (fun x => Algebra.IsIntegral.isIntegral (R := K) x)
  refine Direct.cart_integral hM s t isStrictCenter_field e e' w low z ?_ y hy
  intro x x' he
  obtain ⟨σ, hx⟩ := EtSite.gal_transitive x x' he
  have hσ : Sp.map σ.toAlgHom.toRingHom ≫ Sp.map (algebraMap K Ω) = Sp.map (algebraMap K Ω) := by
    rw [← Sp.map_comp]; exact congrArg Sp.map (RingHom.ext σ.commutes)
  obtain ⟨v, hv, h, hz'⟩ := hz σ
  exact ⟨_, v, hσ, hv, IsPullback.of_right (by rw [hv, hσ]; exact s) h s, hx, hz'⟩

omit [EtProperBaseChange.{u}] in
public lemma bijective_low_of_connected_section
    (f : Y ⟶ X) (g : X ⟶ Y) [GeometricallyConnected g] (h : f ≫ g = 𝟙 Y)
    (d : ℤ) (hd : d < 1) :
    Function.Bijective ((pull M f).H d) := by
  rcases (show d ≤ 0 by omega).eq_or_lt with (rfl | hd)
  · refine Function.bijective_iff_has_inverse.mpr ⟨(pull M g).H 0, fun x => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := (lcEquiv _ _).surjective x
      rw [pull_lcEquiv, pull_lcEquiv]
      congr 1
      refine LocallyConstant.ext fun y =>
        x.apply_eq_of_isPreconnected
          (g.isConnected_preimage_singleton (g y)).isPreconnected
          (show g (f (g y)) = g y by rw [← Scheme.Hom.comp_apply, h]; rfl) rfl
    · rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp, h, pull_id, Cx.Hom.id_H]; rfl
  · exact Cx.bijective_of_subsingletons _
      ((coeff_isGE M _).Rsections.H d hd)
      ((coeff_isGE M _).Rsections.H d hd)

/-- Hochschild–Serre descent in degree one with a section
of a component projection to a finite scheme.
(Use `y=0` for a normalized descent.) -/
public theorem descent_one
    (s : IsPullback j a' a (Sp.map (algebraMap K Ω)))
    (f : Y ⟶ X) (g : X ⟶ Y) [GeometricallyConnected g] [IsIntegralHom b]
    (e : f ≫ g = 𝟙 Y) (w : g ≫ b = a)
    (hM : IsAddTorsion M)
    (z : cohom M X' 1)
    (hz : ∀ σ : Gal(Ω/K), ∃ v : X' ⟶ X', v ≫ j = j ∧
      v ≫ a' = a' ≫ Sp.map σ.toAlgHom.toRingHom ∧ (pull M v).H 1 z = z)
    (y : cohom M Y 1) :
    ∃! x, (pull M j).H 1 x = z ∧ (pull M f).H 1 x = y := by
  let i := Sp.map (algebraMap K Ω)
  let t := IsPullback.of_hasPullback b i
  let k := pullback.fst b i
  let b' := pullback.snd b i
  have wf : f ≫ a = b := by rw [← w, ← Category.assoc, e, Category.id_comp]
  obtain ⟨ft, hfj, hfa⟩ := s.exists_lift (k ≫ f) b' (by rw [Category.assoc, wf]; exact t.w)
  obtain ⟨gt, hgk, hgb⟩ := t.exists_lift (j ≫ g) a' (by rw [Category.assoc, w]; exact s.w)
  have sq : IsPullback j gt g k :=
    IsPullback.of_bot (by rw [w, hgb]; exact s) hgk.symm t
  have : GeometricallyConnected gt :=
    MorphismProperty.of_isPullback sq inferInstance
  have hfg : ft ≫ gt = 𝟙 _ := t.hom_ext
    (by rw [Category.assoc, hgk, ← Category.assoc, hfj, Category.assoc, e,
      Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, hgb, hfa, Category.id_comp])
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := IsTuft.of_integral b' (isStrictCenter_field default)
  exact descent_field s t wf hfa hfj.symm hM
    (bijective_low_of_connected_section ft gt hfg)
    z hz y ((cohom_tuft _ one_ne_zero).elim ..)

end Et
end OAI.NumberTheory.Transcendence
