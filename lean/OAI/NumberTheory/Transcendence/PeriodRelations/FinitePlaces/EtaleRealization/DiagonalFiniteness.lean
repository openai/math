module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.DiagonalClass
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Topos.Subcomplex
import OAI.NumberTheory.Transcendence.Deep.Et.RecordIso

/-!
# Finiteness via a diagonal class
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD

open CxSh Et
open Function (Injective Surjective Bijective)

universe u

variable {l : ℕ} {m : ℤ} {P U : Scheme.{0}}

/-! ## Finiteness of orbits under projections -/

section
variable {V : Type 1} [AddCommGroup V]

lemma compact_factors [Fact l.Prime] [Module (ZMod l) V]
    (hc : CohCompactSite.{1,1,1} (EtSite P))
    {i : ℤ} (x : Hirsch.coeH P (Cx.single i V) m) :
    ∃ W : Submodule (ZMod l) V, Finite W ∧
      ∃ y : Hirsch.coeH P (Cx.single i W) m,
        Hirsch.pushK P (Cx.single.map i W.subtype.toAddMonoidHom) y = x := by
  classical
  let W (s : Finset V) := Submodule.span (ZMod l) (s : Set V)
  let f {s t} (e : s ≤ t) : W s →+ W t :=
    (Submodule.inclusion (Submodule.span_mono e)).toAddMonoidHom
  let g (s) := (W s).subtype.toAddMonoidHom
  have h : IsDirectLimit.Add (@f) g :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
     fun v => ⟨{v}, ⟨v, Submodule.subset_span (by simp)⟩, rfl⟩,
     fun e => ⟨_, le_rfl, Subtype.ext e⟩⟩
  have E := Cx.single.isEColim h i
  obtain ⟨s,y,e⟩ := (hc (fun _ _ e => .const _ (Cx.single.map i (f e)))
    (fun s => .const _ (Cx.single.map i (g s))) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) i (fun _ _ => Cx.single.isGE) (fun _ => Cx.single.isGE)
    (fun _ => E.isHColim) m).surj x
  have : Module.Finite (ZMod l) (W s) := Module.Finite.span_of_finite _ s.finite_toSet
  exact ⟨W s, Module.finite_of_finite (ZMod l), y, e⟩

end

lemma finite_projections [Fact l.Prime]
    (hc : CohCompactSite.{1,1,1} (EtSite P))
    {K : Cx.{1}} {i : ℤ} (x : Hirsch.coeH P K m) :
    (Set.range fun τ : K ⟶ₖ sing l i => Hirsch.pushK P τ x).Finite := by
  let V := (K ⟶ₖ sing l i) → ZMod l
  let π (τ) : V →+ ZMod l := ⟨⟨fun f => f τ, rfl⟩, fun _ _ => rfl⟩
  let f : K ⟶ₖ Cx.single i V := Cx.single.lift
    (AddMonoidHom.pi (fun τ : K ⟶ₖ sing l i => Cx.single.val.comp (τ.f i)))
    (fun z h => funext fun τ => by
      change Cx.single.val (τ.f i z) = 0
      rw [(Cx.single.bdry _).mp (h.map τ), map_zero])
  have hf (τ) : (Cx.single.map i (π τ)).comp f = τ := by
    refine Cx.single.lift_ext fun z => ?_
    rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, show f.f i = _ from Cx.single.lift_f ..]
    rfl
  obtain ⟨W,hW,y,hy⟩ := compact_factors (l := l) hc (Hirsch.pushK P f x)
  have : Finite (W →+ ZMod l) := Finite.of_injective _ DFunLike.coe_injective
  refine (Set.finite_range (fun g : W →+ ZMod l => Hirsch.pushK P (Cx.single.map i g) y)).subset ?_
  rintro _ ⟨τ,rfl⟩
  exact ⟨(π τ).comp W.subtype.toAddMonoidHom,
    by dsimp only; rw [Cx.single.map_comp, ← Hirsch.pushK_comp, hy, Hirsch.pushK_comp, hf]⟩

section
variable (j : U ⟶ P) [Etale j]

abbrev dom := (EtSite P).yon (Scheme.EtChart.of j)

def slice (K : Cx) (i : ℤ) :
    h (dom j) (const _ K) i ≃+ Hirsch.coeH U K i :=
  let a := Arrow.const (EtSite.map j) (.id K)
  have ha : a.IsPull := fun _ _ => Function.bijective_id
  AddEquiv.ofBijective ((a.onCochains (EtSite.tautPiece j)).H i)
    (Cx.Hom.qiso_of_bijective _ (ha.onCochains_of_slice (EtSite.isSlice_tautPiece j)) i)

lemma slice_hm {K : Cx} {B : Cx} (f : K ⟶ₖ B) {i : ℤ}
    (x : h (dom j) (const _ K) i) :
    slice j B i (hm _ (.const _ f) i x) =
      Hirsch.pushK U f (slice j K i x) := by
  simp only [slice, AddEquiv.ofBijective_apply, hm, Hirsch.pushK]
  change _ = ((Hom.const _ f).onCochains (topD _)).H i _
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply
        ((Hom.const _ f).onCochains _ |>.H i),
      ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
      ← Hom.onCochains_arrow, ← Hom.onCochains_arrow,
      ← Arrow.onCochains_comp, ← Arrow.onCochains_comp]
  refine Cx.Hom.congr_H (Arrow.onCochains_congr
    (Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm)
      (fun _ => by rfl)) (fun _ _ _ => rfl)) _

lemma finite_dom [Fact l.Prime] [SiteTower.Continuity.{1,1,1,1,1}]
    [CompactSpace U] [QuasiSeparatedSpace U]
    {K : Cx.{1}} {i : ℤ} (x : h (dom j) (const _ K) m) :
    (Set.range fun τ : K ⟶ₖ sing l i => hm _ (.const _ τ) m x).Finite := by
  apply Set.Finite.of_finite_image (f := slice j _ m)
  · refine (finite_projections (l := l) (i := i) (EtSite.cohCompactSite U)
      (slice j K m x)).subset ?_
    rintro _ ⟨_, ⟨τ,rfl⟩,rfl⟩
    exact ⟨τ,(slice_hm j τ x).symm⟩
  · exact (slice j _ m).injective.injOn

end

lemma dual_after_aug [Fact l.Prime] {S : Site} {A : CxSh S}
    (hA : Good l A) (a : A.Rsections.H m) (ha : a ≠ 0) :
    ∃ τ : A.god.Rsections ⟶ₖ sing l m, (τ.comp A.augment.rg).H m a = Hirsch.one (ZMod l) m := by
  let := hA.kill.scalar
  have hz : A.augment.rg.H m a ≠ 0 :=
    fun e => ha (((A.augment_qiso hA.bdd).rg m).1 (e.trans (map_zero _).symm))
  obtain ⟨τ,-,hτ⟩ := Hirsch.dual_one (F := ZMod l) _ hz
  exact ⟨τ, by rw [Cx.Hom.comp_H]; exact hτ⟩

namespace Diag

variable {D : Diag l m P} {i j n : ℤ} {W : Sh (EtSite P)}

namespace Choice

universe v
variable {A : CxSh.{_,u} (EtSite P)} {B : CxSh.{_,v} (EtSite P)}
    (c : D.Choice A) (c' : D.Choice B)
    [EtIntegralBC.{u}] [EtProperBaseChange.{u}] [Fact l.Prime]

def slant (W : Sh (EtSite P)) (τ : A.Rsections ⟶ₖ sing l i) (j : ℤ) :
    h W (A.shift (-m)) j →+ h W (L l P i) j :=
  (hm _ (.const _ τ) j).comp (c.roof.send W j)

@[simp] lemma slant_zero : c.slant W (0 : A.Rsections ⟶ₖ sing l i) j = 0 := by
  simp [slant]

lemma slant_sub (τ υ : A.Rsections ⟶ₖ sing l i) (x : h W (A.shift (-m)) j) :
    c.slant W (τ - υ) j x = c.slant W τ j x - c.slant W υ j x := by
  rw [slant, show Hom.const _ (τ - υ) = Hom.const (EtSite P) τ - Hom.const _ υ from rfl, hm_sub]
  rfl

lemma slant_nat [EtIntegralBC.{v}] [EtProperBaseChange.{v}]
    (f : A.Hom B) (τ : B.Rsections ⟶ₖ sing l i) (x : h W (A.shift (-m)) j) :
    c'.slant W τ j (hm W (f.shift (-m)) j x) = c.slant W (τ.comp f.rg) j x := by
  rw [slant, AddMonoidHom.comp_apply, c.roof_nat, ← hm_comp, ← Hom.const_comp]
  rfl

end Choice

/-! ## Finite ordinary cohomology -/

namespace Leading

variable {t : cohom (ZMod l) P m} (ht : D.Leading t) [Fact l.Prime]
variable [EtIntegralBC.{0}] [EtProperBaseChange.{0}]
include ht

lemma right_bij (τ : cochain (ZMod l) P ⟶ₖ sing l m)
    (e : τ.H m t = Hirsch.one (ZMod l) m) :
    Bijective (D.unit.slant W τ j) :=
  (sourceGen l P m).yoneda_iso D.unit.roof (.const _ τ) (gen l P m) (ht.evaluate_right τ e) W j

variable [EtIntegralBC.{1}] [EtProperBaseChange.{1}]
variable {F : CxSh.{_,0} (EtSite P)}

/-- The diagonal correspondence reconstructs ordinary cohomology from
a single class (`v`) and various projections in just one fiber degree. -/
lemma ordinary (g : Generator l W F i) (e : n + -m = i) :
    ∃ _b : h W (Lambda l P) i ≃+ h W (L l P m) n,
    ∃ v : h W (const _ F.Rsections) n,
    Surjective (fun τ : F.Rsections ⟶ₖ sing l m => hm _ (.const _ τ) n v) := by
  obtain ⟨τ,hτ⟩ := dual_after_aug D.unit.good t ht.ne_zero
  have iso := ht.right_bij (W := W) (j := n) _ hτ
  refine ⟨(hShift W (Lambda l P) e).symm.trans (AddEquiv.ofBijective _ iso),
    (D.standard g.good).roof.send W n ((hShift _ _ e).symm g.xi), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := iso.2 x
  rw [← D.unit.slant_nat (D.standard D.unit.good.god)]
  let y := hm _ ((Lambda l P).augment.shift (-m)) n x
  obtain ⟨f, hf⟩ := g.yoneda_surj D.unit.good (hShift _ _ e y)
  refine ⟨τ.comp f.rg, ?_⟩
  change (D.standard g.good).slant W (τ.comp f.rg) n ((hShift _ _ e).symm g.xi) = _
  rw [← (D.standard g.good).slant_nat (D.standard D.unit.good.god)]
  refine congrArg ((D.standard D.unit.good.god).slant W τ n) ?_
  apply (hShift _ _ e).injective
  rw [hShift_hm, AddEquiv.apply_symm_apply, hf]

lemma ordinary_high (g : Generator l W F i) (hi : m < i) :
    Subsingleton (h W (Lambda l P) i) := by
  obtain ⟨e,v,hv⟩ := ht.ordinary (n := i+m) g (by omega)
  have hf := g.isGE.Rsections m hi
  have : Subsingleton (F.Rsections ⟶ₖ sing l m) :=
    ⟨fun f g => Cx.single.lift_ext fun x => by
      rw [show x = 0 from Subsingleton.elim ..]; simp⟩
  exact (e.symm.surjective.comp hv).subsingleton

lemma ordinary_finite [SiteTower.Continuity.{1,1,1,1,1}]
    [CompactSpace U] [QuasiSeparatedSpace U] (j : U ⟶ P) [Etale j]
    (g : Generator l (dom j) F i) : Finite (h (dom j) (Lambda l P) i) := by
  obtain ⟨e,v,hv⟩ := ht.ordinary (n := i+m) g (by omega)
  have h := finite_dom (l := l) (i := m) j v
  rw [hv.range_eq, Set.finite_univ_iff] at h
  exact Finite.of_injective _ e.injective

/-! ## Compact finiteness and vanishing -/

/-- A slant detects the compact class `a` through a single cohomology group on W. -/
lemma detect (g : Generator l W F i) (e : n + -m = i)
    (a : F.Rsections.H 0) (τ : F.god.Rsections ⟶ₖ sing l 0)
    (hτ : (τ.comp F.augment.rg).H 0 a = Hirsch.one (ZMod l) 0) :
    (D.standard g.good).slant W (τ.comp F.augment.rg) n (g.shift e).xi ≠ 0 := by
  obtain ⟨b,hb⟩ := (gen l P 0).yoneda_surj g.good (hm (topD _) F.augment 0 a)
  have eb : (τ.comp b.rg).H 0 (gen l P 0).xi = Hirsch.one (ZMod l) 0 := by
    rw [Cx.Hom.comp_H, AddMonoidHom.comp_apply]
    change τ.H 0 (hm _ b 0 _) = _
    rw [hb]
    exact (by rw [Cx.Hom.comp_H] at hτ; exact hτ)
  intro h
  have qa : (F.augment.shift (-m)).Qiso := fun p =>
    (Cx.Hom.qiso_shift _).mpr (F.augment_qiso g.good.bdd p)
  obtain ⟨y,hy⟩ := (hm_bij qa).2 (hm (topD _) (b.shift (-m)) m (sourceGen l P m).xi)
  apply ht.evaluate_left _ eb
  change D.unit.slant (topD _) (τ.comp b.rg) m (sourceGen l P m).xi = 0
  rw [← D.unit.slant_nat (D.standard g.good.god), ← hy,
      (D.standard g.good).slant_nat]

  have H := (g.shift e).yoneda (D.standard g.good).roof (gen l P 0).good
    (.const _ (τ.comp F.augment.rg)) 0 (by rw [hm_zero]; exact h) _ y
  rwa [hm_zero] at H

lemma compact_zero (g : Generator l W F i) (e : n + -m = i)
    (h : Subsingleton (h W (Lambda l P) n)) :
    Subsingleton (F.Rsections.H 0) := by
  constructor
  intro a b
  rw [← sub_eq_zero]
  by_contra ha
  obtain ⟨τ,hτ⟩ := dual_after_aug g.good _ ha
  exact ht.detect g e _ τ hτ (h.elim ..)

lemma compact_finite (g : Generator l W F i) (e : n + -m = i)
    (h : Finite (h W (Lambda l P) n)) :
    Finite (F.Rsections.H 0) := by
  have : Finite ((sing l 0).H 0) := Finite.of_equiv (ZMod l)
    (Cx.single.HEquiv _ _).symm.toEquiv
  let p (τ : F.god.Rsections ⟶ₖ sing l 0) :=
    (D.standard g.good).slant W (τ.comp F.augment.rg) n (g.shift e).xi
  choose s hs using (fun x : Set.range p => x.property)
  apply Finite.of_injective (fun a x => ((s x).comp F.augment.rg).H 0 a)
  intro a b hab
  rw [← sub_eq_zero]
  by_contra ha
  obtain ⟨τ,hτ⟩ := dual_after_aug g.good _ ha
  let y : Set.range p := ⟨p τ,τ,rfl⟩
  refine ht.detect g e (a-b) (τ - s y) ?_ ?_
  all_goals
    rw [show (τ - s y).comp F.augment.rg =
      τ.comp F.augment.rg - (s y).comp F.augment.rg from rfl]
  · rw [Cx.Hom.sub_H, AddMonoidHom.sub_apply, hτ, map_sub, sub_eq_self, sub_eq_zero]
    exact congrFun hab y
  · rw [Choice.slant_sub]; exact sub_eq_zero.mpr (hs y).symm

end Leading
end Diag

/-! ## Open subsets and compact supports -/

variable {Z : Scheme.{0}}

lemma exists_free [EtIntegralBC.{0}]
    (z : Z ⟶ P) [IsClosedImmersion z] (j : U ⟶ P) [IsOpenImmersion j]
    (e : Set.range j = (Set.range z)ᶜ) (l : ℕ) :
    ∃ (F : CxSh.{_,0} (EtSite P)) (_ : Generator l (dom j) F 0),
      ∀ i : ℤ, Nonempty (F.Rsections.H i ≃+ (Cx.fiber (Et.pull (ZMod l) z)).H i) := by
  let A := Lambda l P
  let f := toClip z A
  let F := f.ker.cx
  let g := gen l P 0
  have inside (p : P.GeomPt) : Nonempty (dom j p) ↔ p.center ∉ Set.range z := by
    change Nonempty (p.Lift j) ↔ _
    rw [p.nonempty_lift_iff, e]
    rfl
  have all (p : P.GeomPt) (u : dom j p) (x : (A.stalk p).E 0) :
      (f.app p).f 0 x = 0 :=
    (EtIntegralBC.outside z _ ((inside p).mp ⟨u⟩) 0).elim ..
  let val (p) (u : dom j p) : (F.stalk p).E 0 :=
    ⟨(A.sectionEval (topD _) p ()).f _ g.x, all p u _⟩
  have sec : (dom j).sheets.Map (F.sheets 0) val := by
    intro W s hs
    apply (f.ker.ι.map _).reflect (fun p => f.ker.ι_injective p _)
    exact A.map_sectionEval g.x (Sheets.global_const _ () W)
  refine ⟨F, ⟨F.mkSection val sec, fun p => inferInstanceAs (Subsingleton (OverPoint.Lift p j)),
    ?_, ?_⟩, ?_⟩
  · intro p u
    obtain ⟨a,ha⟩ := g.basis p ()
    exact ⟨(AddEquiv.ofBijective _ ⟨f.ker.ι_injective p _, fun x => ⟨⟨x,all p u x⟩,rfl⟩⟩).trans a, ha⟩
  · intro p i off
    refine ⟨fun x y => f.ker.ι_injective p i ?_⟩
    by_cases eq : i = 0
    · have hp : p.center ∈ Set.range z := by
        by_contra he; exact off ⟨eq,(inside p).mpr he⟩
      apply (bijective_toClip z A p hp i).1
      exact (show (f.app p).f i x.val = 0 from x.2).trans
        (show (f.app p).f i y.val = 0 from y.2).symm
    · exact (g.zero p (fun h => eq h.1)).elim ..
  · intro i
    have s := (f.shortExact_ker (surjective_toClip z A)).rg
    obtain ⟨r, -, hr, qr⟩ := viaClip z g.good.bdd
      (Arrow.const (EtSite.map z) (.id _)) rfl (fun _ => Cx.Hom.qiso_id)
    have sq : (Et.pull (ZMod l) z).comp (.id _) = r.rg.comp f.rg :=
      by rw [Cx.Hom.comp_id, ← Hom.rg_arrow, ← Arrow.rg_comp]; exact congrArg Arrow.rg hr.symm
    exact ⟨AddEquiv.ofBijective _
      (((Cx.fiber.qiso_map sq Cx.Hom.qiso_id qr).comp s.qiso_toFiber) i)⟩

/-- Consequences of diagonal-class duality needed here.
`z` is complementary closed. -/
structure OpenResult (l : ℕ) (m : ℤ) (U : Scheme.{0}) (z : Z ⟶ P) : Prop where
  finite (i : ℤ) : Finite (cohom (ZMod l) U i)
  high {i : ℤ} (hi : m < i) : Subsingleton (cohom (ZMod l) U i)
  compact (i : ℤ) : Finite ((Cx.fiber (Et.pull (ZMod l) z)).H i)
  vanish (i : ℤ) (h : Subsingleton (cohom (ZMod l) U (m-i))) :
    Subsingleton ((Cx.fiber (Et.pull (ZMod l) z)).H i)

theorem Diag.Leading.openResult [Fact l.Prime]
    [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    [EtProperBaseChange.{0}] [EtProperBaseChange.{1}]
    [SiteTower.Continuity.{1,1,1,1,1}]
    {D : Diag l m P} {t : cohom (ZMod l) P m} (ht : D.Leading t)
    (z : Z ⟶ P) [IsClosedImmersion z] (j : U ⟶ P) [IsOpenImmersion j]
    (e : Set.range j = (Set.range z)ᶜ)
    [CompactSpace U] [QuasiSeparatedSpace U] :
    OpenResult l m U z := by
  obtain ⟨F,g,b⟩ := exists_free z j e l
  have f (i : ℤ) := ht.ordinary_finite j (g.shift (add_neg_cancel i))
  let c (i : ℤ) : h (topD _) (F.shift i) 0 ≃+ (Cx.fiber (Et.pull (ZMod l) z)).H i :=
    (hShift _ _ (zero_add i)).trans (b i).some

  let a (i : ℤ) : h (dom j) (Lambda l P) i ≃+ cohom (ZMod l) U i :=
    slice j _ i
  constructor
  · intro i; exact Finite.of_equiv _ (a i).toEquiv
  · intro i hi
    have := ht.ordinary_high (g.shift (add_neg_cancel i)) hi
    exact (a i).surjective.subsingleton
  · intro i
    have : Finite (h (topD _) (F.shift i) 0) :=
      ht.compact_finite (g.shift (neg_add_cancel i)) (by omega) (f (m-i))
    exact Finite.of_equiv _ (c i).toEquiv
  · intro i hv
    have : Subsingleton (h (topD _) (F.shift i) 0) :=
      ht.compact_zero (g.shift (neg_add_cancel i)) (by omega) (a (m-i)).injective.subsingleton
    exact (c i).surjective.subsingleton

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD
