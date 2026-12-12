module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CMoves
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CExtension
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Deep.Absolute.Center
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Extension to integral models

* Extend a prescription on generic points using the Galois and valuative tests.
* Propagate transitivity of deck transformations to all fibers.
* Finiteness and surjectivity via composition.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

namespace IntegralMove

variable {m n : Lvl}

lemma max_iff (x : X m) :
    IsMax x ↔ jm m x = genericPoint POne := by
  rw [← Order.coheight_eq_zero, ← coheight_map (jm m), POne.coheight_zero]

lemma max_deck (e : m ≤ n) (d) (x : X n) :
    IsMax (deck e d x) ↔ IsMax x := by
  rw [max_iff,max_iff,← Scheme.Hom.comp_apply,deck_jm]

lemma good (m : Lvl) : Extension.Good (X m) ℂ := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a,ha⟩ : ∃ a : ℂ, Transcendental ℤ a := by
    by_contra h
    exact Set.not_countable_univ ((Algebraic.countable ℤ ℂ).mono (fun a _ =>
      not_not.mp fun ha => h ⟨a,ha⟩))
  refine ⟨fun _ => inferInstance, fun _ => inferInstance, fun x => ?_⟩
  let supp (p : (jm m).fiberPt (POne.fin a)) := p.val.support
  have eq (p) : jm m (supp p) = genericPoint POne := by
    unfold supp
    rw [← Scheme.pt.support_pt,p.property]
    exact (POne.fin_generic a).mpr ha
  have fin : (Set.range supp).Finite := ((jm m).finite_preimage_singleton _).subset
    (Set.range_subset_iff.mpr eq)
  have hx : x ∈ closure (Set.range supp) := dense_gen (jm m) ha x
  rw [← Set.biUnion_of_singleton (Set.range supp),fin.closure_biUnion] at hx
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨p.val,(max_iff _).mpr (eq p), specializes_iff_mem_closure.mpr hp⟩

private lemma val_mem (V : ValuationSubring ℂ) (x : (X m).pt V) (a : ℂ)
    (h : (jm m).pt (x.map (algebraMap V ℂ)) = POne.fin a) :
    x.support ∈ Y m ↔ a ∈ V := by
  change jm m x.support ∈ POne.aff ↔ _
  rw [← Scheme.pt.support_pt, POne.support_mem]
  rw [Scheme.pt.pt_map] at h
  constructor
  · rintro ⟨t,ht⟩
    rw [ht,POne.fin_map,POne.fin_inj] at h
    exact h ▸ t.property
  intro ha
  refine ⟨⟨a,ha⟩, Extension.map_injective (algebraMap V ℂ) Subtype.val_injective ?_⟩
  exact h.trans (POne.fin_map (⟨a,ha⟩ : V) (algebraMap V ℂ)).symm

private lemma exists_lift (V : ValuationSubring ℂ) (x : (X m).pt ℂ) :
    ∃ y : (X m).pt V, y.map (algebraMap V ℂ) = x :=
  let ⟨y,h,_⟩ := RegularCenter.lift_pt_of_proper (A₀ := V) (toZ _)
    ⟨toZ _⟩ x (Scheme.pt.ext (Subsingleton.elim ..))
  ⟨y,h⟩

open Extension

private lemma cusp_chart (m : Lvl) :
    ∃ U : (X m).Opens, IsAffineOpen U ∧ ∀ x, x ∉ Y m → x ∈ U := by
  refine ⟨_, (ProjectiveLine.isAffineOpen_chart _ 1).preimage (jm m), fun x h => ?_⟩
  have hx : jm m x ∈ (⊤ : POne.Opens) := trivial
  rw [← ProjectiveLine.iSup_chart] at hx
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  fin_cases i
  · exact (h hi).elim
  · exact hi

theorem extend (R : (X n).pt ℂ → (X m).pt ℂ → Prop)
    (ex : ∀ x, IsMax x.support → ∃! y, R x y)
    (gal : ∀ σ : ℂ ≃+* ℂ, ∀ x y, R x y → R (x.map σ) (y.map σ))
    (val : ∀ x y, R x y →
      ∃ a b : ℂ, (jm n).pt x = POne.fin a ∧ (jm m).pt y = POne.fin b ∧
        ∀ V : ValuationSubring ℂ, a ∈ V ↔ b ∈ V) :
    ∃ f : X n ⟶ X m, f ⁻¹ᵁ Y m = Y n ∧
      ∀ x y, IsMax x.support → R x y → f.pt x = y := by
  choose F hF using fun x : Generic (X n) ℂ => (ex x.val x.property).exists
  have test (V : ValuationSubring ℂ) (x : (X n).pt V) (y : (X m).pt V)
      (hxy : R (x.map (algebraMap V ℂ)) (y.map (algebraMap V ℂ))) :
      y.support ∈ Y m ↔ x.support ∈ Y n := by
    obtain ⟨a,b,hx,hy,e⟩ := val _ _ hxy
    rw [val_mem V x a hx, val_mem V y b hy, e V]
  obtain ⟨f,hf⟩ := (good n).extend F
    (fun σ p q e => (ex q.val q.property).unique
      (e ▸ gal σ _ _ (hF p)) (hF q))
    (by
      intro x
      obtain ⟨U,ha,hu⟩ : ∃ U : (X m).Opens, IsAffineOpen U ∧
          ∀ y, (y ∈ Y m ↔ x ∈ Y n) → y ∈ U := by
        by_cases hx : x ∈ Y n
        · exact ⟨Y m,isAffineOpen_Y _, fun _ e => e.mpr hx⟩
        · obtain ⟨U,ha,hu⟩ := cusp_chart m
          exact ⟨U,ha, fun _ e => hu _ (e.not.mpr hx)⟩
      refine ⟨U,ha, fun V p z e e' => ?_⟩
      obtain ⟨y,hy⟩ := exists_lift V (F p)
      subst x
      exact ⟨y,hy,hu _ (test V z y (by rw [e,hy]; exact hF p))⟩)
  have hf' (x : (X n).pt ℂ) (hx : IsMax x.support) : R x (f.pt x) :=
    (hf ⟨x,hx⟩).symm ▸ hF ⟨x,hx⟩
  refine ⟨f,?_,fun x y hx => (ex x hx).unique (hf' x hx)⟩
  ext x
  obtain ⟨V,z,hz,rfl⟩ := (good n).exists_test x
  exact test V z (f.pt z) (by rw [← Scheme.pt.pt_map]; exact hf' _ hz)

/-! ## Transitivity -/

variable {k : Type} [Field k] (e : m ≤ n)

private lemma change_full {α : Mark m k} (ha : α.Full) {g : GLMark m} (eq : α.change g = α) :
    g = 1 := by
  have h (x : Vec m) : g.val.mulVec x = x := by
    apply ha.injective
    exact EC.Pt.ext (congrArg (fun β : Mark m k => (β.mark x).val) eq)
  exact Units.ext (Matrix.ext_of_mulVec_single fun i => by simp only [h,Units.val_one,Matrix.one_mulVec])

lemma deck_trans_models [CharZero k] {x y : (X n).pt k} {α β}
    (hx : Models x α) (hy : Models y β) (h : (fallback e).pt x = (fallback e).pt y) :
    ∃ g : GLMark n, GLMark.red e g = 1 ∧ (deck le_rfl g).pt x = y := by
  have hx' := hx.restrict e (m.good_rat k)
  obtain ⟨j⟩ := ((hy.restrict e (m.good_rat k)).eq_iff hx').mp h.symm
  obtain ⟨g,hg⟩ := hx.onto.exists_change ((β.isoTransport j.iso).onto hy.onto) rfl
  refine ⟨g,change_full hx'.full_rat ?_, ?_⟩
  · exact (α.restrict_change g _).symm.trans ((congrArg (Mark.restrict · e) hg).trans j.transport)
  · exact (hx.change g).unique (by rw [hg]; exact hy.transport j.iso)

lemma deck_trans {x y : (X n).pt k}
    (h : (fallback e).pt x = (fallback e).pt y) :
    ∃ g : GLMark n, GLMark.red e g = 1 ∧ (deck le_rfl g).pt x = y := by
  obtain ⟨g,hg⟩ := Extension.transitive (fallback e) (good m) (good n)
    (fun z hz => (max_deck ..).mpr hz) (fun g : (GLMark.red e).ker => deck le_rfl g)
    (fun g => by rw [fallback,deck_comp,(GLMark.red e).mem_ker.mp g.property,one_mul])
    (fun g g' => by rw [deck_comp,GLMark.red_refl]; rfl) (deck_self n)
    (by
      intro a b eq hm
      obtain ⟨_,α,ha⟩ := Models.of_generic (x := a) ((max_deck ..).mp hm)
      rw [eq] at hm
      obtain ⟨_,β,hb⟩ := Models.of_generic (x := b) ((max_deck ..).mp hm)
      obtain ⟨g,hg,hg'⟩ := deck_trans_models e ha hb eq
      exact ⟨⟨g,hg⟩,hg'⟩)
    x y h
  exact ⟨g.val,g.property,hg⟩

lemma red_red (u : GLAd.K) :
    GLMark.red e (GLAd.red n u) = GLAd.red m u := by
  ext
  rw [GLMark.red_val,GLAd.red_apply,GLAd.red_apply]
  exact ZHat.cast_mod e _

open MoveSpec

/-- Reduced list of properties to verify on constructed moves. -/
structure Core (F : Family) : Prop where
  preimage {m n : Lvl} {g} (hg : Dom m n g) : F.move hg ⁻¹ᵁ Y m = Y n
  comp {l m n : Lvl} {g h} (hg : Dom m n g) (hh : Dom l m h) :
    F.move hg ≫ F.move hh = F.move (hg.mul hh)
  rational (m : Lvl) (c) : F.move (Dom.of_central m c) = 𝟙 _
  of_mem {m n : Lvl} (e : m ≤ n) (k : GLAd.K) :
    F.move (Dom.of_mem e k.property) = deck e (GLAd.red m k)
  volume_comp {m n : Lvl} {g} (hg : Dom m n g) :
    F.move hg ≫ volume m = volume n ≫ Vol.power hg.le (angle m g)

variable {F : Family} (H : Core F)
include H

lemma Core.one : F.move (Dom.one e) = fallback e := by
  simpa using H.of_mem e 1

lemma Core.trivial {g} (hg : Dom m m g) (hk : g ∈ K m) :
    F.move hg = 𝟙 _ := by
  exact (H.of_mem le_rfl ⟨g,K_le m hk⟩).trans
    (by rw [(GLAd.mem_Kp_red ..).mp hk,deck_self])
variable {g : GLAd}

private lemma Core.step (hg : Dom m n g) {p} (hi : Dom n p g⁻¹) :
    F.move hi ≫ F.move hg = fallback (hg.le.trans hi.le) := by
  rw [H.comp, ← H.one]
  simp

lemma Core.surjective (hg : Dom m n g) : Surjective (F.move hg) := by
  obtain ⟨p,hi⟩ := (eventually_dom n g⁻¹).exists
  have : Surjective (F.move hi ≫ F.move hg) := by rw [H.step]; infer_instance
  exact .of_comp (F.move hi) _

lemma Core.finite (hg : Dom m n g) : IsFinite (F.move hg) := by
  have : IsProper (F.move hg ≫ toZ _) := by rw [comp_toZ]; infer_instance
  have := IsProper.of_comp (F.move hg) (toZ _)
  obtain ⟨p,hi⟩ := (eventually_dom n g⁻¹).exists
  have := H.surjective hi
  have : IsFinite (F.move hi ≫ F.move hg) := by rw [H.step]; infer_instance
  have : LocallyQuasiFinite (F.move hg) := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    apply (((F.move hi ≫ F.move hg).finite_preimage_singleton y).image (F.move hi)).subset
    intro x hx
    obtain ⟨z,rfl⟩ := (F.move hi).surjective x
    exact ⟨z,hx,rfl⟩
  exact .of_isProper_of_locallyQuasiFinite _

lemma Core.laws : Laws F where
  finite := H.finite
  surjective := H.surjective
  preimage := H.preimage
  volume_comp := H.volume_comp
  one := H.one
  comp := H.comp
  rational := H.rational
  trivial := H.trivial

lemma Core.full (hm : MarkLaw F) : Full F where
  toMarkLaw := hm
  of_mem := H.of_mem
  transitive := by
    intro k _ m n e x y eq
    obtain ⟨g,hg,hg'⟩ := deck_trans e eq
    obtain ⟨u,rfl⟩ := GLAd.surjective_red n g
    rw [red_red e,← GLAd.mem_Kp_red] at hg
    refine ⟨⟨u.val,hg⟩,?_⟩
    rwa [← H.of_mem le_rfl u] at hg'

end IntegralMove

end OAI.NumberTheory.Transcendence.Modularity.LLC
