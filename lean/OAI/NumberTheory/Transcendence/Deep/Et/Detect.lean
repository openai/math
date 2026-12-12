module

public import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk

/-! # Detecting on one geometric point per center

Term and cohomology tests on stalks need only one point per center.
In particular, surjective pullback detects quasi-isomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Function

variable {S : Site} {T : Site} {X Y : Scheme.{0}} {x y : X.GeomPt}

lemma IsStrictCenter.etCenter (hx : IsStrictCenter x.center) :
    (EtSite X).IsCenter x :=
  fun _ => (EtSite.eval_bijective_of_strict _ hx).2

def Site.Gen.ofCenter (e : x.center = y.center) : (EtSite X).Gen x y :=
  ((nonempty_et _ _).mpr (by rw [e])).some

namespace Site.Gen

lemma isIso_ofCenter (e : x.center = y.center) : (ofCenter e).IsIso :=
  (isIso_iff_center _).mpr e

variable {p q : S.pt} {g : S.Gen p q}

lemma IsIso.actCx_bijective (hg : g.IsIso) (A : CxSh S) (i) :
    Bijective ((g.actCx A).f i) :=
  hg.act_bijective (A.sheets i)

lemma IsIso.actCx_qiso (hg : g.IsIso) (A : CxSh S) : (g.actCx A).Qiso :=
  Cx.Hom.qiso_of_bijective _ (hg.actCx_bijective A)

end Site.Gen

/-- Invariants of two maps related by vertical bijections. -/
structure SameTest {α β γ δ : Type*} (f : α → β) (g : γ → δ) : Prop where
  injective : Function.Injective f ↔ Function.Injective g
  surjective : Function.Surjective f ↔ Function.Surjective g

namespace SameTest

variable {α β γ δ : Type*} {f : α → β} {g : γ → δ}

lemma bijective (h : SameTest f g) : Bijective f ↔ Bijective g :=
  and_congr h.injective h.surjective

lemma of_square {s : α → γ} {t : β → δ}
    (hs : Bijective s) (ht : Bijective t) (e : t ∘ f = g ∘ s) :
    SameTest f g where
  injective := by
    rw [← ht.1.of_comp_iff f, e]
    exact Function.Injective.of_comp_iff' _ hs
  surjective := by
    rw [← Function.Surjective.of_comp_iff' ht f, e]
    exact hs.2.of_comp_iff _

end SameTest

namespace CxSh.Arrow

section Gen

variable {p q : S.pt} {g : S.Gen p q} {A : CxSh T} {B : CxSh S}

lemma test_gen (u : A.Arrow B) (hg : g.IsIso) (i) :
    SameTest ((u.app p).f i) ((u.app q).f i) :=
  .of_square ((hg.push _).actCx_bijective A i) (hg.actCx_bijective B i)
    (funext fun a => Cx.Hom.congr_f (g.actCx_arrow u) a)

lemma test_genH (u : A.Arrow B) (hg : g.IsIso) (i) :
    SameTest ((u.app p).H i) ((u.app q).H i) := by
  refine .of_square ((hg.push _).actCx_qiso A i) (hg.actCx_qiso B i) ?_
  funext a
  simpa using Cx.Hom.congr_H (g.actCx_arrow u) a

end Gen

variable {A : CxSh T} {B : CxSh (EtSite X)} (u : A.Arrow B)

lemma test_center (e : x.center = y.center) (i) :
    SameTest ((u.app x).f i) ((u.app y).f i) :=
  u.test_gen (Site.Gen.isIso_ofCenter e) i

lemma test_centerH (e : x.center = y.center) (i) :
    SameTest ((u.app x).H i) ((u.app y).H i) :=
  u.test_genH (Site.Gen.isIso_ofCenter e) i

lemma qiso_app_center (e : x.center = y.center) :
    (u.app x).Qiso ↔ (u.app y).Qiso :=
  forall_congr' fun i => (u.test_centerH e i).bijective

lemma qiso_of_center
    (h : ∀ a : X, ∃ x : X.GeomPt, x.center = a ∧ (u.app x).Qiso) : u.Qiso := by
  intro x
  obtain ⟨_, e, h⟩ := h x.center
  exact (u.qiso_app_center e).mp h

lemma qiso_of_algClosed
    (h : ∀ x : X.GeomPt, IsAlgClosed x.Ω → (u.app x).Qiso) : u.Qiso :=
  u.qiso_of_center fun a =>
    ⟨.ofPoint a, OverPoint.center_ofPoint _, h _ inferInstance⟩

lemma qiso_of_surjective (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    (h : ∀ p : Y.GeomPt, (u.app (p.push f)).Qiso) : u.Qiso := by
  refine u.qiso_of_center fun a => ?_
  obtain ⟨b,rfl⟩ := f.surjective a
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective b
  exact ⟨p.push f,rfl,h _⟩

end CxSh.Arrow

namespace CxSh.Hom

variable {A : CxSh (EtSite X)} {B : CxSh (EtSite X)} (u : A.Hom B)

lemma test_center (e : x.center = y.center) (i) :
    SameTest ((u.app x).f i) ((u.app y).f i) :=
  u.arrow.test_center e i

lemma test_centerH (e : x.center = y.center) (i) :
    SameTest ((u.app x).H i) ((u.app y).H i) :=
  u.arrow.test_centerH e i

lemma qiso_of_center
    (h : ∀ a : X, ∃ x : X.GeomPt, x.center = a ∧ (u.app x).Qiso) : u.Qiso :=
  u.arrow.qiso_of_center h

lemma qiso_of_algClosed
    (h : ∀ x : X.GeomPt, IsAlgClosed x.Ω → (u.app x).Qiso) : u.Qiso :=
  u.arrow.qiso_of_algClosed h

lemma qiso_of_pull_et (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    (h : ((EtSite.map f).pullCxHom u).Qiso) : u.Qiso :=
  u.arrow.qiso_of_surjective f h

end CxSh.Hom

namespace EtSite

variable {A : CxSh (EtSite X)} {B : CxSh (EtSite Y)}
variable (f : Y ⟶ X) (u : A.Arrow B) (h : u.base = map f)

lemma injective_adjoint [AlgebraicGeometry.Surjective f]
    (x : X.GeomPt) (i) (hu : ∀ p, Function.Injective ((u.app p).f i)) :
    Function.Injective ((((map f).adjoint u h).app x).f i) := by
  obtain ⟨b,e⟩ := f.surjective x.center
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective b
  change (p.push f).center = _ at e
  apply (((map f).adjoint u h).test_center e i).injective.mp
  rw [← (map f).counit_adjoint u h] at hu
  exact fun _ _ k => hu p (congrArg (((map f).counitCx B).app p |>.f i) k)

lemma injective_Radjoint [AlgebraicGeometry.Surjective f]
    (haug : B.augment.Qiso)
    (x : X.GeomPt) (i) (hu : ∀ p, Function.Injective ((u.app p).H i)) :
    Function.Injective ((((map f).Radjoint u h).app x).H i) := by
  obtain ⟨b,e⟩ := f.surjective x.center
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective b
  change (p.push f).center = _ at e
  apply (((map f).Radjoint u h).test_centerH e i).injective.mp
  have k : Function.Injective ((((map f).Rcounit B).comp
      ((map f).Radjoint u h).arrow).app p |>.H i) := by
    rw [(map f).Rcounit_Radjoint]
    change Function.Injective (((B.augment.app p).comp (u.app p)).H i)
    rw [Cx.Hom.comp_H]
    exact (haug p i).1.comp (hu p)
  change Function.Injective (((((map f).Rcounit B).app p).comp
    (((map f).Radjoint u h).app (p.push f))).H i) at k
  rw [Cx.Hom.comp_H] at k
  exact fun _ _ w => k (congrArg (((map f).Rcounit B).app p |>.H i) w)

end EtSite
end OAI.NumberTheory.Transcendence
