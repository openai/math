module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Extends
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug

/-! # Common forms and logarithmic global sections on good compactifications -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor SnPair.baseChangeFunctor SnPair.openF SnPair.barF
attribute [local instance] Cx.ScalarF.comp'

namespace OAI.NumberTheory.Transcendence.Geo

/-- Assembly node: log forms inject into forms on the open. -/
class LogGammaInj : Prop where
  inj {K : Type} [Field K] (S : SNC K) (i) :
    Injective (S.restrictΓ.f i)

open DiffSpace

abbrev LogΓF (K : Type) [Field K] (p : ℤ) := logs (sectionsF p) K

abbrev LogΓFinc (K : Type) [Field K] (p : ℤ) : Cx.NatX (LogΓF K p) (LogΓ K) :=
  logsMap (incΓF p) K

abbrev LogΓFinto (K : Type) [Field K] (p : ℤ) : Cx.NatX (LogΓF K p) (LogF K p) :=
  logsMap (intoF p) K

variable {K : Type} [Field K] (p : ℤ)

lemma LogΓF_incl :
    (Loginc K p).comp (LogΓFinto K p) = (Loginto K).comp (LogΓFinc K p) :=
  congrArg (fun w => logsMap w K) (incF_intoF p)

lemma LogΓF_isGE (S : (SNC K)ᵒᵖ) : ((LogΓF K p).obj S).IsGE p :=
  sectionsF_isGE S.unop.family.space p

lemma LogΓFinc_inj (S : (SNC K)ᵒᵖ) (i : ℤ) :
    Injective (((LogΓFinc K p).app S).f i) :=
  incΓF_injective S.unop.family.space p i

lemma LogΓFinc_surj (S : (SNC K)ᵒᵖ) {i} (l : p ≤ i) :
    Surjective (((LogΓFinc K p).app S).f i) :=
  (incΓF_bijective S.unop.family.space l).2

private lemma low_aux (A : DiffSpace) : ((intoF p).obj A).QisoLE p := by
  with_unfolding_all
    exact ((deRham.data.obj A).cut p).cx.intoCochains_qisoLE
      CxSh.cut.isGE (Sh.const _ Unit)

lemma LogΓFinto_low (S : (SNC K)ᵒᵖ) : ((LogΓFinto K p).app S).QisoLE p :=
  low_aux p S.unop.family.space

private lemma liftNat {C : Type*} [Category* C] {P Q R : C ⥤ Cx}
    (f : Cx.NatX P R) (g : Cx.NatX Q R)
    (hinj : ∀ S i, Injective ((g.app S).f i))
    (hr : ∀ S i x, ∃ y, (g.app S).f i y = (f.app S).f i x) :
    ∃ a : Cx.NatX P Q, g.comp a = f := by
  choose u hu using hr
  let v S i : (P.obj S).E i →+ (Q.obj S).E i := {
    toFun := u S i
    map_zero' := hinj S i (by rw [hu, map_zero, map_zero])
    map_add' := fun _ _ => hinj S i (by rw [hu, map_add, map_add, hu, hu])
  }
  have hv S i x : (g.app S).f i (v S i x) = (f.app S).f i x := hu S i x
  let w S : Cx.Hom (P.obj S) (Q.obj S) := {
    f := v S
    comm := fun _ _ => hinj S _ (by rw [← Cx.Hom.comm, hv, Cx.Hom.comm, hv])
  }
  have hw S i x : (g.app S).f i ((w S).f i x) = (f.app S).f i x := hv S i x
  let z : Cx.NatX P Q := {
    app := w
    naturality := fun {S T} a => by
      ext i x
      apply hinj T i
      change (g.app T).f i ((Q.map a).f i ((w S).f i x)) =
        (g.app T).f i ((w T).f i ((P.map a).f i x))
      rw [← g.naturality_apply, hw, f.naturality_apply, hw]
  }
  exact ⟨z, by ext S i x; exact hw S i x⟩

variable (K) [LogGammaInj]

local notation "oF" => Functor.op (SnPair.openF (Sp K))

lemma commonLift_exists :
    ∃ a, ((logsOpen sections K).comp (LogΓFinc K p)).comp a =
      (commonIncl K p).whisker oF := by
  refine liftNat _ _ (fun S i _ _ h => LogΓFinc_inj p S i (LogGammaInj.inj S.unop i h)) ?_
  rintro ⟨S⟩ i x
  obtain ⟨h, h'⟩ := commonIncl_prop p (X := op S.U) x
  rcases lt_or_ge i p with l|l
  · exact ⟨0, (map_zero _).trans (h' l).symm⟩
  obtain ⟨y, hy⟩ := h.extend
  obtain ⟨z, rfl⟩ := LogΓFinc_surj p (op S) l y
  exact ⟨z, hy⟩

/-- Lifting common forms to global log forms. -/
def commonLift : Cx.NatX (oF ⋙ commonΓ K p) (LogΓF K p) :=
  (commonLift_exists K p).choose

lemma commonLift_spec :
    ((logsOpen sections K).comp (LogΓFinc K p)).comp (commonLift K p) =
      (commonIncl K p).whisker oF :=
  (commonLift_exists K p).choose_spec

attribute [local irreducible] commonLift
variable {K}

lemma commonLift_f (S : SNC K) {i} (x) :
    S.restrictΓ.f i (((LogΓFinc K p).app (op S)).f i
      (((commonLift K p).app (op S)).f i x)) =
      ((commonIncl K p).app (op S.U)).f i x :=
  congrArg (fun g => (g.app (op S)).f i x) (commonLift_spec K p)

lemma commonLift_bij (S : SNC K) (i)
    (he : ∀ y, S.U.ExtendsLog (S.restrictΓ.f i y)) :
    Bijective (((commonLift K p).app (op S)).f i) := by
  constructor
  · intro x y h
    apply injective_commonIncl p (op S.U) i
    rw [← commonLift_f, ← commonLift_f, h]
  intro y
  have hr := (range_commonIncl p (X := op S.U)
    (S.restrictΓ.f i (((LogΓFinc K p).app (op S)).f i y))).mpr ⟨he _, fun l => by
      rw [(LogΓF_isGE p (op S) i l).allEq y 0, map_zero, map_zero]⟩
  obtain ⟨x, hx⟩ := hr
  exact ⟨x, LogΓFinc_inj p (op S) i (LogGammaInj.inj S i ((commonLift_f p S x).trans hx))⟩

end OAI.NumberTheory.Transcendence.Geo
