module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Dlog
public import OAI.NumberTheory.Transcendence.Geo.Log.Compact

/-!
# Commons of all logarithmic forms

A (naive algebraic) global form `ExtendsLog` if after any pullback
to a smooth, compactifiable scheme, it extends as a log form to that
compactification. Thus these forms are stable under arbitrary pullbacks.
In particular, dlog of a unit ExtendsLog.
-/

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

variable {K : Type} [Field K] {X Y : SchFT K} {i : ℤ}

namespace OAI.NumberTheory.Transcendence.SnPair

abbrev restrictΓ (S : SNC K) : (LogΓ K).obj (op S) ⟶ (NΓ K).obj (op S.U) :=
  (logsOpen DiffSpace.sections K).app (op S)

lemma linear_restrictΓ (S : SNC K) : S.restrictΓ.Linear K :=
  logsOpen_linear _ (op S)

lemma restrictΓ_map {S T : SNC K} (f : S ⟶ T) (x) :
    S.restrictΓ.f i (((LogΓ K).map f.op).f i x) =
      ((NΓ K).map f.U.op).f i (T.restrictΓ.f i x) :=
  ((logsOpen DiffSpace.sections K).naturality_apply f.op x).symm

end OAI.NumberTheory.Transcendence.SnPair

namespace AlgebraicGeometry.SFT

/-- Global algebraic forms, naive complex. -/
abbrev AlgForms (X : SchFT K) := (NΓ K).obj (op X)

/-- Extends to log forms on any good compactification after pullback. -/
def ExtendsLog (X : SchFT K) (x : X.AlgForms.E i) : Prop :=
  ∀ (S : SNC K) (f : S.U ⟶ X), ∃ y, S.restrictΓ.f i y = ((NΓ K).map f.op).f i x

variable {x y : X.AlgForms.E i}

lemma ExtendsLog.map (h : X.ExtendsLog x) (f : Y ⟶ X) :
    Y.ExtendsLog (((NΓ K).map f.op).f i x) := fun S g => by
  simpa using h S (g ≫ f)

lemma ExtendsLog.extend {S : SNC K} {x : S.U.AlgForms.E i} (h : S.U.ExtendsLog x) :
    ∃ y, S.restrictΓ.f i y = x := by
  simpa using h S (𝟙 _)

lemma extendsLog_zero (X : SchFT K) (i) : X.ExtendsLog (0 : X.AlgForms.E i) :=
  fun _ _ => ⟨0, by simp⟩

lemma ExtendsLog.add (hx : X.ExtendsLog x) (hy : X.ExtendsLog y) :
    X.ExtendsLog (x + y) := fun S f => by
  obtain ⟨a, ha⟩ := hx S f
  obtain ⟨b, hb⟩ := hy S f
  exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

lemma ExtendsLog.smul (hx : X.ExtendsLog x) (c : K) :
    X.ExtendsLog (c • x) := fun S f => by
  obtain ⟨a, ha⟩ := hx S f
  exact ⟨c • a, by rw [S.linear_restrictΓ.map_smul, ha, (Cx.ScalarF.linear f.op).map_smul]⟩

lemma ExtendsLog.neg (hx : X.ExtendsLog x) : X.ExtendsLog (-x) := by
  simpa using hx.smul (-1)

lemma ExtendsLog.sub (hx : X.ExtendsLog x) (hy : X.ExtendsLog y) :
    X.ExtendsLog (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma ExtendsLog.d (hx : X.ExtendsLog x) {j} (h : i+1 = j) :
    X.ExtendsLog (X.AlgForms.d h x) := fun S f => by
  obtain ⟨a, ha⟩ := hx S f
  exact ⟨(LogΓ K |>.obj (op S)).d h a, by rw [← Cx.Hom.comm, ha, Cx.Hom.comm]⟩

lemma extendsLog_dlog (X : SchFT K) (u : Γ(X.X, ⊤)ˣ) : X.ExtendsLog (X.dlog u) :=
  fun S f => by
    let v := Units.map f.hom.appTop.hom.toMonoidHom u
    obtain ⟨z, ⟨hz, he⟩, -⟩ := S.extend_unit S.logJ.hom rfl v
    rw [map_dlog]
    with_unfolding_all refine ⟨S.family.diff.gDlog₁ hz, ?_⟩
    with_unfolding_all exact (LogFam.Map.allows S.logJ).global_gDlog₁ hz (LogSch.gGlobal_gUnitRaw v) he

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Geo

/-- Subcomplex of global algebraic forms extending logarithmically,
cut at form degree p. -/
def commonSub (p : ℤ) (X : SchFT K) : X.AlgForms.Subcomplex where
  obj i :=
    { carrier := { x | X.ExtendsLog x ∧ (i < p → x = 0) }
      zero_mem' := ⟨X.extendsLog_zero _, fun _ => rfl⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, fun l => by rw [h.2 l, h'.2 l, add_zero]⟩
      neg_mem' := fun h => ⟨h.1.neg, fun l => by rw [h.2 l, neg_zero]⟩ }
  d_mem := fun g _ h => ⟨h.1.d g, fun l => by rw [h.2 (by omega), map_zero]⟩

lemma mem_commonSub (p : ℤ) (x : X.AlgForms.E i) :
    x ∈ commonSub p X i ↔ X.ExtendsLog x ∧ (i < p → x = 0) := Iff.rfl

/-- Common global algebraic forms, a presheaf. -/
@[implicit_reducible]
def commonΓ (K : Type) [Field K] (p : ℤ) : (SchFT K)ᵒᵖ ⥤ Cx where
  obj X := (commonSub p X.unop).cx
  map f := ((NΓ K).map f).restrict
    (fun i x h => ⟨h.1.map f.unop, fun l => by rw [h.2 l, map_zero]⟩)
  map_id _ := (commonSub _ _).ι_cancel (by simp; rfl)
  map_comp f g := (commonSub _ _).ι_cancel (by simp; rfl)

def commonIncl (K : Type) [Field K] (p : ℤ) : Cx.NatX (commonΓ K p) (NΓ K) where
  app X := (commonSub p X.unop).ι
  naturality _ := rfl

variable (p : ℤ)

lemma injective_commonIncl (X : (SchFT K)ᵒᵖ) (i : ℤ) :
    Injective (((commonIncl K p).app X).f i) :=
  (commonSub p X.unop).val_injective

lemma commonIncl_prop {X : (SchFT K)ᵒᵖ} (x) :
    let y := ((commonIncl K p).app X).f i x
    X.unop.ExtendsLog y ∧ (i < p → y = 0) := x.prop

lemma range_commonIncl {X : (SchFT K)ᵒᵖ} (y) :
    y ∈ Set.range (((commonIncl K p).app X).f i) ↔
      X.unop.ExtendsLog y ∧ (i < p → y = 0) :=
  ((commonSub p X.unop).mem_iff y).symm

lemma common_isGE (X : (SchFT K)ᵒᵖ) : ((commonΓ K p).obj X).IsGE p :=
  fun i l => ⟨fun x y => injective_commonIncl p X i (by
    rw [(commonIncl_prop p x).2 l, (commonIncl_prop p y).2 l])⟩

end OAI.NumberTheory.Transcendence.Geo
