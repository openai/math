module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polarized
public import OAI.NumberTheory.Langlands.AG.API

/-!
# Literal base change of models along unramified layer maps
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Layer.Map

variable (f : P.Map O) (e : f.e = 1)
include e

lemma reindex_t : f.map ≫ O.t = P.t := by
  ext _ x
  erw [comp_app, f.t, e, R.ram_one]

lemma reindex_equivariant (T : Trait S) :
    (P.reframe T).Equivariant (O.reframe T) f.map := by
  have k {A} (x : P.space A) : O.t.app (f.map.app x) = P.t.app x :=
    congrArg (·.app x) (f.reindex_t e)
  refine ⟨f.le, fun x => congrArg T.input.app (k x), ?_⟩
  intro A a x h
  exact (f.lift ..).trans (O.lift_congr (congrArg T.input.app (k x).symm) rfl rfl)

end Layer.Map

namespace Model

lemma sp_app_injective (M : Model O T) {A} :
    Function.Injective (M.spIncl.app (A := A)) := by
  intro x y e
  refine Subtype.ext (Prod.ext e (Subtype.ext ?_))
  exact x.prop.symm.trans ((congrArg _ e).trans y.prop)

lemma equivariant_special {U : Trait S} {X : Model P U} {M : Model O T}
    {g} (eqv : X.act.Equivariant M.act g)
    {b} (e : b ≫ M.spIncl = X.spIncl ≫ g) :
    X.special.act.Equivariant M.special.act b := by
  have v : X.special.act.Equivariant M.act (b ≫ M.spIncl) :=
    e.symm ▸ X.equivariant_spIncl.trans eqv
  refine ⟨eqv.le, fun _ => rfl, ?_⟩
  intro A a x h
  apply M.sp_app_injective
  exact (v.action a x h).trans (M.equivariant_spIncl.act ..).symm

def toMap {U : Trait S} {X : Model P U} {M : Model O T}
    (f : P.Map O) (g) (h : g ≫ M.map = X.map ≫ f.map)
    (eqv : X.act.Equivariant M.act g) : X.Map M where
  layer := f
  map := g
  over := h
  special := {
    map := pb.lift (X.spIncl ≫ g) (X.special.map ≫ f.sp) (by
      rw [Category.assoc, h, ← Category.assoc,
        show X.spIncl ≫ X.map = X.special.map ≫ P.spIncl from X.pull_comm _]
      rfl)
    over := rfl
    equivariant := equivariant_special eqv rfl }
  comm := rfl

variable (M : Model O T) (f : P.Map O) (e : f.e = 1)

def reindex : Model P T := M.pull (f.reindex_equivariant e T)

def reindexMap : (M.reindex f e).Map M :=
  toMap f _ (M.pull_comm _) (M.pull_equivariant _)

lemma reindex_equivariant :
    (M.reindex f e).act.Equivariant M.act (M.reindexMap f e).map :=
  M.pull_equivariant _

lemma reindex_square :
    IsPullback (M.reindexMap f e).map (M.reindex f e).map M.map f.map :=
  pb.isPullback ..

lemma reindex_base : (M.reindexMap f e).map ≫ M.flexBase = (M.reindex f e).flexBase := by
  change _ ≫ M.map ≫ O.t = _
  rw [← Category.assoc, (M.reindex_square f e).w, Category.assoc, f.reindex_t e]
  rfl

lemma reindex_base_app {A} (x : (M.reindex f e).space A) :
    M.flexBase.app x.val.1 = (M.reindex f e).flexBase.app x :=
  congrArg (·.app x) (M.reindex_base f e)

variable {M}

lemma slack_congr_actor {m} (s : M.Slack N m) {A} {x : M.space A}
    {z a b h k} (e : a = b) : s.lift x z a h = s.lift x z b k := by
  cases e
  rfl

def Slack.reindex {m} (s : M.Slack N m) : (M.reindex f e).Slack N m where
  lift x z a h :=
    ⟨(s.lift x.val.1 z (Actor.lower f.le a) (by rw [M.reindex_base_app]; exact h.lower _),
      P.lift _ a x.val.2 h (T.allowed_nudge N m _ z)), by
      erw [s.over, f.lift]
      exact O.lift_congr (by rw [M.reindex_base_app]) rfl x.property⟩
  over _ _ _ _ := rfl
  natural φ x z a h := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine (s.natural ..).trans ?_
      exact slack_congr_actor s (Actor.lower_map ..).symm
    · refine (P.map_lift ..).trans (P.lift_congr ?_ rfl rfl)
      erw [T.map_nudge, (M.reindex f e).flexBase.naturality]
  specialize x z a h hx := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact s.specialize _ _ _ _ ((M.reindex_base_app f e x).trans hx)
    · apply P.lift_congr _ rfl rfl
      change _ = T.input.app ((M.reindex f e).flexBase.app x)
      rw [hx, T.nudge_at_zero, T.input_zero]

lemma Loose.reindex (h : M.Loose N) : (M.reindex f e).Loose N := by
  obtain ⟨m, ⟨s⟩⟩ := h
  exact ⟨m, ⟨s.reindex f e⟩⟩

lemma reindex_away :
    (M.reindex f e).param.Away M.param (M.reindexMap f e).map := by
  intro A x hx
  change IsUnit (core.proj R.p _ (M.flexBase.app x.val.1))
  rw [M.reindex_base_app]
  exact hx

variable [ChartedAPI R.k]

lemma Valid.reindex (h : M.Valid) (p : P.Valid)
    (o : IsOpenMap (ptMap (M.reindexMap f e).map)) :
    (M.reindex f e).Valid := by
  have g : ptMap f.map ⁻¹' O.generic = P.generic := by
    change (ptMap O.t ∘ ptMap f.map) ⁻¹' _ = _
    rw [← ptMap_comp', f.reindex_t e]
    rfl
  have sq := M.reindex_square f e
  refine ⟨p, h.charted.pullback p.charted h.layer.charted sq,
    h.proper.base sq, g ▸ h.iso.base sq, ?_⟩
  have gp : ptMap (M.reindexMap f e).map ⁻¹' M.generic =
      (M.reindex f e).generic := by
    change (ptMap M.map ∘ _) ⁻¹' O.generic =
      ptMap (M.reindex f e).map ⁻¹' P.generic
    rw [← ptMap_comp', sq.w, ptMap_comp', ← g]
    rfl
  exact gp ▸ h.dense.preimage o

lemma Polarized.reindex (h : M.Polarized) (p : P.Valid)
    (o : IsOpenMap (ptMap (M.reindexMap f e).map)) :
    (M.reindex f e).Polarized := by
  obtain ⟨L, a⟩ := h.ample
  exact ⟨h.toValid.reindex f e p o,
    L.pull (M.reindex_equivariant f e).map (reindex_away f e),
    a.base (M.reindex_square f e)⟩

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
