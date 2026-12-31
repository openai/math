module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.AG.HeightModel

/-!
# Invariant vertical heights
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Model

/-- Height invariant along the lifted action (with margin). -/
def Slack.Keeps {M : Model O T} {m} (s : M.Slack N m)
    (h : VHeight M.param) : Prop :=
  ∀ (A : ValEnv R.k) (x : M.space A.R) e a ha hx hy,
    h A ⟨x,hx⟩ = h A ⟨s.lift x e a ha,hy⟩

end Model

namespace Layer

/-- Height invariant along the action with nudged tag parameters. -/
def Keeps (N : Precision S) (m : ℕ) (h : VHeight (O.param T)) : Prop :=
  ∀ (A : ValEnv R.k) (x : O.space A.R) e a ha hx hy,
    h A ⟨x,hx⟩ = h A ⟨O.lift _ a x ha (T.allowed_nudge N m _ e),hy⟩

end Layer

namespace Crewed

class SwayAPI (S : Shape R) : Prop where
  make {O : Layer S} {T : Trait S} {N : Precision S} {m} {M : Model O T}
    (ok : M.Nice) (s : M.Slack N m)
    {h : VHeight M.param} (v : h.Verdant) (k : s.Keeps h) :
    ∃ Y : Model O T, Y.Nice ∧ Y.Loose N ∧
      ∃ a : Y.Map M, a.layer = Layer.Map.refl O ∧
        Y.act.Equivariant M.act a.map ∧ h.IsModel a.map
  drops {O : Layer S} {T : Trait S} {N : Precision S} {m} {M : Model O T}
    (ok : M.Nice) (s : M.Slack N m) (d : VDiv M.param.bare) :
    ∃ h : VHeight (O.param T), Layer.Keeps N m h ∧
      h.over M.map = -VHeight.ofBare M.param d
  drops_model {O : Layer S} {T : Trait S} {N : Precision S} {m} {M : Model O T}
    (ok : M.Nice) (s : M.Slack N m) (L : VLine M.param.bare)
    (a : RelAmple M.map L.line.val) :
    ∃ h : VHeight (O.param T), Layer.Keeps N m h ∧
      h.over M.map = -VHeight.ofBare M.param L.div ∧ h.Verdant ∧ h.IsModel M.map
  keeps {O : Layer S} {T : Trait S} {N : Precision S} {m} {M : Model O T}
    (ok : M.Nice) (s : M.Slack N m) (d : VDiv M.param.bare) :
    s.Keeps (VHeight.ofBare M.param d)
  slack {O P : Layer S} {T : Trait S} {N : Precision S} {m}
    {X : Model O T} {Y : Model P T} (f : X.Map Y)
    (hx : X.Valid) (hy : Y.Valid) (eqn : f.layer.e = 1)
    (s : X.Slack N m) (t : Y.Slack N m)
    {A} (x : X.space A) (e a ha hb) :
    f.map.app (s.lift x e a ha) =
      t.lift (f.map.app x) e (Actor.lower f.layer.le a) hb

end Crewed

alias Model.Nice.make := Crewed.SwayAPI.make
alias Model.Nice.drops := Crewed.SwayAPI.drops
alias Model.Nice.drops_model := Crewed.SwayAPI.drops_model
alias Model.Nice.keeps := Crewed.SwayAPI.keeps
alias Model.Map.slack := Crewed.SwayAPI.slack

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
