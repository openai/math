module

public import OAI.NumberTheory.Langlands.LatticeModifications.TempoBand

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Square

/-!
# Repeating stops
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme

open Supply Travel

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {P P' : Type*}

/-- A replay seam transports records literally. -/
abbrev replay (r : V.Reindex U) (β : TempoBand U) (γ : TempoBand V)
    (a : S.Farm U P)
    (c : (S.pull r).Farm V P') (w : P → P' → Prop) :
    Seam (a.zone β) (c.zone γ) where
  f := r
  weld := w
  lifts _ m _ n := n = m.pull r

variable {β : TempoBand U} {γ : TempoBand V}
variable [Canvas P] [Canvas P'] [Preorder P] [Preorder P']
  {r : V.Reindex U} {a : S.Farm U P} {c : (S.pull r).Farm V P'} {w : P → P' → Prop}

lemma replay_fit (hl : (a.zone β).Valid) (hr : (c.zone γ).Valid)
    (conn : (replay r β γ a c w).Connected)
    (ok : ∀ {p p' e n}, (replay r β γ a c w).Match p p' → (c.zone γ).Layout e p' →
      ((a.patch p).pull r).OK e n → (c.patch p').OK e n) :
    (replay r β γ a c w).Fit where
  left := hl
  right := hr
  connected := conn
  has_lift {z p' t'} hz p t st := by
    obtain ⟨_, hu⟩ := hr.has_stop p.right t z.name
    have sy : z.card.Sync r ⟨t', shape p', z.name⟩ := ⟨st,p.shape,rfl⟩
    refine ⟨z.data.pull r,hz,⟨hu.toLayout,ok p hu.toLayout ?_⟩,p.weld,sy,rfl⟩
    exact (Patch.ok_reindex r (Deck.sync_singleton sy)).mp hz.works
  tile u v t l := by
    have lay := hr.pair_layout l
    refine ⟨_,⟨l,⟨lay,ok v.pal lay ?_⟩,?_,?_⟩,rfl⟩
    · exact (Patch.ok_reindex r (u.pair v hl hr t.toLink l)).mp t.station.works
    · have g := (agree_reindex r u.lift.sync).mp t.agree₁
      exact Eq.mp (congrArg (fun m => Agree _ m _) u.lifts.symm) g
    have g := (agree_reindex r v.lift.sync).mp t.agree₂
    exact Eq.mp (congrArg (fun m => Agree _ m _) v.lifts.symm) g

end OAI.NumberTheory.Langlands.LatticeModifications.Theme
