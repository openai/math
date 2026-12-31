module

public import OAI.NumberTheory.Langlands.LatticeModifications.TempoBand

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Square

/-!
# Cable liftings along a shift

Over any compatible palette pairs, arbitrary stops can be lifted after
the shift and transfer along tiles can be achieved through prescribed lifts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift

open Supply Travel
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {S : Theme I} {T : Theme J} {b : U.Branch V} {x : Years K S} {y : Years K T}
  {k : Shift x b y}

variable [CableKit]

/-- Given arithmetic records on the left, can always lift. -/
lemma Stable.board {d : Deck U} {e : Deck V} {A : S.Patch} {B : T.Patch} {m : S.Records}
    (h : k.Stable) (sy : d.Sync b.base e) (pass : k.cable.Passage b d A B) (ok : A.OK d m) :
    ∃ n, B.OK e n ∧ k.Links m n := by
  obtain ⟨n, o, g⟩ := (CableKit.law _ _ _ _ _ _ _ h.works sy pass ok).exists_lift
  exact ⟨n, o, (links_iff sy ok.tray o.tray).mpr g⟩

variable {P P' : Type*}

/-- Using a shift for any pair of farms. -/
abbrev seam (k : Shift x b y) (β : TempoBand U) (γ : TempoBand V)
    (a : S.Farm U P) (c : T.Farm V P') (w : P → P' → Prop) :
    Seam (a.zone β) (c.zone γ) where
  f := b.reindex
  weld := w
  lifts _ m _ n := k.Links m n

variable {β : TempoBand U} {γ : TempoBand V}
variable [Canvas P] [Canvas P'] [Preorder P] [Preorder P']
  {a : S.Farm U P} {c : T.Farm V P'} {w : P → P' → Prop}

omit [CableKit] in
private lemma peg {z : Stop U P S.Records} {z' : Stop V P' T.Records}
    (h : (k.seam β γ a c w).Span z z') {m} (e : Theme.Agree {z.card} z.data m) :
    k.cable.Peg b m z.card z'.card z'.data :=
  ⟨h.card, k.cable.goes_congr_left e
    ((links_iff h.lift.sync h.left.works.tray h.right.works.tray).mp h.lifts), h.right.works.on⟩

lemma fit (hl : (a.zone β).Valid) (hr : (c.zone γ).Valid)
    (conn : (k.seam β γ a c w).Connected) (h : k.Stable)
    (pass : ∀ {p p' d}, (k.seam β γ a c w).Match p p' → (a.zone β).Layout d p →
      k.cable.Passage b d (a.patch p) (c.patch p')) :
    (k.seam β γ a c w).Fit where
  left := hl
  right := hr
  connected := conn
  has_lift {z p' t'} hz p t st := by
    obtain ⟨_, hu⟩ := hr.has_stop p.right t z.name
    have sy : z.card.Sync b.base ⟨t', shape p', z.name⟩ := ⟨st,p.shape,rfl⟩
    obtain ⟨n, ok, g⟩ := h.board (Deck.sync_singleton sy) (pass p hz.toLayout) hz.works
    exact ⟨n,hz,⟨hu.toLayout,ok⟩,p.weld,sy,g⟩
  tile u v t r := by
    have sy := u.pair v hl hr t.toLink r
    obtain ⟨n, ok, g, i, j⟩ := (CableKit.law _ _ _ _ _ _ _ h.works sy
      (pass v.pal t.station.toLayout) t.station.works).pair _ _
        (by simp) (by simp) (by simp) (by simp) t.toLink.card_ne
        (peg u t.agree₁) (peg v t.agree₂)
    exact ⟨n,⟨r,⟨hr.pair_layout r,ok⟩,i,j⟩,(links_iff sy t.station.works.tray ok.tray).mpr g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
