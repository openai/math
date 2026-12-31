module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
public import OAI.NumberTheory.Langlands.CutObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomIndex
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Tactic.DeriveFintype

/-!
# Saturation for arrays (core definitions)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency.types false in
/-- A finite list of operations to preserve in playback. -/
inductive PlayOp where
  | inf
  | sup
  | prod
  | diag
  | rev
  | dom
  | ran
  | ker
  | mulVal
  | seq
  | image
  | add
  | tensor
  deriving DecidableEq, Fintype

def PlayOp.eval {S : PP Mat} (op : PlayOp) (x y : Cut S) : Cut S := match op with
  | .inf => x ⊓ y
  | .sup => x ⊔ y
  | .prod => x.prod y
  | .diag => x.diag
  | .rev => x.rev
  | .dom => x.dom
  | .ran => x.ran
  | .ker => x.ker
  | .mulVal => x.mulVal
  | .seq => x ≫ₖ y
  | .image => x.image y
  | .add => x + y
  | .tensor => x ⊗ᵤ y

/-- A playback is a *partial* interpretation of the ultralimit of the arrays
back into the original space, preserving rank limits and operations wherever defined. -/
structure Playback (S : Space) where
  Plays : (ZIdx → Cut S) → Cut S → Prop
  bot : Plays (fun _ => ⊥) ⊥
  op {f g x y} (o : PlayOp) : Plays f x → Plays g y →
    Plays (fun i => o.eval (f i) (g i)) (o.eval x y)
  rk {f x} : Plays f x → Tendsto (fun i => (f i).rk) thinU.f (𝓝 x.rk)

/-- Fixed finite coordinate frame. -/
def Framed {S : PP Mat} (f : ZIdx → Cut S) : Prop :=
  ∃ K : Finset Key, ∀ i, (f i).In K

/-- Countable-intersection filter for playback. Each framed input is
eventually played; we can request any countable list of additional properties
from the menu below. Gauge control is by cost *upper* bound only. -/
structure PlayFilter (S : Space) where
  f : Filter (Playback S)
  countable : CountableInterFilter f
  neBot : f.NeBot
  ev_const (x : Cut S) : ∀ᶠ p in f, p.Plays (fun _ => x) x
  ev_exists {a} : Framed a → ∀ᶠ p in f, ∃ x, p.Plays a x
  ev_supported {a s} : Framed a → Local s → (∀ i, Supports s (a i)) →
    ∀ᶠ p in f, ∃ x, p.Plays a x ∧ Supports s x
  ev_smul (g : Sym) {a} : Framed a →
    ∀ᶠ p in f, ∃ x, p.Plays a x ∧ p.Plays (fun i => g • a i) (g • x)

attribute [instance] PlayFilter.countable PlayFilter.neBot

def PlayFilter.Pays {S : Space} (F : PlayFilter S) (h : S.Gauge) : Prop :=
  ∀ ⦃a⦄, Framed a → ∀ᶠ p in F.f, ∃ x, p.Plays a x ∧
    h.cut x ≤ limUnder thinU.f fun i => h.cut (a i)

/-- Saturation of a space. -/
def Sat (S : Space) : Prop := Nonempty (PlayFilter S)

/-- Saturation of a space with gauge control. -/
def GaugeSat (S : Space) (H : Set S.Gauge) : Prop :=
  ∃ F : PlayFilter S, ∀ h ∈ H, F.Pays h

variable {S : Space}

def Sat.play (hs : Sat S) : PlayFilter S := Classical.choice hs

variable {H : Set S.Gauge}

def GaugeSat.play (hs : GaugeSat S H) : PlayFilter S :=
  Classical.choose hs

lemma GaugeSat.pays (hs : GaugeSat S H) {h : S.Gauge} (hh : h ∈ H) :
    hs.play.Pays h :=
  Classical.choose_spec hs h hh

lemma GaugeSat.sat (hs : GaugeSat S H) : Sat S := ⟨hs.play⟩

lemma GaugeSat.mono (hs : GaugeSat S H) {I} (hi : I ⊆ H) : GaugeSat S I :=
  ⟨hs.play, fun _ h => hs.pays (hi h)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
