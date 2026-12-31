module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar.Backlight
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Mask
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Billing

/-! # Lantern light settings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}

set_option backward.isDefEq.respectTransparency.types false in
/-- Light detection thresholds on the face. -/
structure Wick (l : Lantern H) where
  mask : Mask l.face.x (ptMap Y.spIncl '' s₀.set)
  bright : ℝ
  dim : ℝ

namespace Wick

variable (k : Wick l)

/-- Tube for clearance at the lantern. -/
def aura : Set (Y.space F.ring) := k.mask.zone k.dim

structure Lit (P : Y.Spar) (Z : Set (Y.space F.ring)) : Prop where
  spark : 0 < k.bright
  shines : k.bright ≤ k.dim
  clings : Y.Clings (k.aura (F := F)) s₀
  bright x : l.face.point x ∈ Z → k.mask.Light k.bright x
  fades {x y : l.face.A ⟶ F.ring} {a} : P.Connects (l.face.point y) (l.face.point x) a →
    k.mask.Light k.bright x → k.mask.Light k.dim y

end Wick


/-- Data at one scale. -/
structure Foil (l : Lantern H) (F : FieldOver R.toGround) extends Wick l,
    Bulb.Relay.Coat (d := d) (ι := S.Wing O.level) F where
  t : unitBall F.K
  scale : ℝ

namespace Foil

variable (c : Foil l F)

abbrev Open (x) := l.relay.OpenWith c.toCoat c.t x
abbrev Retains (x) := l.relay.Retains c.toCoat x

structure Shines : Prop extends l.relay.Coated c.toCoat c.t c.scale where
  pos : 0 < -Real.log ‖c.t‖
  scale_pos : 0 < c.scale
  bright (x) : c.Open x → c.Retains x → c.mask.Light c.bright x
  dim (x) : c.Open x → c.mask.Light c.dim x → c.Retains x

end Foil

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
