module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Shell
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Independent
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Quiver

/-! # Shell production ABI: retention -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory Filter Topology
open scoped Ultra

namespace Bulb.Relay

variable {G : Ground} {F : FieldOver G} {ι : Type} {d : ℕ}
    {D : Raw G ι (Fin d)} (P : Relay D)

/-- Dressing a germ on one scale. -/
structure Coat (F : FieldOver G) where
  wing : ι → unitBall F.K
  deck : Shell d F.K

/-- The node induced by a chart lift. -/
def sprig (x : D.R ⟶ F.ring) : Node d F.K where
  y i := (x (P.S i) : unitBall F.K)
  t := (x P.h : unitBall F.K)

def OpenWith (c : Coat (d:=d) (ι:=ι) F)
    (t : unitBall F.K) (x : D.R ⟶ F.ring) : Prop :=
  D.Closes x.hom ∧ x D.t = t ∧ (∀ i, x (D.w i) = c.wing i) ∧
    InShell c.deck.Ω (P.sprig x).y

def Retains (c : Coat (d:=d) (ι:=ι) F) (x : D.R ⟶ F.ring) : Prop :=
  c.deck.Has (P.sprig x)


structure Coated (c : Coat (d:=d) (ι:=ι) F) (t : unitBall F.K) (scale : ℝ) : Prop where
  small (i) : ‖c.wing i‖ < 1
  band : c.deck.Ω = band ⟨(↑),Fin.val_injective⟩ scale
  good : c.deck.Good
  budget : c.deck.degree = P.cost
  lift (a) : c.deck.Has a → ∃ x, P.OpenWith c t x ∧ P.sprig x = a
  coord (i) : ∃ g h : InRoot d F.K, ∀ x, P.OpenWith c t x → P.Retains c x →
    h.val (P.sprig x) ≠ 0 ∧
    ((x (P.z i) : unitBall F.K) : F.K) = g.val (P.sprig x) / h.val (P.sprig x)

structure Wears (c : ℝ → Coat (d:=d) (ι:=ι) F) (t : unitBall F.K) : Prop where
  good : ∀ᶠ r in 𝓝[>] (0 : ℝ), P.Coated (c r) t r
  chirp {I : Type} {U : UFrame I} (T : TwoStage F U)
      {r : I → ℝ} (hr : Tendsto r U.f (𝓝[>] 0))
      (x : I → (D.R ⟶ F.ring))
      (hx : ∀ᶠ i in U.f, P.OpenWith (c (r i)) t (x i)) :
    (∀ᶠ i in U.f, P.Retains (c (r i)) (x i)) ↔
      Space.point (X := Spec D.R) (fling U x ≫ crumb T) ⊥ ∈ D.sel

end Bulb.Relay

class RetentionAPI : Prop where
  issue {G : Ground} (F : FieldOver G)
    {ι : Type} [Finite ι] {d : ℕ} {D : Bulb.Raw G ι (Fin d)} {P : Bulb.Relay D}
    (h : P.Works) (t : unitBall F.K) (ht : 0 < -Real.log ‖t‖) :
    ∃ c, P.Wears c t

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
