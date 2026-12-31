module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Print
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cabinet

/-!
# Through the horizontal limit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Var Mirror
open scoped Ac
open Filter Topology

variable {M : ModeAlg} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] {D : R.wires.SubRightAct (TimeGroup G)}
variable {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
variable [TensorMeasured C] [LengthComplete C] {S : Stage M N C}
variable {I J : Type} {U : UFrame I} {V : UFrame J} [V.CI]
variable {Λ : Type} {z : I → C} {r : Negative S z Λ}
variable {Y : Clear V R}
variable (p : Print U r (amber V R Y)) (k : Cabinet D M Y)

abbrev Print.board (w : Tree) (c : Col) :=
  ((p.pivot.word w).col c).cut

/-- Horizontal prices relax, uncropped. -/
structure Broadcast {w : Tree} {c : Col} (a : w.pos → Port D Y)
    (b : Grids r.tray p.G w c) : Prop where
  upper (K) : ∃ s ≤ Cabinet.price w c a (p.board w c K),
    Tendsto (fun i => (b i).d (K i)) U.f (𝓝 s)
  attain (K) : Cabinet.price w c a K ≠ ⊥ →
    ∃ L, p.board w c L = K ∧
      Tendsto (fun i => (b i).d (L i)) U.f (𝓝 (Cabinet.price w c a K))

variable (band : ∀ i, (r.tray i).Band) (H : S.Horizons)
variable (q : TimeGroup G → M.Mat)
variable (P : ∀ w E, Sb (S.room w E) → Prop)

/-- Core horizontal realization. -/
structure Radio : Prop where
  frost (w c) : ∃ Q : ∀ i, Studio.cut (p.Z i) w c → Prop,
    (∀ i, Frost (screen (r.tray i) w c) (reel (p.G i) w c)
      (P _ _) (Q i)) ∧
    ∀ K : Studio.cut (amber V R Y) w c, ClearCut ((compare Y w c).hom.push K) ↔
      ∃ L, p.board w c L = K ∧ ∀ i, Q i (L i)
  valid (e x s) : (k.seat e x s).Valid
  cost (e x s) : (k.seat e x s).c = k.fee
  offer (w c e x a) :
    (∀ i, k.Offer q (fun j => Phase.probe e x (i,j)) (a i)) →
    ∃ (b : Grids r.tray p.G w c) (d : Drift M I w), Plays band H b d x ∧ d.Follows U e ∧
      Broadcast p a b
  duo (w c e x a a') :
    (∀ i, k.Duo (fun j => Phase.probe e x (i,j)) (a i) (a' i)) →
    ∃ b b' : Grids r.tray p.G w c,
      Plays band H b (.still e) x ∧ Plays band H b' (.still e) x ∧
      Broadcast p a b ∧ Broadcast p a' b' ∧
      ∀ i, (b i).Opposite (P _ _) (b' i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
