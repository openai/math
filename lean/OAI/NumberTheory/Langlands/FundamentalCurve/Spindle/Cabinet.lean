module

public import OAI.NumberTheory.Langlands.ULPlan.Complete
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Studio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Law

/-!
# Cabinet: horizontal realization and visibility for the Studio

A seat per orientation and side. Offers include spectators
and compact motions; independently chosen per row.
Visibility uses *paired* choices, here unmoved.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Entangle Var ArithmeticIntersections Filter Topology

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
variable [Serre.Available.{0}]
variable {G : Type} [Group G] (D : R.wires.SubRightAct (TimeGroup G))

variable {D}

/-- Tensor of row ports. -/
def wordPort {X : Clear U R} :
    (w : Tree) → (w.pos → Port D X) → Port D (w.eval X)
  | .leaf, a => a ()
  | .pair w v, a =>
      (wordPort w (a ∘ Sum.inl)).tensor (wordPort v (a ∘ Sum.inr))

/-- Comparison with clear generics, in any column. -/
def compare (X : Clear U R) (w : Tree) (c : Col) :
    IsoA (c.eval (w.eval (amber U R X))) (amber U R (c.eval (w.eval X))) :=
  (c.iso (w.tmap (amber U R) X)).trans (c.af (amber U R).toAF _)

variable (D)

structure Cabinet (M : ModeAlg) (X : Clear U R) where
  fee : I → ℝ
  seat : unitary M.Mat → (Fin 2 → ℝ) → Bool → Port D X

namespace Cabinet

variable {D} {M : ModeAlg} {X : Clear U R} (k : Cabinet D M X)

/-- Opposing offers for the same probe on a row. -/
inductive Duo (r : Fin 2 → M.Mat) : Port D X → Port D X → Prop
| idle : r = 0 → Duo r (.idle _ _) (.idle _ _)
| pair (p : unitary M.Mat) (x : Fin 2 → ℝ) (b : Bool) :
    (∀ i, r i = x i • p.val) → Duo r (k.seat p x b) (k.seat p x (!b))

/-- Offer for a probe on a row. -/
inductive Offer [TopologicalSpace G] (q : TimeGroup G → M.Mat) (r : Fin 2 → M.Mat) :
    Port D X → Prop
| idle : r = 0 → Offer q r (.idle _ _)
| raw (p : unitary M.Mat) (x : Fin 2 → ℝ) (b : Bool) :
    (∀ i, r i = x i • p.val) → Offer q r (k.seat p x b)
| moved (p : unitary M.Mat) (x : Fin 2 → ℝ) (b : Bool) (z : I → TimeGroup G) (t : TimeGroup G) :
    (∃ K, IsCompact K ∧ ∀ i, z i ∈ K) → Tendsto z U.f (𝓝 t) →
    (∀ i, r i = (x i • p.val) * q t) → Offer q r ((k.seat p x b).move z)

/-- Horizontal cut degree from row ports. -/
def price (w : Tree) (c : Col) (a : w.pos → Port D X)
    (K : Studio.cut (amber U R X) w c) : EReal :=
  ((wordPort w a).col c).d ((compare X w c).hom.push K)

def ask (w : Tree) (c : Col) (a : w.pos → Port D X) (t : ℝ)
    (K : Studio.cut (amber U R X) w c) : EReal :=
  price w c a K - ↑(t * rk K)

variable [U.CI] [TopologicalSpace G]

structure Valid (s : Studio M (amber U R X)) (q : TimeGroup G → M.Mat) : Prop where
  clear {w c K} : s.reg w c K → ClearCut ((compare X w c).hom.push K)
  valid (p x b) : (k.seat p x b).Valid
  cost (p x b) : (k.seat p x b).c = k.fee
  realize (w c p x a) :
    (∀ i, k.Offer q (fun j => Phase.probe p x (i,j)) (a i)) →
    (∀ K, price w c a K ≤ 0) ∧
    ∀ K, s.reg w c K → price w c a K = (s.d w c p).deg K (probe 0 x)
  visible (w c p x a b) :
    (∀ i, k.Duo (fun j => Phase.probe p x (i,j)) (a i) (b i)) →
    ∀ L H, s.reg w c L → s.reg w c H →
    ∀ t, ∀ K ∈ Set.Icc L H, ClearCut ((compare X w c).hom.push K) →
    (∀ Z ∈ Set.Icc L H, Z ≠ K →
      ask w c a t Z < ask w c a t K ∧ ask w c b t Z < ask w c b t K) →
    ∀ u : ℝ,
      (∀ Z ∈ Set.Icc L H, s.reg w c Z → (s.d w c p).deg Z (probe 0 x) - t * rk Z ≤ u) →
      ask w c a t K ≤ u

end Cabinet
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
