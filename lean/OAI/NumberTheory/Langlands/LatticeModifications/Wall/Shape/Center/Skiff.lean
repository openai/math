module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw
import OAI.NumberTheory.Langlands.AG.Duality.DualityDim

/-! # Launching the codex from a projective bundle on the orchard -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]

structure Skiff (c : S.Center) where
  Z : Space R.k
  f : Z ⟶ c.orchard
  proper : PQPProper f
  op : Op f
  strong : op.Strong (- (c.a.dim : ℤ))
  ξ : A Z
  proj : op.ProjLaw ξ (c.a.dim + 1)
  X : Space R.k
  g : X ⟶ S.trim 1
  w : X ⟶ Z
  sq : IsPullback g w (S.leave _) (f ≫ c.bark)
  gd : GD X
  port : gd.Map (S.street _) g
  cart : Cup.Cart port
  tip : gd.lineR
  stain : gd.stain tip = RA.pull w (RA.of ξ)

variable [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E] {c : S.Center}

/-- Dropping the extra data for cost computation. -/
structure Riding (P : c.Codex) where
  harbor : c.Harbor
  f : P.Z ⟶ c.orchard
  eq : f ≫ c.bark = P.f
  op : Op f
  ξ : A P.Z
  proj : op.ProjLaw ξ (c.a.dim + 1)
  ray : P.ray = RA.of ξ
  ride : P.op = c.prune.thenAs op eq

namespace Skiff

variable [Good (pt R.k)] [CycleAPI R.k] [ChowPointAPI R.k]
  (K : Skiff c) (h : c.Harbor)

include h in
omit [ChernAPI R.k] in
lemma dim_orchard : DimLE c.orchard c.tileDim := by
  have := h.strong.rep.source
  have d := (pt_duality R.k).strong h.strong
  rw [zero_sub,neg_neg] at d
  exact d.bound_nat

include h in
lemma dim : DimLE K.Z S.dim := by
  have s := h.strong.thenAs K.strong (show _ = toPt _ from rfl)
  have := s.rep.source
  have d := (pt_duality R.k).strong s
  rw [zero_sub, ← neg_add_rev, neg_neg, ← Nat.cast_add, ← c.dim_split] at d
  exact d.bound_nat

variable [ChartedAPI R.k]

def launch : c.Codex where
  Z := K.Z
  f := K.f ≫ c.bark
  op := c.prune.thenAs K.op rfl
  pqp := K.proper.rep.domain h.pqp
  proper := K.proper.comp h.bark
  degree := by
    simpa using h.degree.thenAs K.strong.degree rfl
  dim := K.dim h
  slim := ⟨_,_,_,h.pqp,dim_orchard h,rfl⟩
  ray := RA.of K.ξ
  X := K.X
  g := K.g
  w := K.w
  sq := K.sq
  gd := K.gd
  port := K.port
  cart := K.cart
  tip := K.tip
  stain := K.stain

def riding : Riding (K.launch h) :=
  ⟨h,K.f,rfl,K.op,K.ξ,K.proj,rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Skiff
