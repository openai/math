module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
public import OAI.NumberTheory.Langlands.CatLimit

/-!
# The length-side analogue of `Fog`

All sequences are allowed. We get the faithful length `g.cost`
valued in `g.K` on the quotient category `g.space`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge

open Filter Topology
open scoped Ac ENNReal

variable {I : Type} (g : Gauge I) (E : I → Ac.{0}) [∀ i, Abel (E i)]
  [∀ i, Measured (E i)]

@[instance_reducible]
def mist : ULPlan g.u E :=
  g.u.huge (fun i => (len _).en.eScale (ENNReal.ofReal (g.weight i)))

def size (x : ∀ i, E i) : g.K :=
  g.bar (fun i => len _ (x i))

def seqCost : Length (g.mist E).Seq g.K where
  toFun X := g.size E (fun i => (g.mist E).eval i X)
  nonneg _ := g.nonneg (fun _ => (len _).nonneg _)
  zero := by
    change g.bar (fun _ => len _ 0) = 0
    simp
  add h := by
    unfold size
    rw [← bar_add]
    exact congrArg g.bar (funext fun i =>
      (len _).add (((g.mist E).eval_exact i) h))

theorem mist_weight (x : ∀ i, E i) (i) :
    (g.mist E).weight i (x i) = ENNReal.ofReal (g.weight i * len _ (x i)) :=
  (ENNReal.ofReal_mul (g.pos i).le).symm


theorem seqCost_eq_zero (X : (g.mist E).Seq) :
    g.seqCost E X = 0 ↔ (g.mist E).negligible.null X := by
  let f (i) := len _ ((g.mist E).eval i X)
  have T : Tendsto (fun i => ENNReal.ofReal (g.weight i * f i))
      g.f (𝓝 ((g.mist E).seqLength X)) := by
    refine ((g.mist E).tendsto_seqLength X).congr fun i => ?_
    exact (ENNReal.ofReal_mul (g.pos i).le).symm
  change g.bar f = 0 ↔ (g.mist E).seqLength X = 0
  rw [bar_eq_zero]
  constructor
  · intro h
    simpa using tendsto_nhds_unique T (ENNReal.tendsto_ofReal h)
  · intro h
    rw [h] at T
    have T' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp T
    rw [ENNReal.toReal_zero] at T'
    exact T'.congr fun i => ENNReal.toReal_ofReal
      (mul_nonneg (g.pos i).le ((len _).nonneg _))


variable [Serre.Available.{0}]

abbrev space := (g.mist E).cat

def cost : Length (g.space E) g.K :=
  (g.mist E).quo.length _ (fun _ => (g.seqCost_eq_zero E _).mpr)

theorem cost_faithful : (g.cost E).Faithful :=
  (g.mist E).quo.length_faithful _ _ (fun _ => (g.seqCost_eq_zero E _).mp)

variable {E}

abbrev obj (x : ∀ i, E i) : g.space E := (g.mist E).obj x trivial

def arrow {x y : ∀ i, E i} (f : ∀ i, Mor (x i) (y i)) : Mor (g.obj x) (g.obj y) :=
  (g.mist E).map _ _ f

theorem cost_obj (x : ∀ i, E i) :
    g.cost E (g.obj x) = g.bar (fun i => len _ (x i)) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
