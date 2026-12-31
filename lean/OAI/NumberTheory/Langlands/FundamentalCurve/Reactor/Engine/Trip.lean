module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Engine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Port.Moor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Window.Summands

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type} {U : UFrame I} {β cost : ℝ} {σ : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}
  {m : Machine U β σ μ h cost} {p : ℝ}


namespace Engine

variable {e : Engine m p}

abbrev Trip (e : Engine m p) := Window U m.s e.plate

namespace Trip
variable (w : e.Trip)

/-- The left-hand port. -/
def bank : Port w e.toAisle.X where
  f := e.core
  emb i := (e.double i).fst
  win := (w.summands _ _ e.double e.toAisle.total).1

/-- The right-hand port. -/
def dock : Port w (fun i => Plate.of _ (m.S i).chart) where
  f := e.wing
  emb i := (e.double i).snd
  win := (w.summands _ _ e.double e.toAisle.total).2.1

abbrev X := w.bank.roof
abbrev Z := w.dock.roof

lemma sep : Separate w.view.c w.X w.Z :=
  (w.summands _ _ e.double e.toAisle.total).2.2

lemma mass : rk w.X = μ.real univ :=
  tendsto_nhds_unique (w.bank.rk_lim ⊤) e.toAisle.rank

lemma total (T) : w.view.c.d T w.X = 0 :=
  tendsto_nhds_unique (w.bank.d_lim (a := ⊤) w.bank.win T) (e.toAisle.total T)

def climb (a : ∀ i, (m.S i).L.obj) := w.q (fun i => e.step i (a i))
def spur (z : ∀ i, (m.S i).Z.obj) := w.dock.lim (fun i => (m.S i).gr (z i))

lemma rank (a) : Tendsto (fun i => m.s i * rk (a i)) U.f (𝓝 (rk (w.climb a))) :=
  (w.q.tendsto_rk _).congr fun _ => congrArg _ (Strat.rank _ _)

lemma mono : Monotone w.climb := by
  intro a b l
  rw [climb,climb,← inf_eq_left,← map_inf w.q]
  exact congrArg w.q (inf_eq_left.mpr fun i => Strat.mono _ (l i))

lemma spur_le (z) : w.spur z ≤ w.Z := w.dock.mono le_top

lemma spur_eq (z) : w.spur z = w.climb (fun i => (m.S i).iZ (z i)) :=
  congrArg w.q (funext fun i => (Strat.pure (e.trio i).swap _).symm)

lemma x_eq : w.X = w.climb (fun i => (m.S i).x) :=
  congrArg w.q (funext fun i => (Strat.summit (e.trio i)).symm)

/-- Transfer a nonnegative degree. -/
lemma no_loss {a}
    (reg : ∀ i, (m.S i).L.c.reg (a i))
    (d : ∀ T ∈ ST.K, ∀ b < 0, ∀ᶠ i in U.f, b < m.s i * (m.S i).L.c.d T (a i)) :
    w.view.c.reg (w.climb a) ∧ ∀ T ∈ ST.K, 0 ≤ w.view.c.d T (w.climb a) := by
  refine w.sees (a := fun i => e.step i (a i)) (.of_forall fun i => Strat.reg _ (reg i))
    (fun _ => 0) ?_
  intro T ht b hb
  exact (d T ht b hb).mono fun i g => g.trans_le
    (mul_le_mul_of_nonneg_left (Strat.degree _ (reg i) ht) (m.pos i).le)

lemma rank_eq {a b} (h : ∀ i, rk (a i) = rk (b i)) :
    rk (w.climb a) = rk (w.climb b) :=
  tendsto_nhds_unique (w.rank a) ((w.rank b).congr fun i => congrArg _ (h i).symm)

lemma rank_sum {a b c} (h : ∀ i, rk (a i) = rk (b i) + rk (c i)) :
    rk (w.climb a) = rk (w.climb b) + rk (w.climb c) := by
  refine tendsto_nhds_unique (w.rank a) (((w.rank b).add (w.rank c)).congr fun i => ?_)
  rw [h,mul_add]

lemma X_sup (z) :
    w.X ⊔ w.spur z = w.climb (fun i => (m.S i).x ⊔ (m.S i).iZ (z i)) := by
  refine eq_of_le_of_rk_ge ?_ ?_
  · rw [w.x_eq,w.spur_eq]
    exact sup_le (w.mono (fun _ => le_sup_left)) (w.mono (fun _ => le_sup_right))
  · rw [rank_sep (w.sep.disjoint.mono_right (w.spur_le z)),w.x_eq,w.spur_eq]
    exact (w.rank_sum (fun i => rank_sep ((m.valid i).double.disj _ _))).le

end Trip
end Engine
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
