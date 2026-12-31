module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Pulse.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Radar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample

/-!
# Radar
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

class Network (t : VTape R G) : Prop where
  mem {X : R.N} (s : R.wires.pred X) : t.s.D.sub.mem s ↔ t.s.Core (R.ofN X) s
  eval {X : R.N} (z : TimeGroup G) (s : R.wires.pred X) :
    t.s.D.eval z s = t.s.act (R.ofN X) z s

variable [Network t]

@[instance_reducible]
def radar (T : System t) : Radar T.M t.s.D (palette T) where
  ship m := (vessel m).ship
  dock m := (vessel m).dock
  link m n := (Classical.choice (bind_pair m n)).l
  unit := bind_unit.choose
  gain i := i.H
  Pulse := Pulse T
  live := Pulse.live
  column := Pulse.column
  cost := Pulse.cost
  Static := Pulse.Static
  echo p m f i := ⟨p.echo m f i, (Network.mem _).mpr (p.core_echo ..)⟩

lemma radar_sound_of_prices (h :
    ∀ {A} (p : Pulse T A) (k w : ℝ), p.live = true → k ≤ w → 0 < w →
      ∃ x, (radar T).Prices (meter T) (scene T) p k w x) :
    (radar T).Sound (meter T) (scene T) (π T) where
  range := range
  monic := monic
  pair m n := (Classical.choice (bind_pair m n)).comm
  unit := bind_unit.choose_spec
  single := Pulse.single
  idle A := ⟨.idle T A,rfl⟩
  off p hp := by
    obtain ⟨a,b⟩ := p.silent hp
    exact ⟨a,EventuallyEq.of_eq b,fun _ _ ↦ Eventually.of_forall fun _ ↦
      t.s.D.sub.incl.injective (p.echo_off _ _ _ hp)⟩
  join p q := by
    exact ⟨p.join q,rfl,by ext j _ : 1; cases j <;> rfl,
      EventuallyEq.of_eq (p.join_cost q),fun _ _ _ _ ↦
      Eventually.of_forall fun _ ↦ p.echo_link ..⟩
  motion p z w hz := by
    refine ⟨p.move hz,rfl,rfl,Eventually.of_forall (p.move_cost hz),fun m f ↦
      Eventually.of_forall fun i ↦ ?_⟩
    apply t.s.D.sub.incl.injective
    rw [← t.s.D.eval_incl, Network.eval]
    exact (p.act_echo m f i hz).symm
  prices := h

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
