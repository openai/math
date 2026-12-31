module

public import OAI.NumberTheory.Langlands.SeedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.OneBeat.ReturnBand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Scalar time probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

namespace Watch

open WireSys

variable {B : Base} [B.R.Ambient]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

variable {D : B.R.wires.SubRightAct (TimeGroup G)}

local notation:max "R₀" => B.R
local notation:max "P" => B.P
local notation:max "M" => B.P.scalarMotion
local notation:max "m" => PrimeMotion.sample (PrimePlaces.scalarMotion B.P)
local notation:max "W" => Arith.wires B.R
local notation:max "C" => Arith.ofN B.R

variable {L : ℝ} {t : Tape B.P L} {l : t.Label Unit}
variable {X : B.R.N}


structure Hub (l : t.Label Unit)
    (D : B.R.wires.SubRightAct (TimeGroup G)) : Prop where
  cover : IsCover B D
  rot : Rotor l m
  valid : ∀ p, l.ValidAt p ((M).h p)

namespace Hub

variable (h : Hub l D)
include h

theorem good (p) : (B.P.spec p).Good := h.rot.good (h.valid p).mem

theorem core (x : (W).pred X) : B.D.sub.mem x ↔ (m).Core (C X) x :=
  h.rot.action.D_mem _

theorem mem {x : (W).pred X} (hx : B.D.sub.mem x) : D.sub.mem x :=
  h.cover.extends_scalar.1 hx

theorem eval {x : (W).pred X} (hx : B.D.sub.mem x) (z) :
    D.eval z x = (m).act (C X) (TimeGroup.scalar z) x := by
  rw [← h.cover.extends_scalar.2 z hx]
  exact h.rot.action.D_eval ..

variable [EvalRank] [TangentAPI]

theorem time :
    ∃ Q, Q ⊆ D.probes ∧ Q.Countable ∧
      ∀ p (e : B.P.Eval p) z, Stabilizes Q (B.P.spec p) e z →
        |z.1.toAdd| < logPrime p → z.1 = 1 := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Profile Unit) :=
    Profile.isInducing_toL1.secondCountableTopology
  obtain ⟨S,c,d⟩ := TopologicalSpace.exists_countable_dense (Profile Unit)
  have := c.to_subtype
  let T p := t.T (logPrime p)
  let K p := l.kernel (logPrime p)
  have k (p f) : (m).Core (T p) (K p f) :=
    h.rot.sec.core_ker (logPrime_pos p).le f
  let X p := (k p 0).neutral.inN
  have sub (p f) : B.D.sub.mem (X := X p) (K p f) := (h.core (X := X p) _).mpr (k p f)
  let q : Nat.Primes × S → Probe R₀ G :=
    fun i => D.probe (X i.1) (K i.1 i.2)
  refine ⟨Set.range q, ?_, Set.countable_range _, fun p e z hz short => ?_⟩
  · rintro _ ⟨i,rfl⟩; exact D.probe_mem _ (h.mem (sub i.1 i.2))
  have := h.good p
  let z' := TimeGroup.scalar z
  suffices z' = 1 from congrArg Prod.fst this
  refine OneBeat.short e (h.valid p) short (fun f => ?_)
  let K' g := (m).act (T p) z' (K p g)
  have eq : K' f = l.kernel (logPrime p) (f.right z') :=
    h.rot.sec.act_ker (logPrime_pos p).le ..

  let A : NNReal := ⟨t.mult,h.rot.setup.tape.mult_pos.le⟩
  have bound (f g) : dist (K p f) (K p g) ≤ A * dist f g :=
    h.rot.laws.packet.dist_le (P₀ := .tape) (logPrime_pos p).le f g
  have c₀ := (LipschitzWith.of_dist_le_mul bound).continuous
  have lip : LipschitzWith A K' :=
    LipschitzWith.of_dist_le_mul fun f g =>
      (h.rot.action.dist_act (k p f) (k p g) z').le.trans (bound ..)
  obtain ⟨g,hg,lim⟩ := mem_closure_iff_seq_limit.mp (d f)
  rw [← eq]
  refine tendsto_nhds_unique_of_eventuallyEq
    (e.tendsto_tanDist_of_tendsto _ (T p) ((c₀.tendsto _).comp lim)
      ((lip.continuous.tendsto _).comp lim))
    tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  have u := hz.oneTest (Set.mem_range_self (p,⟨_,hg n⟩))
  change e.tanDist (B.P.spec p) (C (X p)) (D.eval (X := X p) 1 (K p (g n)))
    (D.eval (X := X p) z (K p (g n))) = 0 at u
  rw [D.eval_one (h.mem (sub p (g n))),h.eval (sub p (g n))] at u
  exact u

end Hub
end Watch
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
