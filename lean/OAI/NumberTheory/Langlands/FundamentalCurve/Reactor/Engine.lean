module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Shadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Aisle
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.StartRank

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


variable {I : Type} {U : UFrame I} {β cost : ℝ} {σ : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}


namespace Machine

abbrev anchor (m : Machine U β σ μ h cost) (i : I) := (m.f i).H false

end Machine

structure Engine (m : Machine U β σ μ h cost) (p : ℝ) extends Aisle m p where
  T : ∀ i, Fin ((m.S i).n + 1) → (m.S i).X.obj
  target : ∀ i j, (m.S i).iX (T i j) =
    (m.anchor i ⊔ (m.S i).iZ ((m.S i).F.cut j)) ⊓ (m.S i).x
  last (i) : T i (Fin.last _) = ⊤
  rail (i) : Rail (m.S i).X.c (A σ) p (F i) (T i)
  B : ∀ i, FlagChain (m.S i).L.obj (m.S i).n
  trio (i) : Trio (m.S i).X (m.S i).Z (m.S i).L
    (m.S i).iX (m.S i).iZ (F i) (m.S i).F (B i)

lemma Machine.engine (m : Machine U β σ μ h cost) {p} (hp : 0 < p) :
    Nonempty (Engine m p) := by
  choose T target using fun i j => (m.valid i).embX.onto
    ((m.anchor i ⊔ (m.S i).iZ ((m.S i).F.cut j)) ⊓ (m.S i).x) inf_le_right
  have last i : T i (Fin.last _) = ⊤ := by
    apply (m.valid i).embX.foot.inj
    have g : m.anchor i ⊔ (m.S i).iZ ⊤ = ⊤ := (m.launch i).full (m.valid i) false
    rw [target, FlagChain.cut_last,g,top_inf_eq]
  have mono i : Monotone (T i) := by
    intro j k h
    apply (m.valid i).embX.foot.le.mp
    rw [target,target]
    exact inf_le_inf (sup_le_sup le_rfl ((m.valid i).embZ.mono ((m.S i).F.mono h))) le_rfl
  choose F rail using fun i => hasRail (m.closed i) (ST.a σ) hp (m.valid i).grade_size (mono i)
  choose B trio using fun i =>
    Trio.exists_trio (m.valid i).double (rail i).reg (m.S i).regular
  exact ⟨⟨⟨hp,F,fun i => (rail i).reg,fun i _ ht => (rail i).beyond (last i) ht⟩,
    T,target,last,rail,B,trio⟩⟩

namespace Engine

variable {m : Machine U β σ μ h cost} {p : ℝ} (e : Engine m p)

abbrev plate i := (m.S i).L.graded (e.B i) (e.trio i).regL

def core (i : I) : (e.toAisle.X i).obj → (e.plate i).obj := (e.trio i).incl

def wing (i : I) : (m.S i).graded → (e.plate i).obj := (e.trio i).swap.incl

lemma double (i) :
    Double (e.toAisle.X i) (Plate.of _ (m.S i).chart)
      (e.plate i) (e.core i) (e.wing i) := (e.trio i).duet

def step (i : I) : (m.S i).L.obj → (e.plate i).obj := Strat.step (e.B i)

lemma summer_exists [EnergyTheory.{0}] :
    Nonempty (Summer U m.s m.κ m.E e.plate) := by
  have f i : (e.plate i).c.w (A σ) ≤
      (e.toAisle.X i).c.w (A σ) + (m.S i).chart.w (A σ) :=
    (e.double i).fuel_le (interior_subset (ST.a σ))
  have fin i := ENNReal.add_ne_top.mpr ⟨e.toAisle.finite i,m.finite i⟩
  suffices ∃ b, ∀ᶠ i in U.f, m.s i * ((e.plate i).c.w (A σ)).toReal ≤ b from
    (summer m.pos m.ambient m.ground e.B (fun i => (e.trio i).regL) (ST.a σ)
      (fun i => ((f i).trans_lt (lt_top_iff_ne_top.mpr (fin i))).ne) this).nonempty
  obtain ⟨u,hu⟩ := e.toAisle.bound
  obtain ⟨v,hv⟩ := m.bound
  refine ⟨u+v,?_⟩
  filter_upwards [hu,hv] with i hi hj
  apply le_trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (fin i) (f i)) (m.pos i).le)
  rw [ENNReal.toReal_add (e.toAisle.finite i) (m.finite i),mul_add]
  exact add_le_add hi hj

lemma target_rank :
    Tendsto (fun i => m.s i * rk (e.T i 0)) U.f (𝓝 0) := by
  refine (m.ker false).congr fun i => ?_
  rw [← (m.valid i).embX.rank (e.T i 0), e.target, FlagChain.cut_zero,
    (m.valid i).embZ.foot.bot, sup_bot_eq]

lemma rank :
    ∃ R, Tendsto (fun i => m.s i * rk (⊤ : (e.plate i).obj)) U.f (𝓝 R) := by
  refine ⟨_,(e.toAisle.rank.add (m.q.tendsto_rk ⊤)).congr fun i => ?_⟩
  rw [(e.double i).rank_top,mul_add]
  rfl

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
