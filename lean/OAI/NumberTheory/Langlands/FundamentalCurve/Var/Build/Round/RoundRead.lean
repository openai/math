module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Round.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Round.Joint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Entry


/-!
# Reading the badge overlay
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

variable {J : Type} [Fintype J]

namespace Round
open Sum Classical
variable {C : Coin T J} (r : Round C)

open Finset Rule

private lemma le_connector (u) (i) : u ≤ r.connector i ↔
    (i ≠ r.σ i → u ≤ C.bridge (r.at_ i) (r.at_ (r.σ i))) := by
  by_cases h : i = r.σ i
  · rw [connector, ite_eq_left h]
    exact iff_of_true le_top (fun n ↦ False.elim (n h))
  · rw [connector, ite_eq_right h]; exact (imp_iff_right h).symm

private lemma lace_eq :
    r.frame.ties = univ.inf r.rsvp ⊓ univ.inf r.connector := by
  apply eq_of_forall_le_iff
  intro u
  simp only [Frame.ties,le_inf_iff,Finset.le_inf_iff,mem_univ,forall_true_left, frame, rsvp,
    Coin.clasp, r.le_connector, Coin.bridge]
  constructor
  · intro h
    constructor
    · intro i j k
      simpa [lace,thread,at_] using h (inr (i,j)) (inr (i,k))
    · intro i n j k
      simpa [lace,thread,at_,n] using h (inr (i,j)) (inr (r.σ i,k))
  · rintro ⟨l,g⟩ (j|⟨i,j⟩) (k|⟨a,k⟩) <;> simp [lace,cable_zero]
    by_cases h : i = a
    · subst a; simpa [thread,at_] using l i j k
    by_cases e : r.σ i = a
    · subst a; simpa [thread,at_,h] using g i h j k
    simp [thread,h,e,cable_zero]

lemma graph_read : r.result = r.stage.eval (graph r.frame.P) := by
  rw [display,← r.joint_eval,← r.meet_connector,r.frame.split,r.lace_eq,← inf_assoc]

lemma measure : rk r.result =
    (meter T).bonuses r.m.pins * C.scale ^ Fintype.card r.w.pos * r.frame.price := by
  rw [graph_read, r.frame.measure r.good, r.bonus]

end Round
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
