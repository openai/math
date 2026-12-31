module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.Sky
public import OAI.NumberTheory.Langlands.Separation.Raw
public import OAI.NumberTheory.Langlands.SeparationBatch
public import OAI.NumberTheory.Langlands.Separation.GustLimit
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Reduction to an ultrafilter independence argument
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open Batch

def Windy (a : Stage) : Prop :=
  8 ≤ a.L ∧ ∀ n, gustChecks a.L n ⊆ a.checks n

def Result (a : Stage) (N k : ℕ) (ε : ℝ) : Prop :=
  ∃ x : Sample a, 0 < len a.C x.E ∧
    ∀ n ≤ N, Row k N n ε a.checks x.F

universe u

def Key : Prop :=
  ∀ N, ∀ ε > 0, ∃ k, 0 < k ∧ ∀ A : ℕ → Stage.{u},
    (∀ i, Windy (A i)) → Starts A →
    ∃ i, Result (A i) N k ε

variable {H η δ ε : ℝ} {M N t k : ℕ}

private theorem begin_stage (a : Stage)
    (h : ∃ E : a.C, ∃ Z : WordFamily a.L E, RawTest M H η δ a.checks Z)
    (hd : 0 < δ) :
    ∃ x : Sample a, x.Good H M δ ∧ η ≤ x.mass := by
  obtain ⟨E,Z,h⟩ := h
  refine ⟨⟨E, Z, h.bounded⟩, ⟨h.positive, ?_, h.add⟩, h.mass⟩
  intro n hn
  refine ⟨h.norm _ hn, ?_⟩
  rintro g (hg | ⟨p,rfl⟩)
  · exact h.motion n hn _ hg
  change (Z n).moved2 _ ≤ δ
  rw [Score.moved2, shuffles_act, h.sym n hn p, Score.nd2_self]
  exact hd.le

theorem raw_normal (key : Key.{u}) {P : ClassPred.{u}} (h : UniformRaw P) :
    UniformNormal P := by
  classical
  apply uniformNormal
  intro N t ε he
  obtain ⟨k,hk,key⟩ := key N ε he
  refine ⟨k,hk,?_⟩
  by_contra! bad
  obtain ⟨H,_,η,hy,h⟩ := h
  obtain ⟨s,-,hs,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hi (i : ℕ) : ∃ a : Stage.{u}, Windy a ∧ ¬ Result a N k ε ∧
      ∃ x : Sample a, x.Good H (i+1) (s i) ∧ η ≤ x.mass := by
    obtain ⟨d,fail,raw,hd⟩ := (bad.and_eventually
      ((h (i+1) (by omega) (t+2) (s i) (hs i)).and (eventually_ge_atTop 8))).exists
    obtain ⟨C,abel,meas,lc,ql,p,fail⟩ := fail
    unfold MicroAt at fail
    push Not at fail
    obtain ⟨S,hS,fail⟩ := fail
    let a : Stage := { C := C, L := d, checks := fun n => S n ∪ gustChecks d n }
    refine ⟨a, ⟨hd, fun _ => Finset.subset_union_right⟩, ?_, ?_⟩
    · rintro ⟨x,xp,xr⟩
      obtain ⟨n,hn,f⟩ := fail _ x.F xp x.bounded
      obtain ⟨r,s,u,v,w⟩ := xr n hn
      exact f ⟨r,s,u,fun g hg => v g (Finset.subset_union_left hg),w⟩
    · exact begin_stage a (raw C p a.checks fun n => Finset.card_union_le .. |>.trans
        (Nat.add_le_add (hS n) (gustChecks_card ..))) (hs i)
  choose A w b e using hi
  choose x g m using e
  have ready : Ready x H := by
    intro n ε he
    apply UFrame.omega_le_atTop
    filter_upwards [eventually_ge_atTop n, lim.eventually (ge_mem_nhds he)] with i hi hle
    exact (g i).weaken (by omega) hle
  obtain ⟨i,r⟩ := key A w ⟨x, ⟨H, ready⟩, η, hy, .of_forall m⟩
  exact b i r

theorem normalAPI (key : Key.{u}) : NormalAPI.{u} :=
  ⟨raw_normal key raw_separating, fun _ h => raw_normal key h.raw⟩

end OAI.NumberTheory.Langlands.Separation.FlagSky
