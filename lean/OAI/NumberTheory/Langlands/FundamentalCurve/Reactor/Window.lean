module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Summer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAPI.LimAPI
import OAI.Combinatorics.Langlands.RankUltra

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type} {U : UFrame I} {s : I → ℝ}


abbrev PSeq (P : I → Plate) := ∀ i, (P i).obj
abbrev PLim (U : UFrame I) (s : I → ℝ) (P : I → Plate) (D : Plate) :=
  RankLimit U (fun i => (P i).obj) s D.obj

structure Window (U : UFrame I) (s : I → ℝ) (P : I → Plate) where
  view : Plate
  q : PLim U s P view
  law : LimAll q (fun i => (P i).c) view.c

namespace Summer

open Combinatorics.Langlands

variable {κ : Fin 2 → ℝ} {e : I → Form Test₂} {P : I → Plate}

lemma window [LimAPI.{0,0,0}] [U.CI] (t : Summer U s κ e P)
    (pos : ∀ i, 0 < s i) (floor : Floor U s e)
    (bound : ∃ r, Tendsto (fun i => s i * rk (⊤ : (P i).obj)) U.f (𝓝 r)) :
    Nonempty (Window U s P) := by
  obtain ⟨r,hr⟩ := bound
  let L := fun i => (P i).obj
  have : RankUltraBound U L s := .of_top (.of_forall fun i => (pos i).le)
    ⟨r+1,hr.eventually (ge_mem_nhds (lt_add_one _))⟩
  obtain ⟨c,h⟩ := LimAPI.bdd (RankUltra.lim U L s) pos t.ax floor
    (fun V hv => ⟨_,(t.wt hv).eventually (ge_mem_nhds (lt_add_one _))⟩)
  exact ⟨Plate.of _ c, _, h⟩

end Summer

abbrev PReg (U : UFrame I) {P : I → Plate} (a : PSeq P) :=
  ∀ᶠ i in U.f, (P i).c.reg (a i)

namespace Window
variable {P : I → Plate} (w : Window U s P)

abbrev Wins (a : PSeq P) := Got w.q (fun i => (P i).c) w.view.c a

lemma sees {a : PSeq P} (h : PReg U a) (d : Test₂ → ℝ)
    (g : ∀ T ∈ ST.K, ∀ b < d T, ∀ᶠ i in U.f, b < s i * (P i).c.d T (a i)) :
    w.view.c.reg (w.q a) ∧ ∀ T ∈ ST.K, d T ≤ w.view.c.d T (w.q a) := by
  have r : w.view.c.reg (w.q a) := by
    let T := A false
    obtain ⟨z,hz,t⟩ := (w.law.relax T (ST.a _)).upper a
    have le : ((d T - 1 : ℝ) : EReal) ≤ z := by
      apply ge_of_tendsto t
      filter_upwards [h,g T (interior_subset (ST.a _)) _ (sub_one_lt _)] with i hi k
      rw [Chart.extD, ite_eq_left hi, ← EReal.coe_mul]
      exact EReal.coe_le_coe_iff.mpr k.le
    by_contra n
    rw [Chart.extD,ite_eq_right n] at hz
    exact (EReal.bot_lt_coe _).not_ge (le.trans hz)
  refine ⟨r,fun T ht => ?_⟩
  by_contra! l
  obtain ⟨b,m,n⟩ := exists_between l
  obtain ⟨i,u,v⟩ := ((h.mp (w.law.upper T ht a r b m)).and (g T ht b n)).exists
  exact lt_asymm u v

end Window
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
