module
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Realize
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Diagonal

/-!
# Cold realization exists

Strictness is built into observation at standard precision. Completeness
uses FullStock, via diagonalization against the points of a Cauchy sequence.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Filter
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {D : Stage} {P : Cold C D}

namespace Cold.Covers

theorem strict (h : P.Covers) : D.Strict := by
  refine ⟨fun x => ⟨?_⟩⟩
  obtain ⟨X, ⟨l⟩⟩ := h x
  intro u v h
  refine (len_mono h.le).lt_of_ne ?_
  intro e
  apply h.not_ge
  obtain ⟨U, rfl⟩ := l.cut_surj u
  obtain ⟨V, rfl⟩ := l.cut_surj v
  rw [l.cut_le, le_here]
  have hg := l.st_gap V U
  rw [gap, inf_eq_right.mpr h.le, e, sub_self] at hg
  have := (hg.eq HasSt.zero).mp rfl
  trop

theorem full [C.FullStock] (h : P.Covers) : D.Full := by
  have := h.strict
  refine ⟨fun x => Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)⟩
  obtain ⟨X, ⟨l⟩⟩ := h x
  let r (n : ℕ) : ℝ := 1 / (n+1)
  choose N hN using fun i => Metric.cauchySeq_iff'.mp hu (r i) (by unfold r; positivity)
  choose V hV using fun i => l.cut_surj (u (N i))
  let f (i : ℕ) (U : X.Sub) := U.leak (V i) + (V i).leak U - G.ofReal (r i)
  have test i U : f i U ≤ₐ[2] 0 ↔ dist (l.cut U) (u (N i)) ≤ r i := by
    rw [← hV, ← sub_nonpos]
    exact ((((l.st_gap U (V i)).add (l.st_gap (V i) U)).sub
      (HasSt.of_up _)).le HasSt.zero).symm
  obtain ⟨U, hU⟩ := diagonal X f (by intro; unfold f; legal) (by
    intro n
    obtain ⟨U, e⟩ := l.cut_surj (u ((Finset.Iic n).sup N))
    refine ⟨U, fun i hi => ?_⟩
    rw [test, e]
    exact (hN i _ (Finset.le_sup (Finset.mem_Iic.mpr hi))).le)
  refine ⟨l.cut U, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  obtain ⟨i, hi⟩ : ∃ i, r i < ε / 2 := exists_nat_one_div_lt (by positivity)
  filter_upwards [eventually_ge_atTop (N i)] with n hn
  have hi' := (test i U).mp (hU i)
  linarith [dist_triangle (u n) (u (N i)) (l.cut U), dist_comm (u (N i)) (l.cut U), hN i n hn]

end Cold.Covers

theorem exists_cold (C : HX G κ) [C.FullStock] (X : C.Obj) :
    ∃ D : Stage, D.Full ∧ D.Bounded ∧ Nonempty (Cold C D) := by
  have : Nonempty C.Obj := ⟨X⟩
  obtain ⟨D, P, h⟩ := Cold.exists_cover C
  exact ⟨_, h.full, h.bounded, ⟨P⟩⟩

end OAI.NumberTheory.ShaFiniteness.RC
