module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Gates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compact

/-! Regularity and scalar functions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function Scores Game
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {D : W.Denoms} (r : D.Rig) {c : Context G.Z}
  {a b U : Pattern G.Z}

namespace Rig

variable {p : Setoid (Fin 2)} {F : Pattern G.Z}

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [A.Rich]

theorem scalar (f : r.g.Chart c)
    (h : ∀ x, ∃ m : k, r.g.read x f = algebraMap k _ m) :
    ∃ m : k, f = algebraMap k _ m := by
  have a x : r.s.Clear (r.g.read x f) := by
    obtain ⟨_, e⟩ := h x
    rw [e]
    exact r.s.clear_algebraMap _
  obtain ⟨m, e⟩ := h 1
  refine ⟨m, Stage.Chart.ext (fun x => ?_)⟩
  exact ((r.operators.read f).constant a x 1).trans (e.trans ((r.g.read x).commutes m).symm)

variable [W.Compactifies]

theorem regular_of_unit {d : r.g.Chart c} (U : Pattern G.Z) (i j : c.Label)
    (h : i.leg ≠ j.leg ∨ ∀ x : c.Pose, U (i.eval x / j.eval x) = 0)
    (k : ∀ x : c.Pose, U (i.eval x / j.eval x) = 0 → IsUnit (r.g.read x d)) :
    IsRegular d := by
  have := r.good.compactifies
  have left : IsLeftRegular d := by
    intro f g e
    change d * f = d * g at e
    apply sub_eq_zero.mp
    have z : d * (f - g) = 0 := by rw [mul_sub, e, sub_self]
    have off (x : c.Pose) (u : U (i.eval x / j.eval x) = 0) :
        r.g.read x (f - g) = 0 :=
      (k x u).mul_left_cancel (by rw [← map_mul, z, map_zero, mul_zero])
    apply Stage.Chart.ext
    intro x
    rw [map_zero]
    rcases h with ne|hx
    · exact (r.operators.read (f - g)).zero_of_compact U.isCompact i.z j.z ne
        (fun y hy => off y (U.of_notMem hy)) x
    · exact off x (hx x)
  exact ⟨left, fun _ _ e => left ((mul_comm ..).trans (e.trans (mul_comm ..)))⟩

variable {d : (r.pairStage p).Chart}

omit [W.Laws] [G.LambdaRules] [A.Top] [A.Rich] [W.Compactifies] in
theorem read_unit (hd : r.g.Gate F U d) (x : (two G.Z p).Pose)
    (hx : U (x 0 / x 1) = 0) : IsUnit (r.g.read x d) := by
  rw [← eta_two x]
  exact r.off_unit hd.denom hx

theorem regular (hd : r.g.Gate F U d) : IsRegular d := by
  refine r.regular_of_unit U (coord _ 0) (coord _ 1) (.inl ?_) ?_
  · show (0 : Fin 2) ≠ 1; decide
  · simpa using r.read_unit hd

theorem regular_map (hd : r.g.Gate F U d) {u : c ⟶ two G.Z p}
    (h : (u.label 0).leg ≠ (u.label 1).leg ∨ ∀ x : c.Pose, U (u.act x 0 / u.act x 1) = 0)
    (l : r.g.Plan u) : IsRegular (r.g.map l d) :=
  r.regular_of_unit U (u.label 0) (u.label 1) h (fun x hx => by
    rw [r.g.read_map]
    exact (r.read_unit hd (u.act x) hx).map _)

theorem regular_tube [D.Workshop] [Pattern.CylRules G.K]
    {i j : c.Label} (h : i ≠ j) (l : r.g.Plan (pair i j)) :
    ∃ d ∈ r.g.graphIdeal ⊥ (Pattern.single 1 0), IsRegular (r.g.map l d) := by
  obtain ⟨g⟩ := r.chain ⊥ (Pattern.single 1 0)
  by_cases e : i.leg = j.leg
  · have ne : i.z / j.z ≠ 1 := fun k => h (Label.ext e (div_eq_one.mp k))
    obtain ⟨n, a⟩ := (g.tightens.eventually_notMem (x := i.z / j.z) (by simpa)).exists
    refine ⟨_, g.mem n, r.regular_map (g.gate n) (.inr (fun x => ?_)) l⟩
    change g.outer n (i.z * x i.leg / (j.z * x j.leg)) = 0
    simpa [e, div_eq_mul_inv, mul_assoc] using (g.outer n).of_notMem a
  · exact ⟨_, g.mem 0, r.regular_map (g.gate 0) (.inl e) l⟩

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
