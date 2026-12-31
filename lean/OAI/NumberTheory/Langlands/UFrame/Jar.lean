module

public import OAI.NumberTheory.Langlands.BrewingSpool
public import OAI.NumberTheory.Langlands.DepthUL
public import OAI.NumberTheory.Langlands.Length.H
public import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Brewing clouds: stepped modules

For a family of clouds, we use modules with uniformly bounded width
and prefix growth. As usual, we kill sequences of length tending to zero.
This gives an instance of the measured ultralimit plan. Windows on bounded
wires are such modules.

Under the stepping theorem for depths, we get wires.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac Topology
open Filter Depths

variable {I : Type} (U : UFrame I) (P : I → Cloud)

/-- The plan for stepping cloud modules: bounded width and growth. -/
def jar : ULPlan U (fun i => (P i).C) where
  weight i := (len (P i).C).en
  ok X := ∃ d r, ∀ᶠ i in U.f, Killed d (X i) ∧
    ∀ t, (len (P i).C).h (X i) t ≤ max t 0 * r
  ok_zero := ⟨0,0, .of_forall fun i => ⟨killed_zero _, fun t => by
    rw [Length.h_zero_left, mul_zero]⟩⟩
  ok_bip := by
    rintro X Y ⟨d,r,h⟩ ⟨e,s,k⟩
    refine ⟨max d e,r+s, ?_⟩
    filter_upwards [h,k] with i hi ki
    refine ⟨(hi.1.mono (le_max_left ..)).bip (ki.1.mono (le_max_right ..)), fun t => ?_⟩
    rw [Length.h_bip, mul_add]
    exact add_le_add (hi.2 t) (ki.2 t)
  ok_monic := by
    rintro X Y f hf ⟨d,r,h⟩
    refine ⟨d,r,h.mono fun i hi => ?_⟩
    have := (P i).W.balanced
    exact ⟨hi.1.monic (hf i), fun t =>
      ((len (P i).C).h_monic (hf i) t).trans (hi.2 t)⟩
  ok_epic := by
    rintro X Y f hf ⟨d,r,h⟩
    exact ⟨d,r,h.mono fun i hi =>
      ⟨hi.1.epic (hf i), fun t => ((len (P i).C).h_epic (hf i) t).trans (hi.2 t)⟩⟩

theorem jar_ok (X : ∀ i, (P i).C) : (U.jar P).ok X ↔
    ∃ d r, ∀ᶠ i in U.f, Killed d (X i) ∧ ∀ t, (len (P i).C).h (X i) t ≤ max t 0 * r :=
  .rfl

@[simp] theorem jar_weight (i : I) : (U.jar P).weight i = (len (P i).C).en := rfl

instance : (U.jar P).FiniteMass where
  ne_top X h := by
    rw [ULPlan.mass_ne_top_iff]
    obtain ⟨d,r,h⟩ := (U.jar_ok P _).mp h
    refine ⟨ENNReal.ofReal (max d 0 * r), ENNReal.ofReal_ne_top, h.mono fun i hi => ?_⟩
    rw [jar_weight, Length.en_apply, ← (len _).h_killed hi.1]
    exact ENNReal.ofReal_le_ofReal (hi.2 _)

theorem jar_ok_eval (d : ℝ) (X : U.Spool P) :
    (U.jar P).ok (fun i => (P i).W.eval d (U.pass P i X)) := by
  obtain ⟨r,h⟩ := U.pass_bdd P X
  exact (U.jar_ok P _).mpr ⟨d,r,h.mono fun i hi =>
    ⟨(P i).W.killed_eval .., fun t => ((P i).W.h_eval_le ..).trans
      (mul_le_mul_of_nonneg_left hi (le_max_right ..))⟩⟩

variable [Serre.Available.{0}]

theorem jar_transfers : (U.jar P).Transfers (fun i => len (P i).C) (len (U.jar P).cat) :=
  (U.jar P).transfers_real _ fun i => (U.jar_weight P i).symm

/-- Stepped windows. -/
@[instance_reducible]
def jarEval (d : ℝ) : AF (U.Spool P) (U.jar P).cat where
  obj X := (U.jar P).obj _ (U.jar_ok_eval P d X)
  map f := (U.jar P).map _ _ fun i => ((P i).W.eval d).map ((U.pass P i).map f)
  map_aid X := by
    rw [← (U.jar P).map_aid]
    apply ULPlan.map_congr
    intro i
    rw [AF.map_aid, AF.map_aid]
    rfl
  map_seq f g := by
    rw [← (U.jar P).map_seq]
    apply ULPlan.map_congr
    intro i
    rw [AF.map_seq, AF.map_seq]
  map_add f g := by
    rw [← (U.jar P).map_add]
    apply ULPlan.map_congr
    intro i
    rw [AF.map_add, AF.map_add]

theorem jarEval_rep (d : ℝ) (X : U.Spool P) (i : I) :
    (U.jarEval P d X).rep i = (P i).W.eval d (U.pass P i X) := rfl

theorem jarEval_map (d : ℝ) {X Y : U.Spool P} (f : Mor X Y) :
    (U.jarEval P d).map f = (U.jar P).map _ _
      fun i => ((P i).W.eval d).map ((U.pass P i).map f) := rfl

variable [DepthStepping.{0,0}]

instance : Depths (U.jar P).cat :=
  (DepthStepping.exists_depths _ _ (fun i => (P i).W.balanced) (U.jar_transfers P)).choose

theorem jar_preservesDepth : (U.jar P).PreservesDepth :=
  (DepthStepping.exists_depths _ _ (fun i => (P i).W.balanced) (U.jar_transfers P)).choose_spec.1

theorem jar_balanced : (len (U.jar P).cat).Balanced :=
  (DepthStepping.exists_depths _ _ (fun i => (P i).W.balanced) (U.jar_transfers P)).choose_spec.2

/-- Wires at the step. -/
@[instance_reducible]
def jarW : Wires (U.Spool P) (U.jar P).cat where
  rank := U.spoolRank P
  eval := U.jarEval P
  down h X := (U.jar P).map _ _ fun i => (P i).W.down h (U.pass P i X)
  down_refl d X := by
    rw [← (U.jar P).map_aid]
    exact (U.jar P).map_congr _ _ fun i => (P i).W.down_refl ..
  down_seq h k X := by
    rw [← (U.jar P).map_seq]
    exact (U.jar P).map_congr _ _ fun i => (P i).W.down_seq ..
  down_nat h X Y f := by
    rw [jarEval_map, jarEval_map, ← ULPlan.map_seq, ← ULPlan.map_seq]
    exact (U.jar P).map_congr _ _ fun i => (P i).W.down_nat ..
  down_epic h X := (U.jar P).map_epic _ _ (.of_forall fun i => (P i).W.down_epic _ _)
  down_ker h X := by
    rw [← (U.jar_preservesDepth P).sub_D, ← ULPlan.sub_ker]
    exact (U.jar P).sub_congr _ fun i => (P i).W.down_ker ..
  len_eval d X := by
    apply tendsto_nhds_unique (U.jar_transfers P _)
    simp only [jarEval_rep, Wires.len_eval]
    exact tendsto_const_nhds.mul (U.tendsto_spoolRank P X)
  balanced := U.jar_balanced P

theorem jarW_rep (d : ℝ) (X : U.Spool P) (i : I) :
    ((U.jarW P).eval d X).rep i = (P i).W.eval d (U.pass P i X) := rfl

theorem jarW_map (d : ℝ) {X Y : U.Spool P} (f : Mor X Y) :
    ((U.jarW P).eval d).map f = (U.jar P).map _ _
      fun i => ((P i).W.eval d).map ((U.pass P i).map f) := rfl

theorem jarW_down {d e : ℝ} (h : e ≤ d) (X : U.Spool P) :
    (U.jarW P).down h X = (U.jar P).map _ _ fun i => (P i).W.down h (U.pass P i X) := rfl

theorem tendsto_jarW_rank (X : U.Spool P) :
    Tendsto (fun i => (P i).W.rank (U.pass P i X)) U.f (𝓝 ((U.jarW P).rank X)) :=
  U.tendsto_spoolRank P X

/-- Pass matrix sequences to the stepping. -/
def jarMat (X Y : U.Spool P) (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)) :
    (U.jarW P).Mat X Y :=
  (U.jarW P).mkMat (fun d => (U.jar P).map _ _ fun i => (P i).W.coeff (f i) d) (by
    intro d e h
    rw [jarW_down, jarW_down, ← ULPlan.map_seq, ← ULPlan.map_seq]
    exact (U.jar P).map_congr _ _ fun i => (P i).W.coeff_down ..)

theorem coeff_jarMat (X Y : U.Spool P)
    (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)) (d : ℝ) :
    (U.jarW P).coeff (U.jarMat P X Y f) d =
    (U.jar P).map _ _ fun i => (P i).W.coeff (f i) d := rfl

end OAI.NumberTheory.Langlands.UFrame
