module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof

/-!
# Calendar

Inductive: Over epochs `e`, each with its own years `t`, stretch
the calendar by arbitrarily many reruns (`d`) per epoch, then work on
the whole stretched program year by year. In particular both splits
`byRow` (years) and `byEpoch` (reruns and years) are available.

This matters at the Era renewal pitch. The ensemble estimates for
delta cohorts and mono-slot prices come directly from reruns, uniformly
and with cube tests earned at that rerun; but issuing a movement also
requires earning the movement fee in the Era unary office itself.
That is a **flat** guarantee already, after collecting reruns inside each
epoch, so here we need a direct outer assembly.

Year station, lamp inputs chosen literally (avoid transport). All Year
ports use the same epoch frames/cadence. The months and their reruns
might themselves be aggregates etc.; irrelevant to this ABI.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter
open scoped Ac Topology

structure Calendar where
  E : Type
  T : E → Type
  V : UFrame E
  J : E → UFrame ℕ
  W (e) : UFrame (T e)
  M (e) : Machine (T e)
  v (e) : Viewer (M e)

namespace Calendar
variable (C : Calendar)

abbrev Row := Σ _ : C.E, ℕ
abbrev frame : UFrame C.Row := C.V.bind C.J

abbrev Year := Σ j : C.Row, C.T j.1
abbrev U : UFrame C.Year := C.frame.bind (fun j => C.W j.1)

abbrev year (e) (d : ℕ) (t : C.T e) : C.Year := ⟨⟨e,d⟩,t⟩

abbrev proj : C.frame.Reindex C.V := C.V.bindFst C.J

abbrev replay : (C.frame.bind (fun j => C.W j.1)).Reindex C.U := .id _

abbrev byRow : Woof C.Year C.frame (fun j => C.T j.1) :=
  .sigma C.frame (fun j => C.W j.1)

lemma row_holds : C.byRow.Holds C.U :=
  Woof.sigma_holds (U := C.frame) (fun j => C.W j.1)

lemma row_collects : C.byRow.Collects :=
  Woof.sigma_collects (U := C.frame) (fun j => C.W j.1)

def byEpoch : Woof C.Year C.V (fun e => Course.Year (C.T e)) where
  inner e := (C.J e).bind (fun _ => C.W e)
  toYear e p := C.year e p.1 p.2

lemma epoch_holds : C.byEpoch.Holds C.U := by
  constructor
  intro P
  rw [C.row_holds.iff, C.V.eventually_bind]
  exact eventually_congr (.of_forall fun e =>
    ((C.J e).eventually_bind (T := fun _ => C.W e) (P := fun p => P (C.byEpoch.toYear e p))).symm)

lemma epoch_collects : C.byEpoch.Collects :=
  C.byEpoch.collects_of_inverse (fun i => ⟨i.1.1, i.1.2, i.2⟩) <|
    .of_forall fun _ => .of_forall fun _ => rfl

def machine : Machine C.Year where
  bench i := (C.M i.1.1).bench i.2
  R i := (C.M i.1.1).R i.2
  Mask i := (C.M i.1.1).Mask i.2

def viewer : Viewer C.machine where
  lamp i := (C.v i.1.1).lamp i.2
  mask i := (C.v i.1.1).mask i.2

def torch (k : ∀ e, Plate (C.v e).lamp) : Plate C.viewer.lamp :=
  fun i => (k i.1.1).cut i.2

structure Track where
  F : Face
  pad : ℚ := 0
  batch : ℕ := 0
  K (e) : C.T e → Kit
  s (e) : C.T e → Scale
  starts (e) : C.T e → Tokens → Prop := fun _ => Tokens.Steps

variable {C}

def Track.row (a : C.Track) (e) : Station (C.T e) where
  U := C.W e
  K := a.K e
  s := a.s e
  F := a.F
  pad := a.pad
  batch := a.batch
  trim := RoleSpare (C.W e)
  starts := a.starts e

def Track.era (a : C.Track) : Station C.Year where
  U := C.U
  K i := a.K i.1.1 i.2
  s i := a.s i.1.1 i.2
  F := a.F
  pad := a.pad
  batch := a.batch
  trim := RoleSpare C.U
  starts i := a.starts i.1.1 i.2

end Calendar

theorem weighted_zero {I : Type} {F : Filter I} {c : ℝ} {w : I → ℝ} (f : I → ℝ)
    (lim : Tendsto w F (𝓝 c)) (pos : ∀ i, 0 ≤ f i)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, f i ≤ ε * w i) :
    Tendsto f F (𝓝 0) := by
  let b := |c| + 1
  have bp : 0 < b := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have cb : c < b := (le_abs_self _).trans_lt (lt_add_one _)
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [lim.eventually (gt_mem_nhds cb), small (ε / b) (div_pos p bp)] with i l h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos i)]
  exact h.trans_lt ((mul_lt_mul_of_pos_left l (div_pos p bp)).trans_eq
    (div_mul_cancel₀ ε bp.ne'))

theorem weighted_close {I : Type} {F : Filter I} {c r : ℝ} {w g : I → ℝ} (f : I → ℝ)
    (lim : Tendsto w F (𝓝 c)) (glim : Tendsto g F (𝓝 r))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, |f i - g i| ≤ ε * w i) :
    Tendsto f F (𝓝 r) := by
  have d := weighted_zero (fun i => |f i - g i|) lim (fun _ => abs_nonneg _) small
  refine glim.congr_dist ?_
  exact d.congr fun i => (dist_comm (g i) (f i)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
