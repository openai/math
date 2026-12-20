/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Mill.Bid

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
open Tally Book Book.Label IPred
variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj}

namespace Mill

open scoped Bounds
set_option linter.unusedSectionVars false

variable (z : Mill B X)

/-- The running space of an itinerary: within region D impose a subset P
of the record conditions, according to sample α. -/
def run (D : z.V.Sub) (P : IPred z.I) (α : z.Ω) :=
  D ⊓ strip (fun i => (z.g i (α i)).preimage (z.A i)) P
@[legal] theorem legal_run : Legal z.run := by unfold run; legal

/-- Expected length. -/
def L (D : z.V.Sub) :=
  avg fun α => B.len (z.run D fullP α)
@[legal] theorem legal_L : Legal z.L := by unfold L; legal

@[internal] def skip {I : NSA.Obj.{0}} (i : I) : IPred I :=
  ★(fun k => k ≠ i)

/-- Expected gain from omitting one record. -/
def K (i : z.I) (D : z.V.Sub) :=
  avg (fun α => B.len (z.run D (skip i) α)) - z.L D
@[legal] theorem legal_K : Legal z.K := by unfold K; legal

/-- Covariance correction. -/
def corr (D : z.V.Sub) :=
  Scale.sum fun i => (z.r i / z.T) * z.K i D
@[legal] theorem legal_corr : Legal z.corr := by unfold corr; legal

/-- Corrected expected degree. -/
def R (D : z.V.Sub) :=
  avg (fun α => z.s.d (z.run D fullP α)) - z.corr D
@[legal] theorem legal_R : Legal z.R := by unfold R; legal

/-- Length residual. -/
def Q (U : X.Sub) :=
  z.L (z.focus U) / z.T - z.p * B.len U
@[legal] theorem legal_Q : Legal z.Q := by unfold Q; legal

/-- Degree residual. -/
def F (U : X.Sub) :=
  z.R (z.focus U) / z.T - z.p * z.bid U
@[legal] theorem legal_F : Legal z.F := by unfold F; legal

section
variable (D : z.V.Sub) (P : IPred z.I) (α : z.Ω) (i : z.I)

@[simp] theorem run_empty : z.run D emptyP α = D := by simp [run]
@[simp] theorem run_bot : z.run ⊥ P α = ⊥ := by simp [run]

theorem run_full : z.run D fullP α ≤ z.run D P α :=
  inf_le_inf_left D (le_strip fun _ _ => strip_le (by simp))

theorem run_le : z.run D P α ≤ D := inf_le_left

theorem run_image (h : i ∈ P) :
    (z.g i (α i)).image (z.run D P α) ≤ z.A i :=
  Hom.image_le.mpr (le_trans inf_le_right (strip_le h))

theorem run_more :
    z.run D (plus i P) α = (z.g i (α i)).stop (z.run D P α) (z.A i) := by
  rw [run, run, Hom.stop, strip_plus _ _ _ ?_, inf_assoc]
  legal

theorem run_stop (f : z.V ⟶ₕ X) (U : X.Sub) :
    z.run (f.stop D U) P α = f.stop (z.run D P α) U := by
  simp [Hom.stop, run, inf_right_comm]

theorem run_replace (j) (h : i ∉ P) :
    z.run D P (replace α i j) = z.run D P α := by
  classical
  simp only [run,strip]
  congr 2
  ext1 k
  split
  · rw [replace_other]
    rintro rfl; contradiction
  · rfl

end

theorem cheap_strip {I : NSA.Obj.{0}} [G.Small I] [Nonempty I] {a : B.Label X}
    (sa : a.Solid) (small : G.res (hcard I) ≼ₐ[B.r] 1)
    {U : I → X.Sub} (u : ∀ i, a.Cheap (U i)) (P : IPred I)
    (hu : Legal U := by legal) : a.Cheap (strip U P) :=
  sa.meet small (fun i => by split; exact u i; exact sa.top)

@[simp] theorem not_skip {I : NSA.Obj.{0}} (i : I) : i ∉ skip i := by standardize; simp
@[simp] theorem plus_skip {I : NSA.Obj.{0}} (i : I) : plus i (skip i) = fullP := by
  standardize; ext j; simp; exact em _

@[simp] theorem focus_top : z.focus ⊤ = ⊤ := by simp [focus]

theorem focus_mono : Monotone z.focus :=
  fun _ _ h => Sub.le_meet fun j => le_trans (Sub.meet_le _ j) ((z.f j).preimage_mono h)

@[simp] theorem L_bot : z.L ⊥ = 0 := by simp [L, avg]
@[simp] theorem R_bot : z.R ⊥ = 0 := by simp [R, corr, K, avg]

variable [z.Good]

theorem cheap_run {D} (d : z.s.Cheap D) (P α) : z.s.Cheap (z.run D P α) :=
  z.source.inf d (cheap_strip z.source z.I_mod
    (fun i => z.source.preimage (Good.expand i).solid (Good.record i _) (z.label_A i)) P)

theorem cheap_focus {U} (u : z.a.Cheap U) : z.s.Cheap (z.focus U) :=
  z.source.meet z.J_mod fun j => z.source.preimage z.base (Good.core j) u

theorem Q_bot : z.Q ⊥ = 0 := by simp [Q, Good.separate]

theorem F_bot : z.F ⊥ =ₐ[B.r] 0 := by
  simp only [F, Good.separate, R_bot]
  trop only [z.bid_bot]

theorem len_hit (D P α i) :
    B.len (z.run D P α) - B.len (z.run D (plus i P) α)
    = B.len ((z.g i (α i)).pass (z.run D P α) (z.A i)) - B.len (z.A i) := by
  rw [run_more]
  cash only [B.len_stop_pass (z.g i (α i)) (z.run D P α) (z.A i)]

theorem K_le (i D) : z.K i D ≤ 1 := by
  unfold K L
  focus_sum
  intro α
  have h := z.len_hit D (skip i) α i
  rw [plus_skip] at h
  rw [h]
  exact sub_le_self _ (B.len_nn _)|>.trans (z.len_bounds _).2

theorem corr_le (D) : z.corr D ≤ z.budget := by
  rw [corr, budget, ← z.mass' z.r]
  focus_sum
  intro i
  cash only [z.K_le i D,Good.r_cost i]

end Mill
end OAI.NumberTheory.RankCircuits.MW
