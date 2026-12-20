/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Mill.Run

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

/-- Expected cost drop at record. -/
def delta (c : z.V.Sub → G.R) (D : z.V.Sub) (i : z.I) :=
  avg fun α => c (z.run D (past i) α) - c (z.run D (plus i (past i)) α)
@[legal] theorem legal_delta : Legal z.delta := by unfold delta; legal

theorem record_sum (c) (D) (hc : Legal c := by legal) :
    (c D - avg (fun α => c (z.run D fullP α))) / z.T =
    z.M * avg (z.delta c D) := by
  rw [← z.mass (z.delta c D)]
  congr 1
  have t := telescope (fun P => -avg (fun α => c (z.run D P α)))
  simp only [run_empty, neg_sub_neg] at t
  simp only [avg, rexpect_const] at t
  rw [← t]
  unfold delta
  focus_sum
  intro i
  focus_sum
  intro; rfl

/-- Length deficit at core focus. -/
def energy (U : X.Sub) :=
  z.p * B.len U - B.len (z.focus U) / z.T
@[legal] theorem legal_energy : Legal z.energy := by unfold energy; legal

/-- Record step output. -/
def pass (D : z.V.Sub) (i : z.I) (α : z.Ω) :=
  (z.g i (α i)).pass (z.run D (past i) α) (z.A i)
@[legal] theorem legal_pass : Legal z.pass := by unfold pass; legal

variable [z.Good]


theorem Q_energy (U) :
    z.Q U + z.energy U = -(z.M * avg (z.delta B.len (z.focus U))) := by
  rw [← z.record_sum B.len]
  cash only unfold [Q,energy,L]

theorem pass_avg (D i) :
    z.delta B.len D i = avg (fun α => B.len (z.pass D i α)) - B.len (z.A i) := by
  unfold delta
  focus_sum
  intro α; exact z.len_hit ..

theorem delta_up (D i) :
    z.delta B.len D i ≤ 1 - B.len (z.A i) := by
  rw [z.pass_avg]
  focus_sum
  intro α
  exact sub_le_sub (z.len_bounds _).2 le_rfl

theorem delta_lower {U} (u : z.a.Cheap U) (i) :
    B.leak U (z.refCut i) + z.Q U / z.p ≤ₐ[z.b] z.delta B.len (z.focus U) i := by
  let D := z.focus U
  have q : z.Q U / z.p =
      z.L D / z.w - B.len U := by cash only unfold [Q,p]
  rw [q,L,delta,resample i (fun α =>
    B.len (z.run D (past i) α) - B.len (z.run D (plus i (past i)) α))]
  focus_sum
  intro α
  calc
    _ ≤ₐ[z.b] B.leak U (z.refCut i) - B.len U + B.len (z.run D (past i) α) / z.w := by
      trop only [div_le_div_of_nonneg_right (B.len_mono (z.run_full D (past i) α)) z.w_pos.le]
    _ ≤ₐ[z.b] _ := by
      simp only [run_more, run_replace _ _ _ _ _ _ (not_past i), replace_here, Hom.stop, ← leak_inf]
      exact Good.probe i U _ u (z.run_le ..)

theorem energy_top : z.energy ⊤ = 0 := by
  rw [energy, Good.len z, focus_top, Good.width]; cash only unfold [p]

theorem Q_top : z.Q ⊤ = -(z.M * avg (z.delta B.len ⊤)) := by
  simpa [energy_top] using z.Q_energy ⊤

theorem Q_top_size : z.Q ⊤ ≼ₐ[z.b] 1 := by
  have a : avg (z.delta B.len ⊤) ≼ₐ[z.b] 1 := by
    refine avg_grow (fun i => ?_)
    rw [pass_avg]
    obtain ⟨α,β,h⟩ := avg_range (f := fun α => B.len (z.pass ⊤ i α)) (by legal)
    trop only [h,z.len_bounds (z.pass ⊤ i α),z.len_bounds (z.pass ⊤ i β),z.len_bounds (z.A i)]
  trop only [a,z.Q_top]

theorem pass_full (i) :
    avg (fun α => 1 - B.len (z.pass ⊤ i α)) =ₐ[z.b] 0 := by
  have t := z.delta_lower z.base.top i
  rw [focus_top, pass_avg, leak_inf, Good.len z, top_inf_eq] at t
  tally_trop only [t, z.Q_top_size, z.len_A i,
    summed[avg] (fun α => (z.len_bounds (z.pass ⊤ i α)).2)]


/-- Payoff to integrate: interaction less energy. -/
def sale (U : X.Sub) :=
  -z.energy U + z.M * avg (fun i => B.kol U (z.refCut i))
@[legal] theorem legal_sale : Legal z.sale := by unfold sale; legal

theorem Q_sale {U} (u : z.a.Cheap U) :
    (1 + z.M / z.p) * (z.Q U - z.Q ⊤) ≤ₐ[z.b] z.sale U := by
  have k : (z.Q U - z.Q ⊤)/z.p - avg (fun i => B.kol U (z.refCut i)) ≤ₐ[z.b]
      avg (z.delta B.len (z.focus U)) - avg (z.delta B.len ⊤) := by
    focus_sum; intro i
    rw [kol, sub_div]
    trop only [z.delta_lower u i, z.delta_up ⊤ i, z.Q_top_size, z.len_A i,
      B.leak_sup U (z.refCut i)]
  unfold sale
  trop +ring only [k, z.Q_energy U, z.Q_top,
    z.M * ((z.Q U - z.Q ⊤)/z.p - avg (fun i => B.kol U (z.refCut i)) -
      (avg (z.delta B.len (z.focus U)) - avg (z.delta B.len ⊤)))]

end Mill
end OAI.NumberTheory.RankCircuits.MW
