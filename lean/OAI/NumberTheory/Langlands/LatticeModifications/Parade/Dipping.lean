module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Sway
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Dipping into a reserve

For estimates through boxed prices where we have horizontal
silence (a wage-rig, annual bare, or width bare venue).
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open Lab Wall Film

variable {R : Roster} {S : Shape R} {σ ι : Type} [Finite σ] [Finite ι]
  {Q : Counter S σ} {y u : σ → ℝ} {δ : ℝ}

theorem dip {L : Lab ι} {C : TriCat} {P : L.Chart C} {d : ℕ} {p : Route σ ι}
    (s : Swivel Q y u δ) (h : P.Bench d) (g : p.Safe (orthant σ) L)
    (silent : ∀ w, Q.desk.trivialOn Q.desk.top (Q.hor w) → P.Silent (p.vec w))
    {r z x l m a} (b : Box L (p.vec y) r z x l m a) :
    ∃ z', Box L (p.vec u) r z' x l (2*m+1) ((δ/2)*a) ∧ P.fare z = P.fare z' := by
  obtain ⟨hd,sd,hu,v,hv,t⟩ := s
  have lv : L.Le (δ • p.vec u) (p.vec v) := by
    rw [← map_smul]
    exact g.le (orthant_nn.mpr (sub_nonneg.mpr hv))
  have bv := ((g.nn (orthant_nn.mpr hu)).smul hd.le).mono lv
  have w := sway_box b bv hd sd lv
  refine ⟨_,w,Chart.Quiet.fare ?_ h b.ok w.ok⟩
  rw [sway, add_sub_cancel_left, map_smul, ← map_sub]
  exact (Chart.Quiet.ic_of_silent (silent _ t)).real_smul _

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
