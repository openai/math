module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Copy

/-! # Matched dials on a revision -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT

variable {I D ι σ : Type} [Fintype σ] [AddCommGroup D] {M : Machine I}

/-- A calibrated dial and its copy. Literal same tick packets and tags. -/
structure Replica (R : M.Revision) (E : Edict M D ι) (E' : Edict (M.revise R) D ι)
    (d : σ → ℕ) (s : Lab.Stencil σ ι) where
  src : Tuner E d s
  copy : Copy R src.ruler
  twin : Ruler.Twin E.st.U src.ruler copy.ruler
  calibrated : copy.ruler.Calibrated E' s

namespace Replica

variable {R : M.Revision} {E : Edict M D ι} {E' : Edict (M.revise R) D ι}
  {d : σ → ℕ} {s : Lab.Stencil σ ι}

abbrev tgt (r : Replica R E E' d s) : Tuner E' d s :=
  ⟨r.copy.ruler,r.calibrated⟩

lemma of_twin (a : Tuner E d s) {t : Ruler (M.revise R) D _}
    (h : Ruler.Twin E.st.U a.ruler t) (e : t.Calibrated E' s) :
    Nonempty (Replica R E E' d s) := by
  obtain ⟨c,rfl⟩ := Copy.exists_of_twin h
  exact ⟨a,c,h,e⟩

end Replica

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
