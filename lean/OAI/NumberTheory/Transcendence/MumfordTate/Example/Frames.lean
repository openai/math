module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Align
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Witness
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Classes
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightOps

/-!
# Alignment for Gm paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open Cell Geo Groups

/-- Relative dlog compatibility inputs. -/
class DlogTheory : Prop extends ArchTheory, LogComparison where
  dlog_F (k ι : Type) [Field k] [Finite ι] (marks : ι → kˣ) :
    dlogRel marks ∈ (cell marks).FD 1 1
  dlog_period (k ι : Type) [Field k] [Finite ι]
    (s : k →+* ℂ) (marks : ι → kˣ) (L : Choice s marks) (j) :
    L.eval j ((cell marks).period s 1 (dlogRel marks)) = row L.logs j

variable [DlogTheory]
variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {s : k →+* ℂ} {marks : ι → kˣ}
variable {L : Choice s marks} {r : (cell marks).Frames s 1 (Option ι)}

lemma Choice.Witness.weight (h : L.Witness r) (a) :
    (cell marks).period s 1 (r.d a) ∈ (cell marks).W s ℂ 1 (2 * (matrix L.logs).deg a) := by
  cases a with
  | none =>
    rw [Cell.W_twice_degree]
    · exact Submodule.mem_top
    · rintro (_|_)
      · exact zero_le_one (α := ℤ)
      · exact le_rfl
  | some i =>
    obtain ⟨η,_,he⟩ := h.boundary i
    rw [he, Cell.period_δD]
    apply Cell.δB_mem_W
    rw [Cell.W_twice_degree]
    · exact Submodule.mem_top
    · intro; exact le_rfl

lemma Choice.Witness.hodge (h : L.Witness r) (a) :
    (cell marks).period s 1 (r.d a) ∈ (cell marks).F s 1 ((matrix L.logs).deg a) := by
  cases a with
  | none =>
    rw [h.dlog]
    exact Cell.period_mem_F _ _ _ (DlogTheory.dlog_F ..)
  | some i =>
    rw [Cell.F_eq_top]
    · exact Submodule.mem_top
    · exact le_rfl

theorem Choice.exists_frames (L : Choice s marks) :
    ∃ r : (cell marks).Frames s 1 (Option ι),
      L.Witness r ∧ r.hsys.dual = system L.logs := by
  obtain ⟨r,hw,hp⟩ := L.exists_witness (DlogTheory.dlog_period k ι s marks L)
  exact ⟨r,hw,(matrix L.logs).align_frames_dual r hp hw.weight hw.hodge⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Example
