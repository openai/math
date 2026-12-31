module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Band.TesterBand

/-!
# Tape label simplifications for band cubes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type}

open Cube

lemma Band.Foot.mile {s : Station I} {x} {A : I → Tokens} {m}
    (h : Band.Foot s x A m) : Mile s x A m where
  width := h.width
  allowed := h.allowed
  marked := h.badge.mono fun _ t => ⟨t.1, t.2.1.1⟩
  gate := h.badge.mono fun _ t => t.2.2
  trim := h.trim

lemma Band.fill_gains_drop {n} (Y : Fin n → I → Tokens) (u : Vtx (n+1)) :
    fill (gains Y) u = fill Y (Fin.tail u) := by
  funext i
  ext t
  simp only [fill, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,e,r⟩
    cases j using Fin.cases with
    | zero => simp [gains] at r
    | succ j => exact ⟨j,e,by simpa [gains] using r⟩
  · rintro ⟨j,e,r⟩
    exact ⟨j.succ,e, by simpa [gains] using r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
