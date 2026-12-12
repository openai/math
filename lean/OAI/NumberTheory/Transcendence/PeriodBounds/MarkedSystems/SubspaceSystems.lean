module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConjugateCriterion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking

/-!
# From compatible subspaces to panels

Allows specification in coordinates, for example:
choose a matrix of de Rham columns and
a full-column-rank matrix of Betti columns (same column index),
identifying the same subspace under comparison
at each mark. If this gives a subspace in both HodgeSystem realizations, there
is a Panel with these coordinates realizing that subspace.

`FramedSubsystems` packages for assembly; not intended as an additional
hypothesis. Uses earlier work as throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix Groups

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
  {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]

/-- Columns spanning the indicated subspace under comparison. -/
def Panel.Spans (X : Panel p H n) (S : Submodule ℂ (n → ℂ))
    (M : Matrix n m H.A) : Prop :=
  ∀ s, glSub (X.P s) (M.map (H.eval s)).mulVecLin.range = S

def Panel.Spanned (X : Panel p H n) (S : Submodule ℂ (n → ℂ)) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (M : Matrix n m H.A), X.Spans S M

local notation "η" => algebraMap ℚ ℂ

class FramedSubsystems : Prop where
  framed {p : ℕ} [Fact p.Prime] {H : Hall}
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : Panel p H n}
    {b : Matrix n m ℚ} (hb : Function.Injective b.mulVec)
    (h : X.IsSub (b.map η).mulVecLin.range)
    {M : Matrix n m H.A} (hM : X.Spans (b.map η).mulVecLin.range M) :
    ∃ (Y : Panel p H m) (i : Y.Map X), i.β = b ∧ i.dR = M
  realizedByMono {p : ℕ} [Fact p.Prime] {H : Hall}
    {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel p H n}
    {S : Submodule ℂ (n → ℂ)}
    (h : X.IsSub S) (v : X.Spanned S) :
    Around H (fun f => (X.pull f).RealizedByMono S)

lemma HodgeSystem.Map.shift_intertwines {X : HodgeSystem p H n} [DecidableEq m] {Y : HodgeSystem p H m}
    (i : X.Map Y) (s t) (e) :
    (Y.shift s t e).val * i.β = i.β * (X.shift s t e).val := by
  apply Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective
  have := i.ar s t (H.dock e)
  rw [Y.tr_dock,X.tr_dock] at this
  dsimp only
  rw [Matrix.map_mul,Matrix.map_mul]
  exact this

namespace Panel

variable {X : Panel p H n} {S : Submodule ℂ (n → ℂ)}

lemma Spans.pull {M : Matrix n m H.A} (h : X.Spans S M) (f : Pass J H) :
    (X.pull f).Spans S (M.map f.ψ) := fun t => by
  rw [pull_P, f.eval_matrix, h]

lemma Spans.rank {M : Matrix n m H.A} (h : X.Spans S M) (s) :
    (M.map (H.eval s)).rank = Module.finrank ℂ S := by
  rw [← h s, finrank_glSub]; rfl

lemma Map.spans [DecidableEq m] {Y : Panel p H m} (i : Y.Map X) :
    X.Spans (i.β.map η).mulVecLin.range i.dR :=
  fun s => msq_glSub_range (i.comm s).symm

lemma RealizedByMono.spanned (h : X.RealizedByMono S) : X.Spanned S := by
  obtain ⟨_,_,_,_,i,-,rfl⟩ := h
  exact ⟨_,_,_,i.spans⟩

end Panel
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
