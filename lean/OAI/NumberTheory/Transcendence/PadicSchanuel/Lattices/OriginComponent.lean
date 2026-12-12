module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.PresentationLattice
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Component
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Origin component over the nonarchimedean place

Countable saturation for bounds on directed gaps gives metric completeness.
Mild growth of presentation dimensions and radii permits diagonal selection.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

open ShiftedLattice OAI.Analysis Filter Topology
variable {ι : Type} {W : ValuedEnvironment ι} {d e : Bulk ι} {X Y : Frame ι}

variable [ValuedLatticeLaws]

lemma ValuedLattice.vol_legal (x : ValuedLattice W d X) : vol x ∈ HeightGroup.legal := trim_legal ..

instance (W : ValuedEnvironment ι) (R : Reg ι) : IsOrigin (originₚ W R) where
  vol_mem := ValuedLattice.vol_legal
  vol_origin := vol_originₚ ..
  vol_shift_origin s := by rw [ValuedRegisterLattice.vol_shift, vol_originₚ, zero_add, liftH_ht]

/-- Origin component. -/
abbrev ValuedOriginComponent (W : ValuedEnvironment ι) (R : Reg ι) := Component (originₚ W R)

def valuedComponentOrigin (W : ValuedEnvironment ι) (R : Reg ι) : ValuedOriginComponent W R := .origin _

@[simp] lemma val_valuedComponentOrigin (W : ValuedEnvironment ι) (R : Reg ι) : (valuedComponentOrigin W R).val = originₚ W R := rfl

@[simp] lemma vol_valuedComponentOrigin (W : ValuedEnvironment ι) (R : Reg ι) : vol (valuedComponentOrigin W R) = 0 :=
  Component.vol_origin

variable {R₀ : Reg ι}
instance : TopologicalLattice (ValuedOriginComponent W R₀) := topologicalLattice

/-! ### Slow diagonal extraction -/

section
omit [ValuedLatticeLaws]

open Pace

lemma ValuedPresentation.slow (p : ℕ → ValuedPresentation W d X) :
    W.Slow (fun j => ∃ q : ValuedPresentation W d X, ∀ i, q.pp i = (p (j i)).pp i) :=
  ((slow_mild (fun n => (p n).size)).and (slow_mild (fun n => (p n).rad))).mono
    fun _ h => ⟨⟨_,h.1,h.2⟩,fun _ => rfl⟩

end

/-! ### Closure and completeness -/

/-- Finite precursor of a gap (total, not normalized). -/
def PP.jointGainₚ {A : Type} [Fintype A] [DecidableEq A] (p q : PP A) (b : ValuedVolumeData) : ℝ :=
  (p.merge q 1).totalₚ b - q.totalₚ b

lemma ValuedPresentation.gap_lat (p q : ValuedPresentation W d X) :
    gap p.lat q.lat = trim W.U (fun i => (p.pp i).jointGainₚ (q.pp i) (W.bell i) / d i) := by
  rw [gap, ← ValuedLattice.merge_one, ← merge_lat, vol_lat, vol_lat, vol, vol, ← trim_sub]
  simp [PP.jointGainₚ, sub_div]

lemma ValuedPresentation.closeable (F : ValuedPresentation W d X → Prop)
    (hs : ∀ p : ℕ → ValuedPresentation W d X, (∀ n, F (p n)) →
      W.Slow (fun j => ∃ q : ValuedPresentation W d X, (∀ i, q.pp i = (p (j i)).pp i) ∧ F q)) :
    Closeable (fun x => ∃ p, F p ∧ p.lat = x) := by
  intro x r h
  choose z hz using fun n => (x n).exists_rep
  have h' (n : ℕ) : ∃ p, F p ∧ ∀ m ≤ n,
      gap (z m).lat p.lat ≤ liftH (r m) ∧ gap p.lat (z m).lat ≤ liftH (r m) := by
    obtain ⟨_,⟨p,hp,rfl⟩,hy⟩ := h n
    exact ⟨p,hp,by simpa only [hz]⟩
  choose p hp hg using h'
  simp only [gap_lat] at hg
  have hd := Pace.slow_all_nat (P := W.toPace) fun m =>
    (Pace.slow_liftH ((eventually_ge_atTop m).mono fun n hn => (hg n m hn).1)).and
    (Pace.slow_liftH ((eventually_ge_atTop m).mono fun n hn => (hg n m hn).2))
  obtain ⟨j,_,⟨q,hq,hF⟩,hd⟩ := ((hs p hp).and hd).exists
  refine ⟨q.lat,⟨q,hF,rfl⟩,fun m => ?_⟩
  simpa only [← hz, gap_lat, hq] using hd m

lemma ValuedLattice.closeable : Closeable (fun _ : ValuedLattice W d X => True) := by
  have e : (fun x : ValuedLattice W d X => ∃ p : ValuedPresentation W d X, True ∧ p.lat = x) = (fun _ => True) := by
    ext x
    simp [exists_rep]
  rw [← e]
  exact ValuedPresentation.closeable _ fun p _ => by simpa only [and_true] using ValuedPresentation.slow p

instance : CompleteSpace (ValuedOriginComponent W R₀) := Component.completeSpace ValuedLattice.closeable

-- As in CellCAT.
instance : CAT.Space (ValuedOriginComponent W R₀) := ShiftedLattice.isCAT

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
