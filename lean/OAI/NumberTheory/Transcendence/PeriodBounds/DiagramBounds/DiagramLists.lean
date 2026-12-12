module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Disk
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Diagram

/-!
# Lists of diagrams

The word "prefix" in §10.1 of *Arithmetic estimates* occurs because the label maps might
only be defined over the data field at scale k on the available prefixes.
We state the comparison even without field-of-definition condition.
When available prefixes are given too, just retain the common part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Filter Topology

/-- The parameters fixed within one list (or for one application of K3prep). -/
structure Format where
  C : ℝ
  N : ℕ
  βlo : ℝ
  βhi : ℝ

/-- Admits the given height exponent. In particular includes all
`7/10 < βlo ≤ βhi < 1` satisfying the manuscript's height inequality. -/
structure Format.Valid (f : Format) (α : ℝ) : Prop where
  pos : 0 < f.C
  lo : 7/10 < f.βlo
  sane : f.βlo ≤ f.βhi
  hi : f.βhi < 1
  gap : 1 + α < 2 * f.βlo

variable [Digit] {B ι : Type} (I : B → Type) (R : ι → B → ℕ → Type)

/-- One list. -/
structure Shelf where
  fmt : Format
  row : ℕ → ∀ i, Diagram I (R i)

variable {I R}

structure Diagram.Fits {R' : B → ℕ → Type} (f : Format) (k : ℝ)
    (d : Diagram I R') : Prop where
  β : d.β ∈ Set.Icc f.βlo f.βhi
  src : d.plate.src.Fits f.N k

variable (l : Filter ι)

structure Shelf.Valid (k : ι → ℝ) (α : ℝ) (s : Shelf I R) : Prop where
  fmt : s.fmt.Valid α
  fits (n) : ∀ᶠ i in l, (s.row n i).Fits s.fmt (k i)

variable (T : ℝ) (k : ι → ℝ) {A A' : ι → Arena}

/-- The specialized measurements agree at any diagrams taken
from the prefix at the given geometry. `song` is to give the sources
at input (s,θ) for this list's radius parameter C. -/
def Shelf.Agrees (s : Shelf I R) (bound : ι → ℕ)
    (song : ∀ i, ℂ → ℝ → BlockStates I (R i) (A i))
    (song' : ∀ i, ℂ → ℝ → BlockStates I (R i) (A' i)) : Prop :=
  ∀ d : ∀ i, Diagram I (R i), (∀ᶠ i in l, ∃ n < bound i, d i = s.row n i) →
    ∀ {h h' : ℝ}, 0 < h → 0 < h' →
    ∀ Y Y',
      SpecDisk l T k (fun i => k i ^ (d i).β) h
        (fun i z θ => (d i).sample T (song i z θ)) Y →
      SpecDisk l T k (fun i => k i ^ (d i).β) h'
        (fun i z θ => (d i).sample T (song' i z θ)) Y' →
      Tendsto (fun i => (d i).cost (k i) (Y i 0) - (d i).cost (k i) (Y' i 0)) l (𝓝 0)

variable {l T k}

lemma Shelf.Agrees.mono {s : Shelf I R} {bound bound' : ι → ℕ}
    {song : ∀ i, ℂ → ℝ → BlockStates I (R i) (A i)}
    {song' : ∀ i, ℂ → ℝ → BlockStates I (R i) (A' i)}
    (h : s.Agrees l T k bound song song')
    (le : ∀ᶠ i in l, bound' i ≤ bound i) :
    s.Agrees l T k bound' song song' := by
  intro d hd
  apply h d
  filter_upwards [hd, le] with i he hl
  obtain ⟨n, hn, hn'⟩ := he
  exact ⟨n, hn.trans_le hl, hn'⟩

omit [Digit] in
/-- Retention with an availability limit. -/
lemma retain_prefix {bound avail : ι → ℕ}
    (hb : Tendsto bound l atTop) (ha : Tendsto avail l atTop) :
    ∃ c : ι → ℕ, c ≤ avail ∧ Tendsto c l atTop ∧ ∀ᶠ i in l, c i ≤ bound i :=
  ⟨avail ⊓ bound, inf_le_left, tendsto_inf_atTop l ha hb, .of_forall fun _ => min_le_right ..⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
