module

public import OAI.NumberTheory.Langlands.Search.Params

/-!
# Search shift window

The continuous-translation range [0,1] is sampled on a uniform mesh of pitch
`1 / (B^8 T^2)`. Small gaps are omitted between bins, and a discarded strip on
each side leaves a common core in all translated ranges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

abbrev Bin (n : ℕ) := Fin (B n - 2)

def ticks (g n : ℕ) : ℕ := (B n - 1) * B n ^ 6 * T g n ^ 2

abbrev Tick (g n : ℕ) := Fin (ticks g n)

/-- Index of the retained shift samples. -/
abbrev Win (g n : ℕ) := Bin n × Tick g n

def pitch (g n : ℕ) : ℝ :=
  1 / ((B n : ℝ) ^ 8 * (T g n : ℝ) ^ 2)

def offset (g n : ℕ) (s : Win g n) : ℝ :=
  (s.1.val + 1 : ℝ) / B n + s.2.val * pitch g n

def overlap (g n : ℕ) (s t : Win g n) : ℝ :=
  1 - |offset g n s - offset g n t|

/-- Target in standard deviations. -/
def target (g n : ℕ) (z : ℝ) : ℝ :=
  T g n + z / (T g n : ℝ)

/-- Target in score units. -/
def high (g n : ℕ) (z : ℝ) : ℝ :=
  (2 / (g + 3 : ℝ)) * (1 + z / (T g n : ℝ) ^ 2)

end OAI.NumberTheory.Langlands.Search
