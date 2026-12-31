module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Player

/-!
# Folded virtual lengths and player requests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

variable {n : ℕ} {E I : Type} [DecidableEq I]

/-- A recipe per leg on a single balanced weight table; read torque
strictly positive. -/
structure RecipeSet (Leg : Type) (w : Weights n E I) where
  stroke : Leg → Stroke n E
  recipe : ∀ i, Recipe w (stroke i)
  bal : Balanced w
  positive : ∀ i, 0 < (stroke i).torque w (recipe i).read

namespace RecipeSet

variable {Leg : Type} {w : Weights n E I} (g : RecipeSet Leg w)
  {p m : ℕ} {l : List Leg}

/-- Folded lengths, with one coordinate for each jump, also early
and late per auxiliary. -/
abbrev Lengths (m : ℕ) :=
  ((i : Leg) → (g.recipe i).Jump → ℝ) × (Fin m → ℝ × ℝ)

/-- Relaxed conditions: we just ask strict ordering across legs
and ratio <p within the whole system of leg jumps. Auxiliary lengths
positive and increasing within each panel. -/
structure Band (p : ℕ) (l : List Leg) (h : g.Lengths m) : Prop where
  pos : ∀ i j, 0 < h.1 i j
  order : l.Pairwise fun i i' => ∀ j k, h.1 i j < h.1 i' k
  ratio : ∀ i i' j k, h.1 i j < p * h.1 i' k
  early : ∀ i, 0 < (h.2 i).1
  late : ∀ i, (h.2 i).1 < (h.2 i).2

def onset (h : g.Lengths m) : Leg ⊕ Fin m → ℝ
  | .inl i => h.1 i none
  | .inr i => (h.2 i).1

lemma continuous_onset (i : Leg ⊕ Fin m) : Continuous (fun h => g.onset h i) := by
  cases i <;> unfold onset <;> fun_prop

lemma onset_pos {h : g.Lengths m} (hh : g.Band p l h) :
    ∀ i, 0 < g.onset h i
  | .inl i => hh.pos i _
  | .inr i => hh.early i

variable [Fintype I]

/-- Signed to use with `widthPart`. -/
def pitch (h : g.Lengths m) : Leg ⊕ Fin m → ℝ
  | .inl i => ∑ j, ((g.recipe i).rate j : ℝ) * h.1 i j
  | .inr i => (h.2 i).2 - (h.2 i).1

lemma continuous_pitch : Continuous (g.pitch (m := m)) := by
  rw [continuous_pi_iff]
  rintro (i|i) <;> unfold pitch <;> fun_prop

lemma mass :
    ∃ B : ℤ, 0 < B ∧ ∀ i, ∑ j, (g.recipe i).rate j = B := by
  cases isEmpty_or_nonempty Leg
  · exact ⟨_,zero_lt_one, isEmptyElim⟩
  next h =>
    obtain ⟨i⟩ := h
    exact ⟨_, (g.recipe i).moment_pos g.bal (g.positive i), fun k =>
      ((g.recipe k).total_rate g.bal).trans ((g.stroke k).moment_common g.bal _)⟩

variable (c : ClockData Leg)

lemma pitch_range {h : g.Lengths c.auxN} (hh : g.Band p l h) :
    c.PitchRange p l (g.pitch h) := by
  obtain ⟨B,hB,total⟩ := g.mass
  refine ClockData.pitch_weighted (fun i j => ((g.recipe i).rate j : ℝ)) h.1 1 B
    ?_ ?_ (by exact_mod_cast hB) zero_lt_one hh.pos hh.order hh.ratio
    (fun _ => (one_mul _).symm) (fun i => sub_pos.mpr (hh.late i))
  · intro i j
    exact_mod_cast (g.recipe i).rate_nonneg g.bal (g.positive i).le j
  · intro i
    exact_mod_cast total i

variable [Fintype Leg]

def request (h : g.Lengths c.auxN) : Request c :=
  (g.pitch h, ∏ i, g.onset h i ^ c.dim i)

lemma legit {h : g.Lengths c.auxN} (hh : g.Band p l h) :
    Legit c p l (g.request c h) :=
  ⟨g.pitch_range c hh, c.product_pos _ (g.onset_pos hh), c.product_one _⟩

lemma continuous_request : Continuous (g.request c) :=
  g.continuous_pitch.prodMk (continuous_finsetProd _ (fun i _ => (g.continuous_onset i).pow _))

lemma compact_request {K : Set (g.Lengths c.auxN)} (hc : IsCompact K)
    (hb : ∀ h ∈ K, g.Band p l h) :
    IsCompact (g.request c '' K) ∧ ∀ d ∈ g.request c '' K, Legit c p l d := by
  refine ⟨hc.image (g.continuous_request c), ?_⟩
  rintro _ ⟨h,hh,rfl⟩
  exact g.legit c (hb h hh)

end RecipeSet

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
