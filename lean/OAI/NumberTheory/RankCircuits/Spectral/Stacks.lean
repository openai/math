module

public import OAI.NumberTheory.RankCircuits.Spectral.Fund

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {K X I J C : Type*}

/-- Cards over ℂ of a book over K. -/
def sheets (φ : K → ℂ) (d : I → X → K) :=
  cards (fun i => φ ∘ d i)

section
variable [Zero K] [One K]

open Classical in
/-- Book spanning color scalars. -/
def patches (K : Type*) [Zero K] [One K] (c : X → C) (x y : X) : K :=
  if c y = c x then 1 else 0

/-- Index all lanes; no need for the color set itself to be finite. -/
theorem pull_le_sheets [Finite X] (φ : K → ℂ) (one : φ 1 = 1) (zero : φ 0 = 0)
    (c : X → C) : pull c ⊤ ≤ sheets φ (patches K c) := by
  classical
  let := Fintype.ofFinite X
  intro u hu
  rcases mem_pull.mp hu with ⟨f,-,rfl⟩
  choose rep hr using fun z : Set.range c => z.property
  have e : (fun y => f (c y)) =
      ∑ z : Set.range c, f z • (φ ∘ patches K c (rep z)) := by
    funext y
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (⟨c y,Set.mem_range_self y⟩ : Set.range c)
      (Finset.mem_univ _)]
    · simp [patches,hr,one]
    · intro z _ ne
      have : c y ≠ z := fun e => ne (Subtype.ext e.symm)
      simp [patches,hr,this,zero]
  rw [e]; exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (mem_cards _ _)

end

variable [Field K] (φ : K →+* ℂ)

def overlays (d : I → X → K) (e : J → X → K) (p : I × J) : X → K :=
  d p.1 * e p.2

theorem sheets_overlays (d : I → X → K) (e : J → X → K) :
    sheets φ (overlays d e) = sheets φ d * sheets φ e := by
  unfold sheets
  rw [cards_mul]
  congr 1; funext p x
  exact map_mul _ _ _

theorem cell_pow_le_sheets (u : X → K) (n : ℕ) :
    cell (φ ∘ u) ^ n ≤ sheets φ (fun i : Fin (n+1) => u^i.val) := by
  refine (cell_pow_le ..).trans_eq ?_
  unfold sheets; congr 1; funext i x
  exact (map_pow φ _ _).symm

theorem cell_pair_le_sheets (u v : X → K) (n : ℕ) :
    (cell (φ ∘ u) ⊔ cell (φ ∘ v)) ^ n ≤
      sheets φ (fun p : PairBound n => u ^ p.val.1.val * v ^ p.val.2.val) := by
  refine (cell_pair_pow_le ..).trans_eq ?_
  unfold sheets; congr 1; funext p x
  simp

end OAI.NumberTheory.RankCircuits.Spectral
