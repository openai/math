module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regime
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Expected ordinary yield

Price by physical unit in one folded slot. For a multi-slot word
use the product of these yields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter
open scoped Topology

namespace Schedule

variable {Leg : Type} {c : ClockData Leg} [Fintype Leg]

/-- Nominal RR ratio as a multicolor reading on a word
(to be used for a single slot). Does not include the scanner multiplier. -/
def yield (s : Schedule c) (j : ℕ) (A : Badges) : ℝ :=
  c.nominal (s.reference j) (fun b : A => s.color b.1.col) (fun b => b.1.q)

def harvest (s : Schedule c) (A : Badges) : ℝ :=
  ∏ j ∈ A.slots, s.yield j (A.atSlot j)

variable {s : Schedule c} {A : Badges} {p : ℕ} {ord : ℕ → Bool → List Leg}

lemma Strict.yield_pos (h : s.Strict p ord A) (e : A.Nonempty) (j : ℕ) :
    0 < s.yield j A := by
  apply c.nominal_pos _ fun b => (h _ b.2).1.basic
  have hp (b : A) : 0 < (b.1.q : ℝ) := by exact_mod_cast b.1.pos
  obtain ⟨b,hb⟩ := e
  exact ⟨fun a => (hp a).le, fun hn => (hp ⟨b,hb⟩).not_ge (hn ⟨b,hb⟩)⟩

lemma Strict.harvest_pos (h : s.Strict p ord A) : 0 < s.harvest A := by
  apply Finset.prod_pos
  intro j hj
  apply Strict.yield_pos (p := p) (ord := ord)
  · exact fun _ hb => h _ (Badges.mem_atSlot.mp hb).1
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hj
  exact ⟨b,Badges.mem_atSlot.mpr ⟨hb,he⟩⟩

lemma harvest_eq {j : ℕ} (h : A.slots = {j}) : s.harvest A = s.yield j A := by
  have e : A.atSlot j = A := by
    ext b; rw [Badges.mem_atSlot]
    refine and_iff_left_of_imp fun hb => ?_
    have e : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
    rwa [h, Finset.mem_singleton] at e
  rw [harvest, h, Finset.prod_singleton, e]

variable {I : Type*} {U : UFrame I} {t : I → Schedule c}

lemma Limit.yield {j : ℕ} (h : Schedule.Limit U A t s) (hj : j ∈ A.slots) :
    Tendsto (fun i => (t i).yield j A) U.f (𝓝 (s.yield j A)) := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  have cts : Continuous (fun z : (Leg → ℝ) × (A → c.Color) =>
      c.nominal z.1 z.2 (fun b => b.1.q)) :=
    c.continuous_nominal continuous_fst continuous_snd continuous_const
  let g (s : Schedule c) (b : A) := s.color b.1.col
  have q : Tendsto (fun i => g (t i)) U.f (𝓝 (g s)) :=
    tendsto_pi_nhds.2 fun b => h.color b b.2
  have k := (cts.tendsto _).comp ((h.reference b hb).prodMk_nhds q)
  exact k

lemma Limit.harvest (h : Schedule.Limit U A t s) :
    Tendsto (fun i => (t i).harvest A) U.f (𝓝 (s.harvest A)) := by
  apply tendsto_finsetProd
  intro j hj
  apply Limit.yield (h.mono fun b hb => (Badges.mem_atSlot.mp hb).1)
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image.mpr ⟨_,Badges.mem_atSlot.mpr ⟨hb,e⟩,e⟩

lemma yield_eq (s : Schedule c) (j : ℕ) {f : Face} (h : A.face ⊆ f) :
    s.yield j A =
      c.nominal (s.reference j) (fun b : f => s.color b) (fun b => A.width b) := by
  unfold yield ClockData.nominal
  congr 1
  ext i
  change (∑ b : A, (b.1.q : ℝ) * _) = ∑ d : f, (A.width d : ℝ) * _
  simp only [Badges.width, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

  rw [← Finset.sum_attach A]
  apply Finset.sum_congr rfl
  intro b _
  let d : f := ⟨_, h (Finset.mem_image_of_mem _ b.2)⟩
  rw [Fintype.sum_eq_single d]
  · simp [Badge.width, d]
  · intro e he
    simp [Badge.width, show b.1.col ≠ e from fun k => he (Subtype.ext k.symm)]

end Schedule
end OAI.NumberTheory.Langlands.LatticeModifications
