module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Realize
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Enlarge
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Finite representatives for acting coefficients

At any stage the projected coefficient belongs to the stack
over every sufficiently large finite sample.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open MT Filter

variable {p : ℕ} [Fact p.Prime]
variable {k l : ℕ} {j : ℤ} {A C : Sample p 1}

/-- b represents x at this stage, in this finite stack. -/
def Entry (x : AinfC p) (j : ℤ) (A : Sample p 1) (b : Stack p l A) : Prop :=
  Stack.map p l A.embed b = proj p l j x

theorem mem_eventually (x : Ball p 1) :
    ∀ᶠ A : Sample p 1 in atTop, x ∈ A := by
  obtain ⟨C,h⟩ := Sample.exists_cover (Set.finite_singleton x)
  exact (eventually_ge_atTop C).mono fun _ h' => h' (h x rfl)

theorem entry_eventually (l : ℕ) (x : AinfC p) (j : ℤ) :
    ∀ᶠ A : Sample p 1 in atTop, ∃ b : Stack p l A, Entry x j A b := by
  let z := proj p l j x
  filter_upwards [eventually_all.mpr fun i => mem_eventually (z.coeff i)] with A h
  choose b hb using fun i => (A.mem_iff _).mp (h i)
  refine ⟨Stack.mk p b, Stack.ext fun i => ?_⟩
  rw [Stack.coeff_map, Stack.coeff_mk, hb]

namespace Entry

theorem zero (j : ℤ) (A : Sample p 1) (l : ℕ) : Entry 0 j A (0 : Stack p l A) := by
  simp [Entry]

theorem one (j : ℤ) (A : Sample p 1) (l : ℕ) : Entry 1 j A (1 : Stack p l A) := by
  simp [Entry]

variable {x y : AinfC p} {b c : Stack p l A}

theorem unique (hb : Entry x j A b) (hc : Entry x j A c) : b = c :=
  Stack.map_injective _ _ A.injective (hb.trans hc.symm)

theorem add (hb : Entry x j A b) (hc : Entry y j A c) : Entry (x+y) j A (b+c) := by
  rw [Entry, map_add, map_add, hb, hc]

theorem mul (hb : Entry x j A b) (hc : Entry y j A c) : Entry (x*y) j A (b*c) := by
  rw [Entry, map_mul, map_mul, hb, hc]

theorem incl (hb : Entry x j A b) (h : A ≤ C) :
    Entry x j C (Stack.map p l (Sample.incl h) b) := by
  rw [Entry, ← Stack.map_comp]
  exact hb

theorem trunc (hb : Entry x j A b) (h : k ≤ l) : Entry x j A (Stack.trunc h b) := by
  rw [Entry, ← Stack.trunc_map, hb, trunc_proj]

theorem frob (n : ℕ) (hb : Entry x (j+n) A b) :
    Entry x j A (Stack.map p l (iterateFrobenius A p n) b) := by
  have e : A.embed.comp (iterateFrobenius A p n) =
      (iterateFrobenius (Ball p 1) p n).comp A.embed := by
    ext; simp [iterateFrobenius_def]
  rw [Entry, ← Stack.map_comp, e, Stack.map_comp, hb, iterate_proj, add_sub_cancel_right]

theorem teich (x : unitBall (Tilt p (Cp p))) (a : A)
    (ha : Ball.proj p 1 (root p j x) = A.embed a) (l : ℕ) :
    Entry (WittVector.teichmuller p x) j A (Stack.teich p l a) := by
  rw [Entry, Stack.map_teich, proj_teich, ha]

end Entry

theorem root_surj (p : ℕ) [Fact p.Prime] (j : ℤ) : Function.Surjective (root p j) := by
  intro b
  obtain ⟨x,hx⟩ := Tilt.surjective_sharp (p := p) b.val
  have h : ‖x‖ ≤ 1 := by rw [← Tilt.norm_sharp, hx]; exact b.2
  obtain ⟨a,ha⟩ := ((AG.pfrobEquiv (unitBall (Tilt p (Cp p))) p) ^ (-j)).surjective ⟨x,h⟩
  refine ⟨a, ?_⟩
  rw [root, ha]
  exact Subtype.ext hx

theorem proj_surj (p : ℕ) [Fact p.Prime] (l : ℕ) (j : ℤ) :
    Function.Surjective (proj p l j) := by
  intro y
  choose x hx using fun i => ((Ball.surj p 1).comp (root_surj p j)) (y.coeff i)
  obtain ⟨z,hz⟩ := Stack.surj p l (Stack.mk p x)
  refine ⟨z, Stack.ext fun i => ?_⟩
  rw [coeff_proj, ← Stack.coeff_of p l z i, hz, Stack.coeff_mk]
  exact hx i

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
