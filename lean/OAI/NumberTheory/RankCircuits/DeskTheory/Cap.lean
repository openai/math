module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Flow (Test)

variable {F : Flow}

/-- In context at given flavor and starts, `t` pays for `x` up to additional
budget `b` in presence of arbitrary other tests. -/
def Cap (c : Flow.Ctx F) (v) (s) (t x) (b : ℝ) :=
  ∀ u, c.Q v s (t+u+x) ≤ c.Q v s (t+u) + b

namespace Cap

variable {c : Flow.Ctx F} {v : Option F.V} {s : c.I → ℝ}
variable {t x y : Test (F.ports v) c.Ω} {a b : ℝ}
variable {α ι : Type}

lemma add_base (h : Cap c v s t x a) (z) : Cap c v s (t+z) x a := by
  intro u
  rw [add_assoc t z u]
  exact h _

lemma chain (h : Cap c v s t x a) (g : Cap c v s (t+x) y b) :
    Cap c v s t (x+y) (a+b) := by
  intro u
  have e := g u
  rw [add_right_comm t x u] at e
  rw [← add_assoc, ← add_assoc]
  exact e.trans (add_le_add (h u) le_rfl)

lemma add (h : Cap c v s t x a) (g : Cap c v s t y b) :
    Cap c v s t (x+y) (a+b) :=
  h.chain (g.add_base _)

lemma zero : Cap c v s t 0 0 := by intro u; simp

lemma sum (I : Finset ι) {x : ι → _} {b : ι → _} (h : ∀ i ∈ I, Cap c v s t (x i) (b i)) :
    Cap c v s t (∑ i ∈ I, x i) (∑ i ∈ I, b i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (t := t))
  | @insert _ _ ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ i => h _ (Finset.mem_insert_of_mem i))

lemma enlarge (h : Cap c v s t x a) (le : a ≤ b) : Cap c v s t x b :=
  fun u => (h u).trans (add_le_add le_rfl le)

variable [F.Laws]

lemma down (h : Cap c v s t x a) (le : y ≤ x) : Cap c v s t y a :=
  fun u => (c.Q_mono v s (add_le_add le_rfl le)).trans (h u)

lemma via (h : Cap c v s t x a) (g : Cap c v s (t+x) y b) : Cap c v s t y (a+b) :=
  (h.chain g).down Test.snd_le

lemma eval (h : Cap c v s 0 x a) : c.Q v s x ≤ a := by simpa using h 0

lemma of_sep [Fintype ι] {d : ℝ} {β : ι → Type}
    (z : ∀ i, c.Ω → β i) (b : ι → ℝ)
    (h : ∀ i, Cap c v s t (Test.exact d (z i)) (b i))
    {f : c.Ω → α} (sep : ∀ j k, (∀ i, z i j = z i k) → f j = f k) :
    Cap c v s t (Test.exact d f) (∑ i, b i) := by
  refine (sum Finset.univ (fun i _ => h i)).down (Test.exact_le.mpr ?_)
  intro j k e
  exact sep j k fun i => e.eq (Test.le_total (fun r => Test.exact d (z r)) i)

lemma via_bits {f : c.Ω → α} {d : ℝ}
    (bit : ∀ g : α → Bool, Cap c v s t (Test.exact d (g ∘ f)) 0) :
    Cap c v s t (Test.exact d f) 0 := by
  classical
  let := Fintype.ofFinite c.Ω
  let g (j : c.Ω) (b : α) := decide (f j = b)
  have sep : ∀ j k, (∀ i, (g i ∘ f) j = (g i ∘ f) k) → f j = f k := by
    intro j k e
    simpa [g] using (e j).symm
  simpa using of_sep (fun i => g i ∘ f) (fun _ => 0) (fun _ => bit _) sep

end Cap

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
