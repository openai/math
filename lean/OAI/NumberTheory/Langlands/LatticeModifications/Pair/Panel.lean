module

public import OAI.NumberTheory.Langlands.Format
public import OAI.NumberTheory.Langlands.Probe.Koszul

/-!
# Panels: discrete formats on integer probe grids

Each label stands for a finite sum of points (including multiplicities).
The labels include single-point and box labels; for test terms we allow
selection of *any* set of cube vertices. This is convenient for
zero-padded Koszul tests with all labels still in a finite type.

Panels have all labels reachable from the left box.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

variable {ι : Type}

/-- Shape of a finite positive grid. -/
structure Panel (d : ι → ℕ) where
  lo : ι → ℤ
  hi : ι → ℤ
  fits : ∀ i, lo i + (d i : ℤ) ≤ hi i

/-- Auxiliary budget for panel estimates. -/
structure Budget where
  repeatBox : ℕ
  depth : ℕ
  K : ℝ

namespace Panel

variable {d : ι → ℕ} (p : Panel d)

abbrev Point := {x : ι → ℤ // ∀ i, p.lo i ≤ x i ∧ x i ≤ p.hi i}

abbrev L := {x : p.Point // ∀ i, x.val i ≤ p.lo i + (d i : ℤ)}

abbrev R := {x : p.Point // ∀ i, p.hi i ≤ x.val i + (d i : ℤ)}

instance [Finite ι] : Finite p.Point :=
  Finite.of_injective
    (fun (x : p.Point) i => (⟨x.val i, x.property i⟩ : Set.Icc (p.lo i) (p.hi i)))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

@[ext] structure Test where
  x : p.Point
  i : ι
  fits : x.val i + (d i : ℤ) + 1 ≤ p.hi i

instance [Finite ι] : Finite p.Test :=
  Finite.of_injective (fun (t : p.Test) => (t.x, t.i))
    (fun _ _ h => Test.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

variable {p}

namespace Test

variable (t : p.Test)

abbrev size := d t.i + 1
abbrev Cube := Fin t.size → Bool

def wt (s : t.Cube) : ℕ := ∑ j, if s j then 1 else 0

theorem wt_le (s : t.Cube) : t.wt s ≤ t.size := by
  calc
    _ ≤ ∑ _ : Fin t.size, (1:ℕ) :=
      Finset.sum_le_sum fun j _ => by cases s j <;> simp
    _ = _ := by simp

theorem wt_top : t.wt (fun _ => true) = t.size := by simp [wt]

theorem level (s : t.Cube) :
    Probe.Koszul.level d t.x.val t.i 1 s = t.x.val + Probe.axis t.i (t.wt s : ℤ) := by
  have e : (∑ j, Probe.Koszul.weight d t.i (1:ℤ) s j) = t.wt s := by
    simp [Probe.Koszul.weight, wt]
  rw [Probe.Koszul.level, e]

/-- Points of the cube. -/
def point (s : t.Cube) : p.Point := ⟨Probe.Koszul.level d t.x.val t.i 1 s, by
  intro j
  have a := t.x.property j
  rcases eq_or_ne j t.i with rfl | h
  · rw [t.level, Pi.add_apply, Probe.axis_here]
    have hwt : t.wt s ≤ d t.i + 1 := t.wt_le s
    have := t.fits
    omega
  · simpa [Probe.Koszul.level, h]⟩

theorem point_val (s : t.Cube) :
    (t.point s).val = t.x.val + Probe.axis t.i (t.wt s : ℤ) :=
  t.level s

end Test

variable (p)

theorem either_L (y : p.Point) :
    (∀ i, y.val i ≤ p.lo i + (d i : ℤ)) ∨
      ∃ t : p.Test, t.point (fun _ => true) = y := by
  classical
  refine or_iff_not_imp_left.mpr fun hlo => ?_
  push Not at hlo
  obtain ⟨i, hi⟩ := hlo
  let x : p.Point := ⟨y.val - Probe.axis i ((d i : ℤ)+1), by
    intro j
    have := y.property j
    rcases eq_or_ne j i with rfl | h
    · rw [Pi.sub_apply, Probe.axis_here]; omega
    · simpa [h]⟩
  let t : p.Test := ⟨x, i, by simp [x]; have := y.property i; omega⟩
  exact ⟨t, Subtype.ext (by simp [Test.point_val, Test.wt_top, Test.size, x, t])⟩

/-- Propagate a predicate from L to the whole panel by the last-vertex rule. -/
theorem propagate [Finite ι] (P : p.Point → Prop)
    (base : ∀ x : p.L, P x.val)
    (step : ∀ t : p.Test, (∀ s, t.wt s < t.size → P (t.point s)) →
      P (t.point (fun _ => true))) (y : p.Point) : P y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases p.either_L y with h|⟨t, rfl⟩
    · exact base ⟨y, h⟩
    refine step t fun s hs => ih _ ?_
    change (t.point s).val < (t.point _).val
    rw [t.point_val, t.point_val, t.wt_top]
    constructor
    · intro j
      rcases eq_or_ne j t.i with rfl | h
      · simp only [Pi.add_apply, Probe.axis_here]
        omega
      · simp [h]
    · intro h
      have e := h t.i
      simp only [Pi.add_apply, Probe.axis_here] at e
      omega

/-- Labels: an atom at any point, left or right box, and sums over arbitrary subsets
of test cubes. -/
inductive Label
  | atom (x : p.Point)
  | box
  | right
  | part (t : p.Test) (s : Set t.Cube)

instance [Finite ι] : Finite p.Label := by
  let f : p.Point ⊕ Bool ⊕ (Σ t : p.Test, Set t.Cube) → p.Label
    | .inl x => .atom x
    | .inr (.inl false) => .box
    | .inr (.inl true) => .right
    | .inr (.inr ⟨t, s⟩) => .part t s
  refine Finite.of_surjective f ?_
  intro l
  cases l
  · exact ⟨.inl _, rfl⟩
  · exact ⟨.inr (.inl false), rfl⟩
  · exact ⟨.inr (.inl true), rfl⟩
  · exact ⟨.inr (.inr ⟨_,_⟩), rfl⟩

variable {p}

@[instance_reducible]
def Index (b : Budget) : p.Label → Type
  | .atom _ => Unit
  | .box => p.L × Fin b.repeatBox
  | .right => p.R
  | .part _ s => s

instance [Finite ι] (b : Budget) (l : p.Label) : Finite (Index b l) := by
  cases l <;> unfold Index <;> infer_instance

def entry (b : Budget) : (l : p.Label) → Index b l → p.Point
  | .atom x => fun _ => x
  | .box => fun v => v.1.val
  | .right => fun v => v.val
  | .part t _ => fun v => t.point v.val



def atTerm (t : p.Test) (k : ℕ) : p.Label :=
  .part t {s | t.wt s = k}

variable (p)

/-- We use normalized counting (an atom costs itself, a label costs the sum of
its entries with multiplicity; this sum is finite in our applications). -/
def cost (b : Budget) (f : p.Point → ℝ) (l : p.Label) : ℝ :=
  ∑ᶠ i, f (entry b l i)

@[simp]
theorem cost_atom (b : Budget) (f : p.Point → ℝ) (x) : p.cost b f (.atom x) = f x := by
  change ∑ᶠ _ : Unit, f x = f x
  simp [finsum_eq_sum_of_fintype]

@[instance_reducible]
def format (b : Budget) : Format where
  Label := p.Label
  Test := p.Test
  atTerm := atTerm
  box := .box
  right := .right
  last := Test.size
  span l i := ∀ (f : p.Point → ℝ), (∀ x, 0 ≤ f x) →
    p.cost b f i ≤ (l.map (p.cost b f)).sum
  depth := b.depth
  K := b.K

variable [Finite ι]
variable {p} {b : Budget}

theorem reach_entry {l : p.Label} (h : Reach (p.format b) l) (i : Index b l) :
    Reach (p.format b) (Label.atom (entry b l i)) := by
  refine .span (l := [l]) ?_ ?_
  · intro f hf
    let := Fintype.ofFinite (Index b l)
    rw [cost_atom, List.map_cons, List.map_nil, List.sum_singleton, cost, finsum_eq_sum_of_fintype]
    exact Finset.single_le_sum (f := fun j => f (entry b l j)) (fun _ _ => hf _) (Finset.mem_univ i)
  · simpa

theorem reach_of_entries {l : p.Label}
    (h : ∀ i, Reach (p.format b) (Label.atom (entry b l i))) :
    Reach (p.format b) l := by
  let := Fintype.ofFinite (Index b l)
  let indices : List (Index b l) := Finset.univ.toList
  let ys : List p.Label := indices.map fun i => .atom (entry b l i)
  refine .span (l := ys) ?_ ?_
  · intro f _
    rw [cost, finsum_eq_sum_of_fintype]
    simp [ys, indices, Function.comp_def]
  · intro j hj
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hj
    exact h i

theorem ok (cost : 0 < b.K) (pos : 0 < b.repeatBox) : (p.format b).Ok := by
  refine ⟨inferInstanceAs (Finite p.Label), cost, fun l => reach_of_entries (fun i => ?_)⟩
  refine p.propagate (fun x => Reach (p.format b) (Label.atom x)) ?_ ?_ _
  · intro x
    exact reach_entry (l := .box) .box (x, ⟨0, pos⟩)
  · intro t ih
    have u (k : ℕ) (hk : k < t.size) : Reach (p.format b) (atTerm t k) :=
      reach_of_entries fun i => ih i.val (lt_of_eq_of_lt i.property hk)
    exact reach_entry (l := atTerm t t.size) (Reach.test (s := p.format b) t u) ⟨fun _ => true, t.wt_top⟩

end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
