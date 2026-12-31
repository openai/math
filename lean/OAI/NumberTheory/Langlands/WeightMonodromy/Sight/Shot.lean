module

public import OAI.ArithmeticGeometry.Langlands.Adic.Drift.Trial.TrialTest
public import OAI.NumberTheory.Langlands.Mean.Mass
public import OAI.NumberTheory.Langlands.Rack.Split

/-!
# Positive finite Jensen samples

Simulate a Trial by a positive weighted list, capturing chosen
finite partitions of the terminals. Any requests factoring through
that list can be transferred from the full test to the finite test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Rack ArithmeticGeometry.Langlands.Adic Filter

variable {p : ℕ} [Fact p.Prime] {d : Drift p}

/-- A simulation, mapping terminals of a Trial to a positive finite list. -/
structure Shot (q : d.Trial) extends Split q.η where
  x : B → q.U
  part : q.U → B
  avg (f : B → ℝ) : q.ν (fun i => f (part i)) = B.avg f

namespace Shot

variable {q : d.Trial} (s : Shot q)

def cut : q.Ω → s.toSplit.Ω :=
  Sum.elim Sum.inl (Sum.elim
    (fun x => .inr (.inl (s.part x))) (fun _ => .inr (.inr ())))

lemma source (f : s.toSplit.Ω → ℝ) :
    s.toSplit.J.source f = q.J.source (fun i => f (s.cut i)) := by
  let g x := f (.inr (.inl x))
  change (1-q.η) * f (.inr (.inr ())) + q.η * s.B.avg g =
    (1-q.η) * q.μ (fun _ => f (.inr (.inr ()))) + q.η * q.ν (fun i => g (s.part i))
  rw [s.avg, Mean.const]

lemma h {f : s.toSplit.Ω → ℝ} (hf : f ∈ s.toSplit.J.h) :
    (fun i => f (s.cut i)) ∈ q.J.h := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a,b,?_⟩
  intro i
  apply Eq.trans (h _)
  rcases i with _|(_|_) <;> rfl

lemma ae_cut {P : q.Ω → s.toSplit.Ω → Prop}
    (ht : ∀ᶠ x in q.ν.ae, P (.inr (.inl x)) (.inr (.inl (s.part x))))
    (ho : ∀ x, P (.inr (.inr x)) (.inr (.inr ()))) :
    ∀ᶠ i in q.J.source.ae, P i (s.cut i) := by
  apply Mean.ae_mix
  · exact ⟨q.eta_mem.1.le, q.eta_mem.2⟩
  · rw [Mean.ae_map]
    exact eventually_map.mpr (.of_forall ho)
  · rw [Mean.ae_map]
    exact eventually_map.mpr ht

/-- The simulation captures a request. -/
def Has {Y : Sort*} (f : q.U → Y) : Prop := ∀ᶠ x in q.ν.ae, f (s.x (s.part x)) = f x

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}

/-- Captured generator families: given `g` in full test, a family on
short list has pullback exactly in `g`. (Thus if `g` has the Patch
property too, it suffices to agree at center and a.e.) -/
def gens (g : Gens S q.Ω) : Gens S s.toSplit.Ω :=
  fun A => {x | (fun i => x (s.cut i)) ∈ g A}

variable {g : Gens S q.Ω}

lemma word {A} {x : s.toSplit.Ω → S A} (hx : In s.toSplit.J S (s.gens g) x) :
    In q.J S g (fun i => x (s.cut i)) := by
  induction hx with
  | var hy => exact .var hy
  | const z => exact .const z
  | act e _ ih => exact .act e ih
  | sum a _ _ ix iy => exact .sum a ix iy
  | mul _ _ ix iy => exact .mul ix iy
  | shift h _ ih => exact .shift (s.h h) ih

lemma joint (hg : Joint q.J S g) : Joint s.toSplit.J S (s.gens g) where
  bounded _ := .of_finite _
  rank hx := by rw [s.source]; exact hg.rank hx
  test hx z := by rw [s.source]; exact hg.test (s.word hx) z

variable {s} {Y Z : Type*} {f : q.U → Y}

lemma Has.mono (hf : s.Has f) {g : q.U → Z} (h : ∀ i j, f i = f j → g i = g j) : s.Has g :=
  Eventually.mono hf (fun i => h _ i)

section
variable {I : Type} [Fintype I] (μ : Mean I)

private theorem sum_ax (f : I → ℝ) : μ f = ∑ i, μ.mass {i} * f i := by
  classical
  let e (i : I) := ({i} : Set I).indicator (fun _ => f i)
  have he : f = fun j => ∑ i, e i j := by
    ext j
    simp [e]
  refine Eq.trans (congrArg μ he) ?_
  rw [μ.sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  exact μ.indicator_const ..

open Classical in
private theorem sum_pos (f : I → ℝ) :
    μ f = ∑ i : {i // 0 < μ.mass {i}}, μ.mass {i.val} * f i := by
  classical
  rw [sum_ax, ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < μ.mass {i})]
  refine (add_eq_left).mpr ?_
  apply Finset.sum_eq_zero
  intro i _
  rw [(not_lt.mp i.property).antisymm (μ.mass_nonneg _), zero_mul]

private theorem exists_has_aux (g : q.U → I) (hg : Function.Surjective g) :
    ∃ s : Shot q, s.Has g := by
  classical
  let μ := q.ν.map g
  let iMass (i : I) := μ.mass {i}
  have h : ∀ᶠ x in q.ν.ae, 0 < iMass (g x) := by
    have hi : ∀ᶠ i in μ.ae, 0 < iMass i := by
      rw [Mean.ae_iff, Mean.mass]
      refine Eq.trans ?_ (μ.const 1)
      rw [sum_pos, sum_pos]
      apply Finset.sum_congr rfl
      intro i _
      rw [Set.indicator_of_mem]
      exact i.property
    unfold μ at hi
    rwa [q.ν.ae_map, eventually_map] at hi
  obtain ⟨x,hx⟩ := h.exists
  let S := {i // 0 < iMass i}
  let : Nonempty S := ⟨⟨_,hx⟩⟩
  let k (i : I) : S := if hi : 0 < iMass i then ⟨i,hi⟩ else ⟨_,hx⟩
  have ki (i : S) : k i.val = i := dite_eq_left i.property
  let B : Shares := { idx := S, wt i := ⟨_,i.property⟩ }
  have hB (f : S → ℝ) : q.ν (fun x => f (k (g x))) = B.avg f := by
    refine (sum_pos μ (fun i => f (k i))).trans ?_
    exact Finset.sum_congr rfl (fun i _ => by rw [ki])
  have ht : B.total = 1 := by
    have := (hB (fun _ => 1)).symm
    rw [Shares.avg_const, mul_one, q.ν.const] at this
    exact this
  choose r hr using hg
  let t : Split q.η := ⟨q.eta_mem,B,ht⟩
  refine ⟨⟨t,fun i => r i.val,fun x => k (g x),hB⟩, ?_⟩
  change ∀ᶠ x in q.ν.ae, g (r (k (g x)).val) = _
  filter_upwards [h] with x hx'
  rw [hr]
  simp only [k, dite_eq_left hx']

end

theorem exists_has (hf : (Set.range f).Finite) : ∃ s : Shot q, s.Has f := by
  let := hf.fintype
  let e := Fintype.equivFin (Set.range f)
  obtain ⟨s,h⟩ := exists_has_aux (q := q) (e ∘ Set.rangeFactorization f)
    (e.surjective.comp Set.rangeFactorization_surjective)
  exact ⟨s, h.mono fun _ _ he => congrArg Subtype.val (e.injective he)⟩

end Shot
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
