module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.Rack.Defs
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank

/-!
# Averaging a finite joint Jensen test

For indexing primitive families at each evaluation, it suffices to have
everywhere joint versions agreeing almost surely with the evaluation.
-/

namespace OAI.NumberTheory.Langlands.LMS.Disintegration

open MeasureTheory

variable {B : Ac} [Tensor B] [Rows B] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {S : LMS B} {L : Ω → LMS B}
  {α : Type*} {J : JensenTest α}
  (d : Disintegration S μ L) {g : Rack.Gens S α} {m : (i : Ω) → Rack.Gens (L i) α}

lemma commute [Finite α] (ν : Mean α) {x : α → ℝ} {y : Ω → α → ℝ}
    (h : ∀ j, Average μ (x j) (fun i => y i j)) :
    Average μ (ν x) (fun i => ν (y i)) := by
  classical
  let := Fintype.ofFinite α
  let unit (j : α) := fun k => if j = k then (1 : ℝ) else 0
  have expand (z : α → ℝ) : ν z = ∑ j, ν (unit j) * z j := by
    simp_rw [← ν.mul_const, ← ν.sum]
    exact ν.congr fun k => by simp [unit]
  rw [expand]
  simp_rw [show (fun i => ν (y i)) = _ from funext (fun i => expand (y i))]
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction with
  | empty => simp; exact Average.const _
  | insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((h j).const_mul _).add ih

lemma word_image
    (gen : ∀ {A x}, x ∈ g A → ∃ f : (i : Ω) → α → L i A,
      (∀ i, f i ∈ m i A) ∧ ∀ j, d.Rel (x j) (fun i => f i j))
    {A} {x : α → S A} (h : Rack.In J S g x) :
    ∃ y : (i : Ω) → α → L i A, (∀ j, d.Rel (x j) (fun i => y i j)) ∧
      ∀ i, Rack.In J (L i) (m i) (y i) := by
  induction h with
  | var hx =>
    obtain ⟨f,v,r⟩ := gen hx
    exact ⟨_,r,fun i => .var (v i)⟩
  | const z => exact ⟨_, fun _ => d.rel_rep z, fun i => .const _⟩
  | act e _ ih =>
    obtain ⟨_,r,w⟩ := ih
    exact ⟨_, fun j => (r j).act e, fun i => .act e (w i)⟩
  | shift e _ ih =>
    obtain ⟨_,r,w⟩ := ih
    exact ⟨_, fun j => (r j).shift _, fun i => .shift e (w i)⟩
  | sum e _ _ ih jh =>
    obtain ⟨_,r,w⟩ := ih
    obtain ⟨_,s,v⟩ := jh
    exact ⟨_, fun j => (r j).sum (s j) e, fun i => .sum e (w i) (v i)⟩
  | mul _ _ ih jh =>
    obtain ⟨_,r,w⟩ := ih
    obtain ⟨_,s,v⟩ := jh
    exact ⟨_, fun j => (r j).mul (s j), fun i => .mul (w i) (v i)⟩

public lemma integrate_joint [Finite α] (hm : ∀ i, Rack.Joint J (L i) (m i))
    (gen : ∀ {A x}, x ∈ g A → ∃ f : (i : Ω) → α → L i A,
      (∀ i, f i ∈ m i A) ∧ ∀ j, d.Rel (x j) (fun i => f i j)) :
    Rack.Joint J S g where
  bounded _ := HasBound.of_finite _
  rank hx := by
    obtain ⟨f,v,r⟩ := gen hx
    have t j := (r j).avg_rk
    exact (commute _ t).eq (t _) (.of_forall fun i => (hm i).rank (v i))
  test hx z := by
    obtain ⟨y,r,w⟩ := word_image d gen hx
    have t j := (r j).avg_gap (d.rel_rep z)
    exact (t _).le (commute _ t) (.of_forall fun i => (hm i).test (w i) _)

public lemma integrate_joint_rep [Finite α]
    (hm : ∀ i, Rack.Joint J (L i) (fun A => (fun x j => d.rep (x j) i) '' (g A))) :
    Rack.Joint J S g :=
  d.integrate_joint hm fun hx => ⟨_, fun _ => ⟨_,hx,rfl⟩, fun _ => d.rel_rep _⟩

end OAI.NumberTheory.Langlands.LMS.Disintegration
