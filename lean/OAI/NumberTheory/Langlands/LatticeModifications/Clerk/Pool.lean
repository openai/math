module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pinned.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.Cube.Geometry
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Token pools for a prescribed-marker cube at exact widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Cube

variable {I : Type} {r : PIT.Station I} {x y : Qty} {m : I → Marker}

/-- A token cube with exact-width marks, taking y steps from x. -/
structure Pool (r : PIT.Station I) (x y : Qty) (m : I → Marker) {D : ℕ}
    (A : Vtx D → I → Tokens) (Y : Fin D → I → Tokens) : Prop where
  steps (i) : Steps r y (Y i)
  ord (u) : OrdMark r (x + level u • y) (A u) m
  width (u) : ∀ᶠ t in r.U.f, (A u t).width = x + level u • y
  later {u v i} : Cube.Step u v i →
    Fits r (A u) m (Y i) ∧ ∀ᶠ t in r.U.f, A v t = A u t ∪ Y i t

namespace Pinned

variable (p : Pinned r m) (a : r.Adjusted)
variable (sup : r.F.supports y) (nn : 0 ≤ y)
include p a sup nn

/-- Many disjoint steps fitting prescribed mark. -/
lemma pack (D : ℕ) {A} (sp : RoleSpare r.U A) :
    ∃ Y : Fin D → I → Tokens, (∀ i, RoleSpare r.U (Y i) ∧ Steps r y (Y i) ∧ Fits r A m (Y i)) ∧
      ∀ i j, i ≠ j → ∀ᶠ t in r.U.f, Disjoint (Y i t) (Y j t) := by
  induction D generalizing A with
  | zero => exact ⟨Fin.elim0, (fun i => i.elim0), (fun i => i.elim0)⟩
  | succ D ih =>
    obtain ⟨B, b, z, h⟩ := a.refills y sup nn A sp
    obtain ⟨Y, q, d⟩ := ih (sp.union b)
    have s (i) := (q i).2.2.disj
    refine ⟨Fin.cons B Y, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        exact ⟨b, z, h.mono (fun _ hi => hi.1), by
          filter_upwards [h, p.slot, p.gate, p.allowed.valid] with _ h s g v using h.2 _ s v g⟩
      | succ i =>
        exact ⟨(q i).1, (q i).2.1, (s i).mono (fun _ hi => hi.mono_left Finset.subset_union_left),
          (q i).2.2.before⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun ne => (ne rfl).elim
      · exact fun _ => (s _).mono fun _ hi => hi.mono_left Finset.subset_union_right
      · exact fun _ => (s _).mono fun _ hi => hi.symm.mono_right Finset.subset_union_right
      · exact fun ne => d _ _ (fun e => ne (congrArg _ e))

open Finset

/-- Adjoin any subset to base, charging y at each step. -/
lemma pool (hx : r.F.White x) (D : ℕ) :
    ∃ A Y, Pool r x y m (D := D) A Y := by
  obtain ⟨B, b, h, hx⟩ := p.fixed hx a.pad a.trim (a.refills x hx.supports hx.nonneg)
  obtain ⟨Y, q, d⟩ := p.pack a sup nn D b
  let A (s : Finset (Fin D)) (t : I) := B t ∪ s.biUnion (fun i => Y i t)
  have app i s : A (insert i s) = fun t => A s t ∪ Y i t := by
    funext t; simp only [A, biUnion_insert, union_assoc]; rw [union_comm (Y i t)]
  have grow (s : Finset (Fin D)) :
      RoleSpare r.U (A s) ∧ OrdMark r (x + s.card • y) (A s) m ∧
        (∀ᶠ t in r.U.f, (A s t).width = x + s.card • y) ∧
        ∀ i ∉ s, Fits r (A s) m (Y i) := by
    induction s using Finset.induction_on with
    | empty =>
      have z : A ∅ = B := by funext; simp [A]
      rw [z, card_empty, zero_smul, add_zero]
      exact ⟨b, h, hx, fun i _ => (q i).2.2⟩
    | @insert i s hi ih =>
      obtain ⟨sp, ord, width, fit⟩ := ih
      have spare := sp.union (q i).1
      have step := (q i).2.1
      rw [app, card_insert_of_notMem hi, succ_nsmul, ← add_assoc]
      refine ⟨spare, ord.step (fit i hi) step sup (a.trim _ spare), ?_, ?_⟩
      · filter_upwards [width, step.width, (fit i hi).disj] with t x y z
        rw [Tokens.width_union z, x, y]
      · intro j hj
        rw [mem_insert, not_or] at hj
        refine ⟨?_, (fit j hj.2).before⟩
        filter_upwards [(fit j hj.2).disj, d i j (Ne.symm hj.1)] with t g k
        exact disjoint_union_left.mpr ⟨g, k⟩
  let f (u : Vtx D) := univ.filter fun i => u i = true
  have card (u) : level u = (f u).card := by simp [level, f]
  refine ⟨A ∘ f, Y, fun i => (q i).2.1, ?_, ?_, ?_⟩
  · intro u; rw [card]; exact (grow (f u)).2.1
  · intro u; rw [card]; exact (grow (f u)).2.2.1
  · intro u v i e
    have next : f v = insert i (f u) := by
      ext j
      by_cases h : j = i
      · simp [f, h, e.tgt]
      · simp [f, h, e.same _ h]
    refine ⟨(grow (f u)).2.2.2 i (by simp [f, e.src]), .of_forall fun t => ?_⟩
    simp only [Function.comp_apply, next, app]

end Pinned
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
