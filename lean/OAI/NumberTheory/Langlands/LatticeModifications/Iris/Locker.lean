module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock

import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Node
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Common extension of a locker

Pay to compensate the entire locker, restoring the width. Hence obtain
a marked superword of fixed width, independent of the varying outer
year; can be chosen to stay away from the reserved increment.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open PIT Supply Peak Filter

variable {I : Type} {s : Station I} {x : Qty} {m : I → Marker}
variable {A B : I → Tokens}

/-- Marked subword with same width. -/
structure Part (U : UFrame I) (m : I → Marker) (A B : I → Tokens) : Prop where
  subset : ∀ᶠ i in U.f, A i ⊆ B i
  width : ∀ᶠ i in U.f, (A i).width = (B i).width
  keep : ∀ᶠ i in U.f, (m i).word ⊆ A i

theorem Part.node (a : Part s.U m A B) (h : Node s x B m) : Node s x A m where
  white := h.white
  approaches := h.approaches.congr (a.width.mono fun _ e => e.symm)
  allowed := h.allowed.mono a.subset
  marked := (h.marked.and (a.subset.and a.keep)).mono
    (fun _ e => ⟨e.1.1.mono e.2.1 e.2.2, e.1.2⟩)
  gate := h.gate
  spare := h.spare.mono a.subset

theorem Node.pare (h : Node s x B m) :
    ∃ A, Part s.U m A B ∧ Amber s x A m := by
  have : ∀ᶠ i in s.U.f, ∃ a, Principal (B i) a :=
    h.approaches.le.mono fun _ e => Tokens.has_principal (h.white.nonneg.trans e)
  obtain ⟨A, p⟩ := this.choice
  have a : Part s.U m A B := {
    subset := p.mono fun _ e => e.subset
    width := p.mono fun _ e => e.width
    keep := by
      filter_upwards [p, h.marked] with i pi hi t ht
      obtain ⟨k, hk, rfl⟩ := Marker.mem_word.mp ht
      exact pi.marks _ (hi.1.subset ht) _ _ rfl
  }
  exact ⟨A, a, a.node h, p.mono fun _ e => e.plain⟩

theorem superword {R : Turret} {A : R.Year I → Tokens} {D extra : I → Tokens}
    (stock : WellStocked s.U s.K s.F) (j : Final s m) (white : s.F.White x)
    (w : Locked s m x extra A)
    (d : Usage s.U s.K s.F (fun _ => Set.univ) D)
    (sub : ∀ᶠ i in s.U.f, D i ⊆ extra i) :
    ∃ B, Node s x B m ∧ (∀ᶠ i in s.U.f, Disjoint (B i) (D i)) ∧
      ∀ᶠ t in R.U.f, Part s.U m (fun i => A (t,i)) B := by
  obtain ⟨G, y, g, disj, hy, a⟩ := w
  obtain ⟨l, h⟩ := stock.has_heading
  rw [Turret.frame, UFrame.eventually_prod] at a
  have wallet : Wallet s.U s.F l y := by
    refine Wallet.of_tendsto h.1 hy.current ?_ hy.tendsto
    obtain ⟨t, at'⟩ := a.exists
    have := h.leading.grid (A := fun i => A (t,i))
      ((at'.and (j.valid.and g.valid)).mono fun _ e => e.1.2.1.trans
        (Finset.union_subset e.2.1.2 e.2.2))
    filter_upwards [at', this] with i ai hi
    rwa [← ai.2.2]
  have role : HasRole s.U (fun _ => Set.univ) := ⟨0, Eventually.of_forall fun _ => trivial⟩
  obtain ⟨Y, yu, yk⟩ := h.compensate role g.toAllowed (g.union d).valid
    (g.union d).spare.batchSpare (.of_forall fun _ => Finset.subset_union_left) wallet
  let P := fun i => G i ∪ Y i
  have p : Payload s x P := ⟨white, g.union yu, hy.congr (yk.mono fun _ e => e.2.2.symm)⟩
  refine ⟨mark m P, p.node_final j, ?_, ?_⟩
  · filter_upwards [yk, disj, sub, j.later D d.spare d.valid] with i yi di si ji
    exact Finset.disjoint_union_left.mpr ⟨ji.disjoint.symm, Finset.disjoint_union_left.mpr
      ⟨di.mono_right si, yi.2.1.disjoint.symm.mono_right Finset.subset_union_right⟩⟩
  · refine a.mono fun t at' => ⟨at'.mono (fun _ e => e.2.1.trans
      (Finset.union_subset_union le_rfl Finset.subset_union_left)), ?_, at'.mono fun _ e => e.1⟩
    filter_upwards [at', yk, j.later P p.usage.spare p.usage.valid] with i ai yi ji
    simp [mark, ai.2.2, Tokens.width_union ji.disjoint.symm, Marker.width,
      show (P i).width = y i from yi.2.2]

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
