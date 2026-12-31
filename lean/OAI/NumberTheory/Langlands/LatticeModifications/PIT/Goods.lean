module

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Footprint, weight and products of sheeted parcels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I D : Type} {N : I → Ac.{0}} {U : UFrame I}

@[simp] theorem undeg_deg (A : Tokens) : undeg (deg A) = A := by
  have h : ∃ B, deg B = deg A := ⟨_,rfl⟩
  rw [undeg, dite_eq_left h]
  exact deg_injective h.choose_spec

@[simp] theorem undeg_zero : undeg 0 = ∅ := by simpa using undeg_deg ∅

theorem word_of {C : Ac.{0}} {x : Atom C Grade} {A}
    (e : deg A = x.g) : word x = A := by rw [word, ← e, undeg_deg]

theorem undeg_subset {A B : Tokens} :
    undeg (deg A + deg B) ⊆ A ∪ B := by
  unfold undeg
  split
  · rename_i h
    exact (deg_cat h.choose_spec.symm).eq.ge
  · exact Finset.empty_subset _

namespace Batch

theorem subset_use (p : Batch N) (i j) :
    PIT.word ((p i).term j) ⊆ p.use i :=
  fun _ h => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,h⟩

theorem use_subset (p : Batch N) (i) {A}
    (h : ∀ j, PIT.word ((p i).term j) ⊆ A) : p.use i ⊆ A := by
  intro t ht
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ht
  exact h j hj

def Clean (U : UFrame I) (p : Batch N) :=
  ∀ᶠ i in U.f, ∀ j, deg (PIT.word ((p i).term j)) = ((p i).term j).g

theorem word_term (A) (X : ∀ i, N i) (i j) :
    PIT.word ((word A X i).term j) = A i :=
  undeg_deg _

@[simp] theorem use_word (A) (X : ∀ i, N i) :
    (word A X).use = A := by
  funext i
  apply Finset.Subset.antisymm
  · apply use_subset; intro; rw [word_term]
  · simpa only [word_term] using subset_use (word A X) i ()

variable [∀ i, Tensor (N i)]

theorem unit_term (i j) :
    PIT.word ((unit N i).term j) = ∅ :=
  undeg_zero

@[simp] theorem use_unit : (unit N).use = fun _ => ∅ := by
  funext i; apply Finset.Subset.antisymm _ (Finset.empty_subset _)
  apply use_subset; intro; rw [unit_term]

variable {p q : Batch N}

theorem Clean.use_mul (a : p.Clean U) (b : q.Clean U) :
    ∀ᶠ i in U.f, (p.mul q).use i ⊆ p.use i ∪ q.use i := by
  filter_upwards [a,b] with i a b
  apply use_subset; rintro ⟨j,k⟩
  change undeg (((p i).term j).g + ((q i).term k).g) ⊆ _
  rw [← a, ← b]
  exact undeg_subset.trans (Finset.union_subset_union (p.subset_use i j) (q.subset_use i k))

/-- Products can fit only on disjoint footprints. -/
theorem Clean.fresh (a : p.Clean U) (b : q.Clean U) (c : (p.mul q).Clean U) :
    Fresh U p q := by
  filter_upwards [a,b,c] with i a b c
  rw [Finset.disjoint_left]
  intro t x y
  obtain ⟨j,_,x⟩ := Finset.mem_biUnion.mp x
  obtain ⟨k,_,y⟩ := Finset.mem_biUnion.mp y
  -- grade concatenation requires disjoint words
  have e := congrArg₂ (· + ·) (a j) (b k) |>.trans (c (j,k)).symm
  exact Finset.disjoint_left.mp (deg_cat e).disj x y

theorem Clean.cat (a : p.Clean U) (b : q.Clean U) (d : Fresh U p q) :
    ∀ᶠ i in U.f, ∀ j k,
      let x := (p i).term j
      let y := (q i).term k
      let z := (p.mul q i).term (j,k)
      deg (PIT.word z) = z.g ∧
      Disjoint (PIT.word x) (PIT.word y) ∧
      PIT.word z = PIT.word x ∪ PIT.word y := by
  filter_upwards [a,b,d] with i a b d j k
  intro x y z
  have disj := d.mono (p.subset_use i j) (q.subset_use i k)
  have e : deg (PIT.word x ∪ PIT.word y) = z.g :=
    (deg_union disj).trans (congrArg₂ (· + ·) (a j) (b k))
  rw [word_of e]
  exact ⟨e,disj,rfl⟩

theorem Clean.mul (a : p.Clean U) (b : q.Clean U) (d : Fresh U p q) :
    (p.mul q).Clean U := by
  filter_upwards [a.cat b d] with i h
  rintro ⟨j,k⟩; exact (h j k).1

end Batch

variable {s : Station I} {M : Machine I}

theorem Clear.clean {p : Sheet N D} (a : Clear s p) : p.box.Clean s.U := by
  filter_upwards [a.term] with i h j using (h j).1

section
variable [AddCommGroup D] [∀ i, Tensor (N i)]

theorem Clear.mul {p q : Sheet N D} (a : Clear s p) (b : Clear s q)
    (d : Fresh s.U p.box q.box) : Clear s (p*q) where
  approaches := a.approaches.add b.approaches
  allowed := (a.allowed.union b.allowed).mono (a.clean.use_mul b.clean)
  term := by
    filter_upwards [a.term,b.term,a.clean.cat b.clean d] with i a b c
    rw [Sheet.mul_box, Sheet.mul_tag, Entry.year_add]
    rintro ⟨j,k⟩
    exact ⟨(c j k).1, by
      rw [(c j k).2.2, Tokens.width_union (c j k).2.1, (a j).2, (b k).2]; rfl⟩

theorem Clear.one : Clear s (1 : Sheet N D) where
  approaches := .const (s.F.supports_zero)
  allowed := by
    change Allowed _ _ _ (Batch.unit _).use
    rw [Batch.use_unit]; exact .empty
  term := by
    change ∀ᶠ i in s.U.f, ∀ j, let x := (Batch.unit N i).term j
                               deg (word x) = x.g ∧ (word x).width = 0
    refine .of_forall fun i j => ?_
    dsimp only
    rw [Batch.unit_term]
    exact ⟨deg_empty, Tokens.width_empty⟩

end

section
variable (M)

theorem weight_nonneg (p i) : 0 ≤ weight M p i :=
  Finset.sum_nonneg fun _ _ => Bench.rank_nonneg ..

@[simp] theorem weight_word (A X i) :
    weight M (Batch.word A X) i = (M.bench i).rank (X i) := by
  change (∑ _ : Unit, (M.bench i).rank (X i)) = _
  simp

@[simp] theorem weight_unit (i) :
    weight M (Batch.unit _) i = 1 := by
  change (∑ _ : Unit, (M.bench i).rank (tUnit _)) = _
  simp

@[simp] theorem weight_mul (p q i) :
    weight M (p.mul q) i = weight M p i * weight M q i := by
  unfold weight
  change (∑ j : (p i).idx × (q i).idx, (M.bench i).rank
    (((p i).term j.1).aux ⊗ₒ ((q i).term j.2).aux)) = _
  simp [Fintype.sum_prod_type, Finset.sum_mul_sum]

end

theorem tendsto_bounded {f : I → ℝ} (a : ∃ c, ∀ᶠ i in U.f, f i ≤ c)
    (b : ∀ᶠ i in U.f, 0 ≤ f i) :
    Tendsto f U.f (𝓝 (limUnder U.f f)) := by
  obtain ⟨c,a⟩ := a
  have m : Set.Icc 0 c ∈ U.ultra.map f := b.and a
  obtain ⟨x,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds' _ m
  exact tendsto_nhds_limUnder ⟨x,h⟩

theorem bounded_above {f : I → ℝ} {c} (h : Tendsto f U.f (𝓝 c)) :
    ∃ d, ∀ᶠ i in U.f, f i ≤ d :=
  let ⟨_,e⟩ := exists_gt c
  ⟨_,h.eventually (ge_mem_nhds e)⟩

@[simp] theorem rank_unit (M : Machine I) (U) :
    rank M U (Batch.unit _) = 1 := by
  apply Tendsto.limUnder_eq
  simpa only [show weight M (Batch.unit _) = _ from funext (weight_unit M)]
    using (tendsto_const_nhds (x := (1 : ℝ)) (f := U.f))

namespace Parcel

variable {r : Roles I} {p q : Sheet M.N D}

theorem tends (a : Parcel M s r p) :
    Tendsto (weight M p.box) s.U.f (𝓝 (rank M s.U p.box)) :=
  tendsto_bounded a.bound (.of_forall (weight_nonneg _ _))

theorem nonneg (a : Parcel M s r p) :
    0 ≤ rank M s.U p.box :=
  ge_of_tendsto a.tends (.of_forall (weight_nonneg _ _))

theorem tends_mul (a : Parcel M s r p) (b : Parcel M s r q) :
    Tendsto (weight M (p.box.mul q.box)) s.U.f (𝓝 (rank M s.U p.box * rank M s.U q.box)) := by
  rw [funext (weight_mul M p.box q.box)]
  exact a.tends.mul b.tends

theorem rank_mul (a : Parcel M s r p) (b : Parcel M s r q) :
    rank M s.U (p.box.mul q.box) = rank M s.U p.box * rank M s.U q.box :=
  (a.tends_mul b).limUnder_eq

variable [AddCommGroup D]

theorem one : Parcel M s r (1 : Sheet M.N D) where
  toClear := .one
  usage := by
    change Usage _ _ _ _ (Batch.unit _).use
    rw [Batch.use_unit]; exact .empty
  bound := ⟨1,.of_forall fun i => (weight_unit M i).le⟩

theorem mul (a : Parcel M s r p) (b : Parcel M s r q) (d : Fresh s.U p.box q.box) :
    Parcel M s r (p*q) where
  toClear := a.toClear.mul b.toClear d
  usage := (a.usage.union b.usage).mono (a.clean.use_mul b.clean)
  bound := bounded_above (a.tends_mul b)

end Parcel

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
