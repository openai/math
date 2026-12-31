module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Sprout

/-!
# Trailing chunks and their marks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply Slots

variable {I : Type} {s : Station I} {w x : Qty}
variable {A Y Z : I → Tokens} {m : I → Marker}

/-- A trailing chunk: valid, plain and of fixed step width (without trim). -/
structure Trailing (s : Station I) (Y : I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F Y
  plain : ∀ᶠ i in s.U.f, (Y i).Plain
  width : ∃ w, StepWidth s w ∧ ∀ᶠ i in s.U.f, (Y i).width = w

theorem Steps.trailing (z : Steps s w Y) (p : StepWidth s w) : Trailing s Y :=
  ⟨z.allowed,z.terms.mono (fun _ h => h.1),_,p,z.width⟩

private theorem plain_union {B C : Tokens} (a : B.Plain) (b : C.Plain) :
    Tokens.Plain (B ∪ C) :=
  fun t ht => (Finset.mem_union.mp ht).elim (a t) (b t)

namespace Trailing

theorem union (a : Trailing s Y) (b : Trailing s Z)
    (d : ∀ᶠ i in s.U.f, Disjoint (Y i) (Z i)) : Trailing s (fun i => Y i ∪ Z i) where
  allowed := ⟨(a.allowed.valid.and b.allowed.valid).mono (fun _ h => Finset.union_subset h.1 h.2),
    (a.allowed.fits.and b.allowed.fits).mono fun _ h => h.1.union h.2⟩
  plain := (a.plain.and b.plain).mono fun _ h => plain_union h.1 h.2
  width := by
    obtain ⟨v,p,h⟩ := a.width
    obtain ⟨w,q,k⟩ := b.width
    refine ⟨v+w,⟨p.1.add q.1, fun c => add_nonneg (p.2 c) (q.2 c)⟩,?_⟩
    filter_upwards [h,k,d] with _ hi ki di using
      (Tokens.width_union di).trans (congrArg₂ _ hi ki)

theorem empty : Trailing s (fun _ => ∅) :=
  ⟨⟨.of_forall (fun _ => Finset.empty_subset _), .of_forall fun _ => Tokens.fits_empty _⟩,
    .of_forall (fun _ _ h => (Finset.notMem_empty _ h).elim), 0,
    ⟨Face.supports_zero _,le_rfl⟩, .of_forall fun _ => by ext; simp [Tokens.width]⟩

theorem mark (a : Trailing s Y) (z : OrdMark s x A m) (f : Fits s A m Y) :
    ∃ y, OrdMark s.wild y (fun i => A i ∪ Y i) m := by
  obtain ⟨w,p,h⟩ := a.width
  have e : ∀ᶠ i in s.U.f, Tokens.width (A i ∪ Y i) = (A i).width + w := by
    filter_upwards [h,f.disj] with i hi d using (Tokens.width_union d).trans (by rw [hi])
  have ne : Near s.wild (fun i => Tokens.width (A i ∪ Y i)) (x+w) := by
    refine ⟨z.width.supports.add p.1, (e.and z.width.current).mono ?_,
      (e.and z.width.le).mono ?_, fun c ε hε => (e.and (z.width.upper c ε hε)).mono ?_⟩
    · intro i h; rw [h.1]; exact h.2.add p.1
    · intro i h; rw [h.1]; exact fun c => add_le_add (h.2 c) le_rfl
    · intro i h
      rw [h.1]
      simp only [Pi.add_apply, Station.wild]
      linarith only [h.2]
  refine ⟨x+w,⟨Holders.white_plus z.white p,ne,⟨?_,?_⟩,?_,z.gate,trivial⟩,?_⟩
  · exact (z.allowed.valid.and a.allowed.valid).mono fun _ h => Finset.union_subset h.1 h.2
  · exact (z.allowed.fits.and a.allowed.fits).mono fun _ h => h.1.union h.2
  · exact (z.marked.and f.before).mono fun _ h => ⟨h.1.1.union h.2,h.1.2⟩
  · exact (z.plain.and a.plain).mono fun _ h => plain_union h.1 h.2

end Trailing

variable {n : ℕ} {F : Fin n → I → Tokens}

private theorem db {J} {t : Finset J} {j} {g : J → Tokens}
    (p : Pairwise (fun x y => Disjoint (g x) (g y))) (h : j ∉ t) :
    Disjoint (g j) (t.biUnion g) :=
  Finset.disjoint_left.mpr fun _ a b => by
    obtain ⟨k,hk,c⟩ := Finset.mem_biUnion.mp b
    exact Finset.disjoint_left.mp (p (show j ≠ k from by rintro rfl; contradiction)) a c

theorem trailing_full (a : ∀ j, Trailing s (F j))
    (d : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (F j i) (F k i))) :
    Trailing s (full F) := by
  unfold full
  generalize (Finset.univ : Finset (Fin n)) = t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.biUnion_empty] using Trailing.empty
  | @insert j t hj ih =>
      simp only [Finset.biUnion_insert]
      exact (a j).union ih (d.mono fun _ p => db p hj)

theorem Block.trailing (a : Block s w F) (p : StepWidth s w) : Trailing s (full F) :=
  trailing_full (fun j => (a.steps j).trailing p) a.disj

namespace Slots

theorem sub_full (F : Fin n → I → Tokens) (j) (i) : F j i ⊆ full F i :=
  fun _ ht => Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ j,ht⟩

theorem partial_sub_full (F : Fin n → I → Tokens) (j) (i) :
    partialAt F j i ⊆ full F i := by
  intro t ht
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp ht
  exact sub_full F k i hk

theorem fits_part (a : Fits s A m (full F)) (j) : Fits s A m (F j) :=
  ⟨a.disj.mono fun _ h => h.mono_right (sub_full ..),
    a.before.mono fun _ h => h.mono (sub_full ..) (Finset.Subset.refl _)⟩

theorem cat_last (a : Fits s A m (full F))
    (d : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (F j i) (F k i))) (j) :
    ∀ᶠ i in s.U.f, CatWords (A i ∪ partialAt F j i) (F j i) (A i ∪ full F i) := by
  filter_upwards [(fits_part a j).disj,d] with i h p
  refine ⟨Finset.disjoint_union_left.mpr ⟨h,(db p (Finset.notMem_erase _ _)).symm⟩,?_⟩
  rw [Finset.union_assoc, Finset.union_comm _ (F j i)]
  unfold partialAt full
  conv_rhs => rw [← Finset.insert_erase (Finset.mem_univ j), Finset.biUnion_insert]

end Slots

namespace Holders

variable {M : Machine I} {p : Lamps M} {h : Holders p} {S T : Finset ℕ}

theorem Paired.piece (k : h.Paired s S T) (z : OrdMark s x A m) :
    ∀ᶠ i in s.U.f, Piece M S T i (words A S i) (words A T i) (A i) := by
  filter_upwards [k.opens,z.allowed.valid,z.allowed.fits] with _ o v f using o.piece k.split v f

theorem Paired.extend_sub (k : h.Paired s S T) (z : OrdMark s x A m)
    (a : Trailing (s.onSlots S) Y) (sub : ∀ i, Z i ⊆ Y i) :
    ∀ᶠ i in s.U.f,
      Piece M S T i (words A S i ∪ Z i) (words A T i) (A i ∪ Z i) := by
  filter_upwards [k.opens,z.allowed.valid,z.allowed.fits,a.allowed.valid,a.allowed.fits]
    with i o v f u g
  have zf : (Z i).Fits (s.F.onSlots S) := g.mono (sub i)
  have zS : (Z i).onSlots S = Z i := by
    refine Finset.Subset.antisymm (subset ..) fun t ht => Tokens.mem_onSlots.mpr ⟨ht,?_⟩
    have e := zf.1 t ht
    rw [Face.slots_onSlots] at e
    exact (Finset.mem_inter.mp e).2
  have e := o.piece k.split (Finset.union_subset v (Finset.Subset.trans (sub i) u))
    (f.union (zf.enlarge (Face.onSlots_subset ..)))
  simpa only [words,Slots.union,zS,Slots.empty zS k.split.disjoint,Finset.union_empty] using e

theorem Paired.extend (k : h.Paired s S T) (z : OrdMark s x A m)
    (a : Trailing (s.onSlots S) Y) :
    ∀ᶠ i in s.U.f,
      Piece M S T i (words A S i ∪ Y i) (words A T i) (A i ∪ Y i) :=
  k.extend_sub z a fun _ => Finset.Subset.refl _

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
