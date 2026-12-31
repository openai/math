module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I}
variable {e : Edict M D ι}

/-!
Token-address algebra for the course argument. Scoped to this proof.
-/

open Program Filter
open scoped Topology

abbrev Addr (I : Type) := I → Tokens

/-- Address containment. -/
def In (s : Station I) (A B : Addr I) := ∀ᶠ i in s.U.f, A i ⊆ B i

def Away (s : Station I) (A B : Addr I) := apartFrom s A B

def Own (e : Edict M D ι) (A : Addr I) := Usage e.st.U e.st.K e.st.F e.roles A

variable {A B C : Addr I} {s : Station I}

lemma In.refl (A) : In s A A := .of_forall fun _ => le_rfl

lemma In.empty (A) : In s (fun _ => ∅) A := .of_forall fun _ => Finset.empty_subset _

lemma In.trans (h : In s A B) (k : In s B C) : In s A C :=
  k.mp (h.mono fun _ x y => x.trans y)

lemma In.left (A B) : In s A (together A B) := .of_forall fun _ => Finset.subset_union_left

lemma In.right (A B) : In s B (together A B) := .of_forall fun _ => Finset.subset_union_right

lemma In.join (h : In s A C) (k : In s B C) : In s (together A B) C :=
  k.mp (h.mono fun _ => Finset.union_subset)

lemma Away.symm (h : Away s A B) : Away s B A := h.mono fun _ d => d.symm

lemma Away.of (h : Away s A C) (k : In s B C) : Away s A B :=
  k.mp (h.mono fun _ d => d.mono_right)

lemma Away.join (h : Away s A B) (k : Away s A C) : Away s A (together B C) :=
  (h.and k).mono fun _ => Finset.disjoint_union_right.mpr

lemma Away.empty (A) : Away s A (fun _ => ∅) :=
  .of_forall fun _ => Finset.disjoint_empty_right _

lemma Own.empty : Own e (fun _ => ∅) := Usage.empty

lemma Own.join (h : Own e A) (k : Own e B) : Own e (together A B) := h.union k

lemma Own.of (h : Own e A) (k : In e.st B A) : Own e B := h.mono k

lemma owns_family {J : Type*} [Finite J] (f : J → Addr I) (h : ∀ j, Own e (f j)) :
    ∃ A, Own e A ∧ ∀ j, In e.st (f j) A := by
  suffices ∀ S : Set J, S.Finite → ∃ A, Own e A ∧ ∀ j ∈ S, In e.st (f j) A by
    obtain ⟨A,r,w⟩ := this _ Set.finite_univ
    exact ⟨A,r,fun j => w j (Set.mem_univ _)⟩
  intro S g
  induction S,g using Set.Finite.induction_on with
  | empty => exact ⟨_,.empty, fun _ hj => hj.elim⟩
  | @insert j S _ _ ih =>
    obtain ⟨A,r,w⟩ := ih
    refine ⟨_,r.join (h j),?_⟩
    rintro k (rfl|hk)
    · exact .right ..
    · exact (w k hk).trans (.left ..)

variable [AddCommGroup D] {p q r : e.Packet}

/-- Address of a packet. -/
abbrev addr (p : e.Packet) : Addr I := p.val.box.use

lemma parcel (p : e.Packet) : Parcel M e.st e.roles p.val := e.ok_iff.mp p.ok

lemma own (p : e.Packet) : Own e (addr p) := (parcel p).usage

lemma addr_pure (d) : addr (e.pure d) = fun _ => ∅ := Batch.use_unit

lemma addr_unit : addr e.unit = fun _ => ∅ := addr_pure _

lemma compat : Compatible p q ↔ Away e.st (addr p) (addr q) :=
  e.compatible ..

lemma pairIn (d : Compatible p q) : In e.st (addr (pair d)) (together (addr p) (addr q)) :=
  (parcel p).clean.use_mul (parcel q).clean

lemma Away.pair (h : Away e.st A (addr p)) (k : Away e.st A (addr q)) (d : Compatible p q) :
    Away e.st A (addr (pair d)) :=
  (h.join k).of (pairIn d)

lemma sym (h : Compatible p q) : Compatible q p := e.compatible_symm h

lemma compat₂ (a : Compatible p q) (b : Compatible p r) (d : Compatible q r) :
    Compatible p (pair d) :=
  compat.mpr ((compat.mp a).pair (compat.mp b) d)

/-- Nonempty indices. -/
def Aboard (p : e.Packet) := ∀ᶠ i in e.st.U.f, Nonempty (p.val.box i).idx

lemma aboard_pair {d : Compatible p q} : Aboard (pair d) ↔ Aboard p ∧ Aboard q :=
  (eventually_congr (.of_forall fun _ => nonempty_prod)).trans eventually_and

lemma Aboard.inLeft (a : Aboard q) (d : Compatible p q) :
    In e.st (addr p) (addr (pair d)) := by
  have j := (parcel p).clean.cat (parcel q).clean (compat.mp d)
  filter_upwards [a,j] with i ⟨k⟩ j
  refine Batch.use_subset _ _ fun x => ?_
  have u := (p.val.box.mul q.val.box).subset_use i (x,k)
  rw [(j x k).2.2] at u
  exact Finset.subset_union_left.trans u

lemma Aboard.inRight (a : Aboard p) (d : Compatible p q) :
    In e.st (addr q) (addr (pair d)) := by
  have j := (parcel p).clean.cat (parcel q).clean (compat.mp d)
  filter_upwards [a,j] with i ⟨k⟩ j
  refine Batch.use_subset _ _ fun x => ?_
  have u := (p.val.box.mul q.val.box).subset_use i (k,x)
  rw [(j k x).2.2] at u
  exact Finset.subset_union_right.trans u

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
