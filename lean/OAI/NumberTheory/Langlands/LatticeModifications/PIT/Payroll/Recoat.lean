module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I}

/-- A used inventory. -/
abbrev Held (s : Station I) := Usage s.U s.K s.F (openLane I)

/-- Fresh apart. -/
abbrev Off (s : Station I) (A B : I → Tokens) := ∀ᶠ i in s.U.f, Disjoint (A i) (B i)

variable {p q : Sheet M.N D}

/-- Word extension along a bijection of term sets, holding the wire fixed. -/
structure Patch (s : Station I) (p q : Sheet M.N D) : Prop where
  tag : p.tag = q.tag
  extend : ∀ᶠ i in s.U.f, ∃ e : (p.box i).idx ≃ (q.box i).idx, ∀ j,
    let a := (p.box i).term j
    let b := (q.box i).term (e j)
    a.aux = b.aux ∧ word a ⊆ word b

abbrev Texts (p : Sheet M.N D) := ∀ i, (p.box i).idx → Tokens

@[instance_reducible]
def recoat (T : Texts p) : Sheet M.N D :=
  {p with box := fun i => ⟨_, fun j => ⟨deg (T i j), ((p.box i).term j).aux⟩⟩}

lemma coated (T : Texts p) (i j) :
    word (((recoat T).box i).term j) = T i j := undeg_deg _

lemma coat_patch {T : Texts p}
    (e : ∀ᶠ i in s.U.f, ∀ j, word ((p.box i).term j) ⊆ T i j) :
    Patch s p (recoat T) where
  tag := rfl
  extend := by
    filter_upwards [e] with i hi
    refine ⟨Equiv.refl _, fun j => ⟨rfl,?_⟩⟩
    rw [coated]
    exact hi j

lemma coated_patch {S T : Texts p} (e : ∀ᶠ i in s.U.f, ∀ j, S i j ⊆ T i j) :
    Patch s (recoat S) (recoat T) where
  tag := rfl
  extend := by
    filter_upwards [e] with i hi
    refine ⟨Equiv.refl _, fun j => ⟨rfl,?_⟩⟩
    rw [coated, coated]
    exact hi j

lemma cladding (hp : FreeParcel s p) (T : Texts p) {A B} (ha : Held s A) (off : Off s A B)
    (ht : ∀ᶠ i in s.U.f, ∀ j, T i j ⊆ A i ∧ (T i j).width = p.tag.year i) :
    FreeParcel s (recoat T) ∧ Off s (recoat T).box.use B := by
  have sub : ∀ᶠ i in s.U.f, (recoat T).box.use i ⊆ A i := by
    filter_upwards [ht] with i hi
    apply Batch.use_subset
    intro j
    rw [coated]
    exact (hi j).1
  have u := ha.mono sub
  refine ⟨⟨⟨hp.approaches,u.toAllowed,?_⟩,u,hp.bound⟩,?_⟩
  · filter_upwards [ht] with i hi j
    dsimp only
    rw [coated]
    exact ⟨rfl,(hi j).2⟩
  · filter_upwards [off, sub] with i hi hs using hi.mono_left hs

abbrev more (A B : I → Tokens) := fun i => A i ∪ B i

lemma off_more {A B X} : Off s (more A B) X ↔ Off s A X ∧ Off s B X := by
  simp only [Off, more, Finset.disjoint_union_left, eventually_and]

lemma off_right {A B X} : Off s X (more A B) ↔ Off s X A ∧ Off s X B := by
  simp only [Off, more, Finset.disjoint_union_right, eventually_and]

/-- Availability of two fresh signed boxes of opposite widths. The width
equality is only required in years with occurrences. -/
def Fuel (M : Machine I) (D : Type) (s : Station I) :=
  ∀ (p : Sheet M.N D), FreeParcel s p → ∀ A, Held s A →
    ∃ E F, Held s E ∧ Held s F ∧ Off s (more E F) A ∧
      ∀ᶠ i in s.U.f, ∀ _ : (p.box i).idx,
        (E i).width = p.tag.year i ∧ ((more E F) i).width = 0

lemma freshen (fuel : Fuel M D s) (hp : FreeParcel s p) {A B}
    (ha : Held s A) (hb : Held s B) (off : Off s p.box.use A) :
    ∃ q r, Patch s p q ∧ Patch s r q ∧ FreeParcel s q ∧ FreeParcel s r ∧
      Off s q.box.use A ∧ Off s r.box.use A ∧ Off s r.box.use B := by
  obtain ⟨E,F,hE,hF,ap,wide⟩ :=
    fuel p hp (more p.box.use (more A B)) (hp.usage.union (ha.union hb))
  rw [off_right] at ap
  let T : Texts p := fun i j => word ((p.box i).term j) ∪ (more E F) i
  let S : Texts p := fun i _ => E i

  obtain ⟨hr,orr⟩ := cladding hp S hE (off_more.mp ap.2).1
    (wide.mono fun _ w j => ⟨Finset.Subset.refl _, (w j).1⟩)
  have good : FreeParcel s (recoat T) ∧ Off s (recoat T).box.use A := by
    refine cladding hp T (hp.usage.union (hE.union hF))
      (off_more.mpr ⟨off, (off_right.mp ap.2).1⟩) ?_
    filter_upwards [hp.term, wide, ap.1] with i h w fresh j
    have sub := p.box.subset_use i j
    refine ⟨Finset.union_subset_union sub (Finset.Subset.refl _), ?_⟩
    rw [Tokens.width_union (fresh.symm.mono_left sub), (w j).2, (h j).2, add_zero]
  refine ⟨_,_,?_,?_,good.1,hr,good.2,off_right.mp orr⟩
  · exact coat_patch (.of_forall fun _ _ => Finset.subset_union_left)
  · exact coated_patch (.of_forall fun _ _ =>
      Finset.subset_union_left.trans Finset.subset_union_right)

variable {n : Stamp M}

lemma final_before (hn : n.Final s) {A} (ha : Held s A) : s.Before A n.text :=
  hn.2 _ ha.toAllowed ha.spare

lemma final_ok (hn : n.Final s) (hp : FreeParcel s p) : (Context.mk n p).OK s :=
  ⟨hn.1,hp, final_before hn hp.usage⟩

lemma final_use (hn : n.Final s) {A} (ha : Held s A) (off : Off s p.box.use A) :
    (Context.mk n p).Use s A :=
  ⟨off, final_before hn ha⟩

/-- Fresh-inventory upgrade. To test a property in arbitrary contexts,
it suffices to handle contexts that can welcome a fixed additional inventory,
provided two invariances hold. The stamp `n` can depend on the starting context.
-/
lemma upgrade {P : Context M D → Prop} (fuel : Fuel M D s)
    {A B} (ha : Held s A) (hb : Held s B)
    (restamp : ∀ x : Context M D, x.OK s → x.Use s A →
      ∃ n : Stamp M, n.Final s ∧ (P ⟨n, x.pre⟩ → P x))
    (patch : ∀ n : Stamp M, n.Final s → ∀ p q, FreeParcel s p → FreeParcel s q → Off s p.box.use A →
      Off s q.box.use A → Patch s p q → (P ⟨n, p⟩ ↔ P ⟨n, q⟩))
    (clear : ∀ x : Context M D, x.OK s → x.Use s A → x.Use s B → P x) :
    ∀ x : Context M D, x.OK s → x.Use s A → P x := by
  intro x ok u
  obtain ⟨n,hn,en⟩ := restamp _ ok u
  apply en
  obtain ⟨q,r,pq,rq,hq,hr,qa,ra,rb⟩ := freshen fuel ok.parcel ha hb u.1

  rw [patch n hn _ _ ok.parcel hq u.1 qa pq, ← patch n hn _ _ hr hq ra qa rq]
  exact clear _ (final_ok hn hr) (final_use hn ha ra) (final_use hn hb rb)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
