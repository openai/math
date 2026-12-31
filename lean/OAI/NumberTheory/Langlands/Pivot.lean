module

public import OAI.NumberTheory.Langlands.EntropyTensorBasic
public import OAI.NumberTheory.Langlands.FPi
public import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EN.CapAlg
import Mathlib.Algebra.Group.TransferInstance

/-!
# Splitting finite tensor indices

`pivot_induction` on a finite index type: split off one component, retaining
the others as a subtype (so the other component types, data etc. can simply
be restricted).

`Parts.Pivot` characterizes a gate and residual parts implementing a split.
For additive labels we can choose an additive split.
Use e.g.

```
variable {ι : Type*} [inst : Fintype ι]
...
  classical
  induction ι, inst using pivot_induction generalizing ... with
  | empty => ...
  | pivot ι i ih => ...
```
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

abbrev PivotTail {ι : Type*} (i : ι) := {j // j ≠ i}

open Lab

universe u

section

open Classical in
@[elab_as_elim]
lemma pivot_induction
    {P : (ι : Type u) → [Fintype ι] → Prop}
    (empty : ∀ (ι : Type u) [Fintype ι] [IsEmpty ι], P ι)
    (pivot : ∀ (ι : Type u) [Fintype ι] (i : ι), P (PivotTail i) → P ι)
    (ι : Type u) (inst : Fintype ι) : @P ι inst := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl => exact empty ι
    | inr hn =>
      obtain ⟨i⟩ := hn
      refine pivot ι i (ih _ (h ▸ ?_) _ _ rfl)
      exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)

end

variable {K : LabelKit}

namespace Lab.Parts

variable {ι : Type*} {L R : Lab K} {A : ι → Lab K}

lemma subsingleton [IsEmpty ι] (p : Parts L A) : Subsingleton L :=
  ⟨fun _ _ => p.eq_of_get_eq (fun i => isEmptyElim i)⟩

/-- A gate splitting off the component at one index. -/
structure Pivot (p : Parts L A) (i : ι) (q : Parts R (fun j : PivotTail i => A j))
    (e : Gate L ((A i).prod R)) : Prop where
  fst : ∀ l, (e l).1 = p.get i l
  tail : ∀ (j : PivotTail i) l, q.get j (e l).2 = p.get j l

lemma exists_pivot_gate [Finite ι] (p : Parts L A) (i : ι)
    (q : Parts R (fun j : PivotTail i => A j)) :
    ∃ e, p.Pivot i q e := by
  classical
  let u := (p.equiv.trans (Equiv.piSplitAt i _)).trans
    ((Equiv.refl _).prodCongr q.equiv.symm)
  have h (j) (l) : q.get j (u l).2 = p.get j l :=
    q.get_equiv_symm j (fun k => p.get k l)
  refine ⟨⟨u, (p.isMap i).pair ((q.isMap_iff L (fun l => (u l).2)).mpr ?_)⟩,fun _ => rfl,h⟩
  intro j
  simp only [h]
  exact p.isMap _

lemma exists_pivot [Finite ι] (p : Parts L A) (i : ι) :
    ∃ (R : Lab K) (q : Parts R (fun j : PivotTail i => A j)), ∃ e, p.Pivot i q e := by
  obtain ⟨R,⟨q⟩⟩ := exists_parts (fun j : PivotTail i => A j)
  exact ⟨_,_,p.exists_pivot_gate i q⟩

open EN

variable {i : ι} {p : Parts L A} {q : Parts R (fun j : PivotTail i => A j)}
    {e : Gate L ((A i).prod R)}

lemma Pivot.tens [Fintype ι] [DecidableEq ι] (h : p.Pivot i q e)
    {G : Geo K} (x : ∀ i, State G (A i)) :
    push e (tensPi p x) = x i ⊗ₑ tensPi q (fun j => x j) := by
  rw [push_eq_iff, ← tile_id_eq, tile_push, tile_tens, tile_tensPi, tile_tensPi,
    Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [Gate.symm_symm, id_eq, h.fst, h.tail]

lemma Pivot.prod {L' R' : Lab K} {B : ι → Lab K}
    {p' : Parts L' B} {q' : Parts R' (fun j : PivotTail i => B j)}
    {e' : Gate L' ((B i).prod R')}
    (h : p.Pivot i q e) (h' : p'.Pivot i q' e') :
    (p.prod p').Pivot i (q.prod q') ((e.prod e').trans (.shuffle ..)) where
  fst _ := Prod.ext (h.fst _) (h'.fst _)
  tail _ _ := Prod.ext (h.tail ..) (h'.tail ..)

section Add

/-- Product coordinates respecting addition. -/
def IsAdd (B : ALab K) (A : ι → ALab K) (p : Parts B.lab (fun i => (A i).lab)) : Prop :=
  ∀ i (x y : B), p.get i (x+y) = (p.get i x : A i) + p.get i y

lemma isAdd_fpi {ι : Type} [Finite ι] (A : ι → ALab finiteKit) :
    IsAdd (ALab.fpi A) A (.fpi (fun i => (A i).lab)) := fun _ _ _ => rfl

lemma exists_isAdd [Finite ι] (A : ι → ALab K) :
    ∃ B p, IsAdd B A p := by
  obtain ⟨L,⟨p⟩⟩ := exists_parts (fun i => (A i).lab)
  let e : L ≃ (∀ i, A i) := p.equiv
  let := e.addCommGroup
  have add (i) (x y : L) : p.get i (x+y) = (p.get i x : A i) + p.get i y :=
    p.get_equiv_symm i (e x + e y)
  have neg (i) (x : L) : p.get i (-x) = -(p.get i x : A i) :=
    p.get_equiv_symm i (-e x)
  exact ⟨{ carrier := L
           str := L.str
           plus := (p.isMap_iff (L.prod L) (fun x => x.1 + x.2)).mpr (fun i => by
             simp only [add]
             exact ((p.isMap i).comp (.fst ..)).add (A i) ((p.isMap i).comp (.snd ..)))
           minus := (p.isMap_iff L (fun x => -x)).mpr (fun i => by
             simp only [neg]
             exact (p.isMap i).neg _) }, p, add⟩

lemma IsAdd.pivot [Finite ι] {A : ι → ALab K} {B : ALab K}
    {p : Parts B.lab (fun i => (A i).lab)} (hp : IsAdd B A p) (i : ι) :
    ∃ (C : ALab K) (q : Parts C.lab (fun j : PivotTail i => (A j).lab)),
      ∃ e : Gate B.lab ((A i).prod C).lab, p.Pivot i q e ∧ IsAdd C (fun j : PivotTail i => A j) q ∧
        ∀ x y : B, e (x+y) = @Add.add ((A i).prod C) _ (e x) (e y) := by
  obtain ⟨C,q,hq⟩ := exists_isAdd (fun j : PivotTail i => A j)
  obtain ⟨e,h⟩ := p.exists_pivot_gate i q
  refine ⟨_,_,_,h,hq,fun x y => Prod.ext ?_ (q.eq_of_get_eq (fun j => ?_))⟩
  · change (e _).1 = ((e x).1 : A i) + (e y).1
    rw [h.fst, hp, h.fst, h.fst]
  · change _ = q.get j (((e x).2 : C) + (e y).2)
    rw [h.tail, hp, hq, h.tail, h.tail]

end Add

end Lab.Parts

namespace EN

variable {G : Geo K}

lemma state_unique {L : Lab K} (h : Subsingleton L) (x y : State G L) : x = y := by
  obtain ⟨l⟩ := (inferInstance : Nonempty L)
  let e : Gate L K.unit := ⟨⟨fun _ => (), fun _ => l,
    fun _ => Subsingleton.elim .., fun _ => rfl⟩, .const ..⟩
  exact push_injective e (Subsingleton.elim ..)

lemma symm_add_gate (A B : ALab K) (e : Gate A.lab B.lab)
    (h : ∀ x y : A, e (x+y) = (e x : B) + e y)
    (x y : B) : e.symm (x+y) = (e.symm x : A) + e.symm y :=
  e.injective (by rw [h]; simp)

variable {ι : Type*} [inst : Fintype ι]

lemma caps_tensPi {A : ι → ALab K} {B : ALab K}
    {p : Parts B.lab (fun i => (A i).lab)} (hp : Parts.IsAdd B A p)
    {x : ∀ i, State G (A i).lab} {l u : ℝ} (le : l ≤ u)
    (h : ∀ i, Caps (A i) (x i) l u) :
    Caps B (tensPi p x) l u := by
  classical
  induction ι, inst using pivot_induction generalizing B with
  | empty =>
    rw [state_unique p.subsingleton (tensPi p x) (anchor _ _ l)]
    exact (caps_anchor ..).mono le_rfl le
  | pivot ι i ih =>
    obtain ⟨C,q,e,r,hq,add⟩ := hp.pivot i
    rw [← push_symm_push e (tensPi p x)]

    erw [r.tens x]
    exact ((h i).prod (ih hq (x := fun j => x j) (fun j => h j))).push_add B e.symm
      (symm_add_gate B _ e add)

lemma split_tensPi [Split G] {A B : ι → Lab K} {L M : Lab K}
    (p : Parts L A) (q : Parts M B)
    (x : ∀ i, State G ((A i).prod (B i))) :
    split (tensPi (p.prod q) x) =
      (tensPi p (fun i => (split (x i)).1), tensPi q (fun i => (split (x i)).2)) := by
  classical
  induction ι, inst using pivot_induction generalizing L M with
  | empty => exact Prod.ext (state_unique p.subsingleton ..) (state_unique q.subsingleton ..)
  | pivot ι i ih =>
    obtain ⟨C,p',e,r⟩ := p.exists_pivot i
    obtain ⟨D,q',f,s⟩ := q.exists_pivot i
    have h := congrArg (push (Gate.shuffle ..).symm) ((r.prod s).tens x)
    rw [push_trans, push_symm_push] at h
    have h' := congrArg split h
    rw [Gate.shuffle_symm, Split.grouped, ih, split_push_prod, Prod.mk.injEq] at h'
    exact Prod.ext
      (push_injective e (h'.1.trans (r.tens (fun i => (split (x i)).1)).symm))
      (push_injective f (h'.2.trans (s.tens (fun i => (split (x i)).2)).symm))

end EN
end OAI.NumberTheory.Langlands

