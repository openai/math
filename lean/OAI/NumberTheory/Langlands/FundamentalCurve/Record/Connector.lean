module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place.PlaceOps

/-!
# Connecting placements

Combinatorics for fc:topos:records. Given finitely many placements,
we construct a placement overlapping each with full multiplicity of
each token. Use transfinite recursion, as in the manuscript's
partition into two parts with full multiplicities.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record
open Cardinal

private theorem chooseDistinct {I X : Type} (P : I → X → Prop)
    (h : ∀ i, #I ≤ #{x // P i x}) :
    ∃ f : I ↪ X, ∀ i, P i (f i) := by
  obtain ⟨o, w, hw⟩ := exists_ord_eq_type_lt I
  have hv (i : I) (g : ∀ j : I, j < i → X) :
      ∃ x, P i x ∧ ∀ j (hj : j < i), x ≠ g j hj := by
    by_contra! hc
    have sub : {x | P i x} ⊆ Set.range (fun j : Set.Iio i => g j j.property) := by
      intro x hx
      obtain ⟨j, hj, e⟩ := hc x hx
      exact ⟨⟨j, hj⟩, e.symm⟩
    exact (mk_Iio_lt i hw).not_ge <|
      (h i).trans ((mk_le_mk_of_subset sub).trans mk_range_le)
  choose r hr using hv
  let f : I → X := wellFounded_lt.fix r
  have hf (i : I) : P i (f i) ∧ ∀ j < i, f i ≠ f j := by
    have hi : f i = _ := wellFounded_lt.fix_eq r i
    rw [hi]
    exact hr i _
  refine ⟨⟨f, ?_⟩, fun i => (hf i).1⟩
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact (hf j).2 _ hlt hij.symm
  exact (hf i).2 _ hgt hij

/-- Schröder–Bernstein preserving labels. -/
private theorem enum {I X T : Type} {a : I → T} {b : X → T}
    (p : Shadow.Place a b) (q : Shadow.Place b a) :
    ∃ e : I ≃ X, ∀ i, b (e i) = a i := by
  obtain ⟨f, hf, he⟩ := Function.Embedding.schroeder_bernstein_of_rel
    p.injective q.injective (fun i x => b x = a i) p.label
    (fun x => (q.label x).symm)
  exact ⟨Equiv.ofBijective f hf, he⟩

variable {κ : Cardinal.{0}}

namespace Rows

/-- Split rows over a finite index set. -/
theorem split (S : Rows κ) (I : Type) [Finite I] [Nonempty I] :
    ∃ e : (I × S.Row) ≃ S.Row, ∀ x, S.label (e x) = S.label x.2 := by
  have card : #(I × S.Row) ≤ κ := by
    simp only [mk_prod, lift_id]
    exact mul_le_of_le S.aleph0_le (mk_lt_aleph0.le.trans S.aleph0_le) S.row_le
  obtain ⟨p⟩ := Shadow.Place.nonempty_of_large (fun x : I × S.Row => S.label x.2) S.label
    (fun t => card.trans_eq (S.fiber_eq t).symm)
  exact enum p ⟨⟨fun j => (Classical.ofNonempty, j), fun _ _ => congrArg Prod.snd⟩, fun _ => rfl⟩

end Rows

variable {R S : Rows κ} {f : S.Token → R.Token}

namespace Placement

theorem inhabited : Nonempty (Placement R S f) :=
  Shadow.Place.nonempty_of_large _ _ fun t => S.row_le.trans_eq (R.fiber_eq t).symm

/-- `Maps p q`: `q` is a restriction of `p`. -/
def Maps (p q : Placement R S f) : Prop := ∃ m : S.Move, p.thenPlace m = q

variable {p q r : Placement R S f}

theorem Maps.refl (p : Placement R S f) : Maps p p := ⟨.refl _, rfl⟩

theorem Maps.trans (a : Maps p q) (b : Maps q r) : Maps p r := by
  obtain ⟨m, rfl⟩ := a
  obtain ⟨n, rfl⟩ := b
  exact ⟨m.thenPlace n, rfl⟩

/-- Decorated row `(x,t)` occurs. -/
def Has (p : Placement R S f) (x : R.Row) (t : S.Token) : Prop :=
  ∃ i, p i = x ∧ S.label i = t

theorem Maps.has (a : Maps p q) {x t} (h : q.Has x t) : p.Has x t := by
  obtain ⟨m, rfl⟩ := a
  obtain ⟨i, e, hi⟩ := h
  exact ⟨m i, e, (m.label i).trans hi⟩

theorem of_has (h : ∀ x t, q.Has x t → p.Has x t) : Maps p q := by
  choose m hm he using (fun i => h _ _ ⟨i, rfl, rfl⟩)
  have inj : Function.Injective m := fun _ _ e => q.injective (by rw [← hm, ← hm, e])
  exact ⟨⟨⟨m, inj⟩, he⟩, Shadow.Place.ext hm⟩

/-- Any predicate on rows accommodating a move is the range of a move. -/
private theorem fill (P : S.Row → Prop) (m : S.Move) (h : ∀ i, P (m i)) :
    ∃ n : S.Move, ∀ i, P i ↔ i ∈ Set.range n := by
  let a : Shadow.Place S.label (fun j : Subtype P => S.label j) :=
    ⟨⟨fun i => ⟨m i, h i⟩, fun _ _ e => m.injective (congrArg Subtype.val e)⟩, m.label⟩
  obtain ⟨e, he⟩ := enum a ⟨⟨Subtype.val, Subtype.val_injective⟩, fun _ => rfl⟩
  refine ⟨⟨⟨_, Subtype.val_injective.comp e.injective⟩, he⟩, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · exact ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  rintro ⟨j, rfl⟩
  exact (e j).property

private theorem manyHas (p : Placement R S f) (t : S.Token) :
    #S.Row ≤ #{x // p.Has x t} := by
  refine (S.row_le.trans_eq (S.fiber_eq t).symm).trans ?_
  refine mk_le_of_injective
    (f := fun i : {i // S.label i = t} => ⟨p i, i, rfl, i.property⟩) ?_
  exact fun _ _ e => Subtype.ext (p.injective (congrArg Subtype.val e))

/-- Nonempty finite diagrams of placements admit a contraction backwards and
forwards by restrictions, compatible on the whole diagram.
For each vertex use a maximal agreement (intersection of decorated subsets)
with a shared placement `z`. -/
theorem contract {I : Type} [Finite I] [Nonempty I] (p : I → Placement R S f) :
    ∃ (z : Placement R S f) (r : I → Placement R S f),
      (∀ i, Maps z (r i)) ∧ (∀ i, Maps (p i) (r i)) ∧
      (∀ i j, Maps (p i) (p j) → Maps (r i) (r j)) := by
  obtain ⟨e, he⟩ := S.split I
  obtain ⟨w, hw⟩ := chooseDistinct
    (fun a x => (p (e.symm a).1).Has x (S.label a)) fun _ => manyHas _ _
  let z : Placement R S f := ⟨w, by
    intro a
    obtain ⟨j, hj, hja⟩ := hw a
    rw [← hj, (p _).label]
    exact congrArg f hja⟩
  -- Restrict z to all rows agreeing with pᵢ.
  let m (i : I) : S.Move :=
    ⟨⟨fun a => e (i, a), fun _ _ h => congrArg Prod.snd (e.injective h)⟩, fun _ => he _⟩
  choose n hn using (fun i => fill (fun a => (p i).Has (z a) (S.label a)) (m i) (by
    intro a
    have h := hw (e (i, a))
    rw [e.symm_apply_apply] at h
    exact h))
  let r i := z.thenPlace (n i)
  have hr (i : I) (x : R.Row) (t : S.Token) :
      (r i).Has x t ↔ z.Has x t ∧ (p i).Has x t := by
    constructor
    · rintro ⟨a, rfl, rfl⟩
      have ha : S.label ((n i) a) = S.label a := (n i).label a
      refine ⟨⟨_, rfl, ha⟩, ?_⟩
      rw [← ha]
      exact (hn i _).mpr ⟨a, rfl⟩
    rintro ⟨⟨a, rfl, rfl⟩, h⟩
    obtain ⟨j, rfl⟩ := (hn i _).mp h
    exact ⟨_, rfl, ((n i).label j).symm⟩
  refine ⟨z, r, fun i => ⟨_, rfl⟩, fun i => of_has fun x t h => ((hr ..).mp h).2, ?_⟩
  exact fun i j ij => of_has fun x t h => by
    rw [hr] at h ⊢
    exact ⟨h.1, ij.has h.2⟩

end Placement

namespace Rows

/-- The monoid of moves has "absorbing summands": by splitting the set of
rows in two, extend any move by identity on the other summand.
In particular its group completion is trivial (`w` becomes one by the
first equation, then so does `m` by the second). -/
theorem absorber (m : S.Move) :
    ∃ u v w : S.Move, w * u = u ∧ w * v = v * m := by
  obtain ⟨e, he⟩ := S.split Bool
  let g (i : Bool) : S.Move := if i then m else .refl _
  let g' (x : Bool × S.Row) := (x.1, g x.1 x.2)
  have inj : Function.Injective g' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain rfl : i = j := congrArg Prod.fst h
    exact Prod.ext rfl ((g i).injective (congrArg Prod.snd h))
  let a (i : Bool) : S.Move :=
    ⟨⟨fun x => e (i, x), fun _ _ h => congrArg Prod.snd (e.injective h)⟩, fun _ => he _⟩
  let w : S.Move := ⟨⟨_, (e.injective.comp inj).comp e.symm.injective⟩, fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    change S.label (e (g' (e.symm (e x)))) = S.label (e x)
    rw [e.symm_apply_apply, he, he]
    exact (g _).label _⟩
  have h (i : Bool) : w * a i = a i * g i := by
    apply Shadow.Place.ext fun x => ?_
    change e (g' (e.symm (e (i, x)))) = e (g' (i, x))
    rw [e.symm_apply_apply]
  exact ⟨_, _, _, h false, h true⟩

end Rows

end OAI.NumberTheory.Langlands.FundamentalCurve.Record
