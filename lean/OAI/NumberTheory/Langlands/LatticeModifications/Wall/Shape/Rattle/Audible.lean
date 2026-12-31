module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Cold
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas

/-!
# Exchange of wall atlas matrices

For a rattle (one adjacent swap per slot, or none):

* `Joins`: two atlas points are related by exchange squares; depends on
  inputs at hot legs only.
* `Rivets`: a relation on the two actors; defined independently of tags
  (doesn't include fit).
* `Matches`: inputs agree up to the panel permutation.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open CategoryTheory
open Profile Exchange

variable {R : Roster} {S : Shape R} (r : S.Rattle)
  {A B : R.Alg} {q : S.inputs A} {q' : r.dst.inputs A}
  {l m : ℕ∞}

def Matches (q : S.inputs A) (q' : r.dst.inputs A) : Prop :=
  ∀ i, q i = q' (r.perm i)

def Joins (q : S.inputs A) (x : S.atlas m A) (y : r.dst.atlas m A) : Prop :=
  ∀ i, (r.tip i).Joins (fun j => S.tags m q ⟨i,j⟩) (x i) (y i)

structure Rivets (u : S.Actor m A) (v : r.dst.Actor m A) : Prop where
  cool (i) (j : (S.profile i).Leg) : (r.tip i).Cool j →
    (u i).1 (.inl j) = (v i).1 (.inl ((r.tip i).leg j))
  aux (i j) : (u i).1 (.inr j) = (v i).1 (.inr j)
  close (i) : (u i).2 = (v i).2

def square {i : R.I} {a} (h : (r.tip i).info = some a)
    (x : S.atlas m A) (y : r.dst.atlas m A) : Square R.n R.E (R.Jet m A) :=
  (r.tip i).square h (x i) (y i)

variable {r} {x : S.atlas m A} {y : r.dst.atlas m A}
  {u : S.Actor m A} {v : r.dst.Actor m A}

lemma Matches.tags (h : r.Matches q q') (m : ℕ∞) (i : R.I) (j) :
    S.tags m q ⟨i,j⟩ = r.dst.tags m q' ⟨i,(r.tip i).panel j⟩ :=
  congrArg (R.tag m) (h _)

lemma Matches.map (h : r.Matches q q') (f : A ⟶ B) :
    r.Matches (S.inputs.map f q) (r.dst.inputs.map f q') :=
  fun i => congrArg (R.line.map f) (h i)

lemma Matches.symm (h : r.Matches q q') : r.symm.Matches q' q := by
  intro i
  rw [symm_perm,h,r.perm.apply_symm_apply]

lemma Joins.map (j : r.Joins q x y) (f : A ⟶ B) :
    r.Joins (S.inputs.map f q) ((S.atlas m).map f x) ((r.dst.atlas m).map f y) :=
  fun i => (j i).map (R.jetMap m f) (fun _ => R.map_tag ..)

lemma Joins.forget (j : r.Joins q x y) (h : l ≤ m) :
    r.Joins q ((S.forget h).app x) ((r.dst.forget h).app y) :=
  fun i => (j i).map (JetRing.lower h) (fun _ => R.lower_tag ..)

lemma Joins.symm (j : r.Joins q x y) (eq : r.Matches q q') :
    r.symm.Joins q' y x := fun i => (j i).symm (eq.tags m i)

section
variable {i : R.I} {a} (h : (r.tip i).info = some a)

lemma Joins.valid (j : r.Joins q x y) :
    (r.square h x y).Valid a.x a.y (S.tags m q (r.left h)) (S.tags m q (r.right h)) :=
  (j i).valid h

lemma square_map (f : A ⟶ B) :
    r.square h ((S.atlas m).map f x) ((r.dst.atlas m).map f y) =
      (r.square h x y).map (R.jetMap m f) :=
  Tip.square_map h ..

lemma square_forget (le : l ≤ m) :
    r.square h ((S.forget le).app x) ((r.dst.forget le).app y) =
      (r.square h x y).map (JetRing.lower le) :=
  Tip.square_map h ..

end

lemma Joins.congr (j : r.Joins q x y) {q₂}
    (e : ∀ i a (h : (r.tip i).info = some a),
      q (r.left h) = q₂ (r.left h) ∧ q (r.right h) = q₂ (r.right h)) :
    r.Joins q₂ x y := by
  intro i
  refine ⟨(j i).cold,(j i).aux,?_⟩
  intro a h
  have hv := j.valid h
  simp only [tags,(e i a h).1,(e i a h).2] at hv
  exact hv

lemma Rivets.one : r.Rivets (1 : S.Actor m A) 1 :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma Rivets.inv (h : r.Rivets u v) : r.Rivets u⁻¹ v⁻¹ :=
  ⟨fun i j c => congrArg Inv.inv (h.cool i j c), fun i j => congrArg Inv.inv (h.aux i j),
    fun i => congrArg Inv.inv (h.close i)⟩

lemma Rivets.mul (h : r.Rivets u v) {u' v'} (h' : r.Rivets u' v') :
    r.Rivets (u*u') (v*v') :=
  ⟨fun i j c => congrArg₂ (· * ·) (h.cool i j c) (h'.cool i j c),
    fun i j => congrArg₂ (· * ·) (h.aux i j) (h'.aux i j),
    fun i => congrArg₂ (· * ·) (h.close i) (h'.close i)⟩

private lemma rivets_map' (h : r.Rivets u v) (f : R.Jet m A →+* R.Jet l B) :
    r.Rivets (Changes.map f u) (Changes.map f v) :=
  ⟨fun i j c => congrArg (Prod.map (Gauge.map f) (Gauge.map f)) (h.cool i j c),
    fun i j => congrArg (Prod.map (Gauge.map f) (Gauge.map f)) (h.aux i j),
    fun i => congrArg (Gauge.map f) (h.close i)⟩

lemma Rivets.map (h : r.Rivets u v) (f : A ⟶ B) :
    r.Rivets (Actor.map f u) (Actor.map f v) :=
  rivets_map' h _

lemma Rivets.lower (h : r.Rivets u v) (le : l ≤ m) :
    r.Rivets (Actor.lower le u) (Actor.lower le v) :=
  rivets_map' h _

lemma rivets_iff (hu : u.Fits q) (hv : v.Fits q') :
    r.Rivets u v ↔ ∀ i,
      (r.tip i).Rivets (Changes.Fit.actor hu i) (Changes.Fit.actor hv i) :=
  ⟨fun g i => ⟨g.cool i,g.aux i,g.close i⟩,
   fun g => ⟨fun i => (g i).cool,fun i => (g i).aux,fun i => (g i).close⟩⟩

lemma Rivets.symm (h : r.Rivets u v) : r.symm.Rivets v u := by
  refine ⟨?_,fun i j => (h.aux i j).symm,fun i => (h.close i).symm⟩
  intro i j c
  let k := (r.tip i).symm.leg j
  have ck : (r.tip i).Cool k := by
    rw [show k.val = _ from c.val]
    exact ((r.tip i).symm_cool _).mp c
  let val (j : (r.tip i).dst.Leg) :
      Gauge R.n R.E (R.Jet m A) × Gauge R.n R.E (R.Jet m A) := (v i).1 (.inl j)
  exact (congrArg val ((r.tip i).leg.apply_symm_apply j).symm).trans
    (h.cool i k ck).symm

lemma exists_joins
    (d : ∀ i a, (r.tip i).info = some a → Square R.n R.E (R.Jet m A))
    (hd : ∀ i a h,
      (d i a h).Valid a.x a.y (S.tags m q (r.left h)) (S.tags m q (r.right h)))
    (hg : ∀ i a h,
      (d i a h).g = (x i).before (.inl ((r.tip i).snd h))) :
    ∃ y, r.Joins q x y ∧ ∀ i a h, r.square h x y = d i a h := by
  have slot (i) : ∃ y,
      (r.tip i).Joins (fun j => S.tags m q ⟨i,j⟩) (x i) y ∧
      ∀ a h, (r.tip i).square h (x i) y = d i a h := by
    obtain ⟨_|a,e⟩ : ∃ z, (r.tip i).info = z := ⟨_,rfl⟩
    · obtain ⟨y,g⟩ := Tip.joins_none e (fun j => S.tags m q ⟨i,j⟩) (x i)
      exact ⟨y,g,fun _ h => False.elim (by rw [e] at h; contradiction)⟩
    · obtain ⟨y,g,k⟩ := Tip.joins_some (tag := fun j => S.tags m q ⟨i,j⟩)
        e (x i) _ (hd i a e) (hg i a e)
      refine ⟨y,g,?_⟩
      intro b h
      obtain rfl : a = b := Option.some.inj (e.symm.trans h)
      exact k
  choose y g k using slot
  exact ⟨y,g,k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
