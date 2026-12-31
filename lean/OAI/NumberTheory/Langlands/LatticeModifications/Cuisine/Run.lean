module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight

import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Flights, within one year

The placed box is functorial on the cube. When placing at a word
and turning the resulting packets into words, it agrees with the
tour: simply the original steps with the spectator prepended.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Cube
open scoped Ac

private theorem seq_one {B : Bench} {r : Graded B.N Grade}
    {a b c : Pkt B.N Grade}
    (f : Mat r B.A a b) (g : Mat r B.A b c)
    (i j k) (h : ∀ l, j = l) :
    (f.seq g).at i k = (f.at i j).seq (g.at j k) := by
  rw [Mat.seq_at, Fintype.sum_eq_single j]
  exact fun l ne => (ne (h l).symm).elim


variable {I : Type} {M : Machine I} {n : ℕ}

def Box.compare (a b : Box M n) (i : I) :=
  ∃ f : ∀ t, Mat (M.R i) (M.bench i).A (a.obj t i) (b.obj t i),
  ∃ g : ∀ t, Mat (M.R i) (M.bench i).A (b.obj t i) (a.obj t i),
    (∀ t, (f t).seq (g t) = Mat.id _ _ _) ∧
    (∀ t, (g t).seq (f t) = Mat.id _ _ _) ∧
    (∀ t u e, (f t).seq ((b.edge t u e).val i) = ((a.edge t u e).val i).seq (f u))

lemma Box.compare.diamond {a b : Box M n} {i : I} (h : a.compare b i)
    (d : a.Diamond i) : b.Diamond i := by
  obtain ⟨f,g,_,r,n⟩ := h
  intro v w y z e e' k k'
  rw [←Mat.id_seq (((b.edge v w e).val i).seq _),
       ←r v, Mat.seq_assoc, ←Mat.seq_assoc (f _), n, Mat.seq_assoc _ (f _), n, ←Mat.seq_assoc _ _ (f z),
      d v w y z e e' k k', Mat.seq_assoc _ _ (f z), ←n, ←Mat.seq_assoc _ (f _), ←n,
      ←Mat.seq_assoc, ←Mat.seq_assoc, r, Mat.id_seq]


namespace Flight

variable (φ : Flight M n) (v : Viewer M)

lemma path_seq {i} (h : (φ.q i).Sound) (k : M.Mask i)
    {t u z} (a : t ≤ u) (b : u ≤ z) :
    ((φ.path a).val i k).seq ((φ.path b).val i k) =
      (φ.path (a.trans b)).val i k := by
  apply Mat.ext
  intro p r
  rw [seq_one ((φ.path a).val i k) _ _ () _ (fun _ => rfl)]
  exact h.seq k a b

lemma box_diamond {i} (h : (φ.q i).Sound) (a : Batch M.N) :
    (φ.box v a).Diamond i := by
  intro t w y z e e' k k'
  have f {t w z : Vtx n} (e : Edge t w) (e' : Edge w z) :
      (((φ.box v a).edge t w e).val i).seq (((φ.box v a).edge w z e').val i)
        = ((φ.path (e.le.trans e'.le)).val i (v.mask i)).wl (a i) := by
    rw [←φ.path_seq h, Mat.wl_seq]
    rfl
  rw [f, f]

section

variable {B : Bench} {r : Graded B.N Grade}

private theorem wrg {X Y : B.N} {g h : Grade}
    (f : Car r B.A g X Y) (Z) (e : g = h) :
    (f.regrade e).whiskL Z = (f.whiskL Z).regrade e := by cases e; rfl

private def lift {g h : Grade} (e : g = h) (X : B.N) :
    Ent r B.A ⟨g,X⟩ ⟨h,X⟩ :=
  e ▸ Ent.id _ _ _

private theorem lift_cancel {g h : Grade} (e : g = h) (X : B.N) :
    (lift (r:=r) e X).seq (lift e.symm X) = Ent.id _ _ _ := by
  cases e
  exact Ent.id_seq _

private theorem lift_edge {X Y : B.N} {g g' h h' d : Grade}
    (a : g = h) (b : g' = h')
    (f : Car r B.A d X Y) (e : d = g' - g) (e' : d = h' - h) :
    (lift a X).seq (y := (⟨h,X⟩ : Atom B.N Grade)) (z := ⟨h',Y⟩) (f.regrade e') =
    Ent.seq (x := ⟨g,X⟩) (f.regrade e) (lift b Y) := by
  cases a; cases b
  simp [lift]

end

theorem compare_tour {s : Station I} {w}
    (h : φ.Valid s w) (A : I → Tokens) (E : Battery M) (B : Vtx n → I → Tokens)
    (align : ∀ᶠ i in s.U.f, ∀ t, deg (A i) + (φ.q i).gain t = deg (B t i)) :
    ∀ᶠ i in s.U.f, (φ.box v (Batch.word A E)).compare (φ.tour B E) i := by
  filter_upwards [h.performs, align] with i perf eq
  refine ⟨fun t _ _ => lift (eq t) _, fun t _ _ => lift (eq t).symm _, ?_, ?_, ?_⟩
  · intro t
    apply Mat.ext
    intro a b
    have : a = b := by cases a; cases b; rfl
    subst b
    rw [Mat.id_same]
    refine (seq_one _ _ _ ?_ _ ?_).trans ?_
    · exact ()
    · intro; rfl
    · exact lift_cancel (eq t) _
  · intro t
    apply Mat.ext
    intro a b
    have : a = b := rfl
    subst b
    rw [Mat.id_same]
    refine (seq_one _ _ _ ?_ _ ?_).trans ?_
    · exact ((),())
    · intro; rfl
    · exact lift_cancel (eq t).symm _
  intro t u e
  apply Mat.ext
  intro p q
  refine (seq_one _ _ _ ?_ _ ?_).trans ?_
  · exact ()
  · intro; rfl
  refine Eq.trans ?_ (seq_one _ _ _ ?_ _ ?_).symm
  rotate_left
  · exact ((),())
  · intro; rfl
  let j := e.step.choose
  obtain ⟨eY,pex⟩ := perf t u e


  let c := (Op.ofStep (φ.f j)).asCar i
  have d : deg (φ.Y j i) =
      (deg (A i) + (φ.q i).gain u) - (deg (A i) + (φ.q i).gain t) := by
    rw [add_sub_add_left_eq_sub]; exact eY
  have d' : deg (φ.Y j i) = deg (B u i) - deg (B t i) := by
    rw [←eq, ←eq]
    exact d
  have lhs : (((φ.tour B E).edge t u e).val i).at () q =
      (c.whiskL (E i)).regrade d' := by
    dsimp [tour, strideBox, strideEdge, Tape.val, Mat.at, rawEdge]
    rw [dite_eq_left d']
    rfl
  have rhs : (((φ.box v (Batch.word A E)).edge t u e).val i).at p ((),()) =
      (c.whiskL (E i)).regrade d := by
    have w := Mat.wl_same ((φ.path e.le).val i (v.mask i)) (Batch.word A E i) () () ()
    refine w.trans ?_
    change Ent.wl _ ((φ.q i).walk (v.mask i) e.le) = _
    rw [Ent.wl, Hop.walk, pex, wrg, Car.regrade_regrade]
    rfl
  rw [lhs, rhs]
  exact lift_edge (eq t) (eq u) (c.whiskL (E i)) _ _


variable {s : Station I} {w : Qty}

/-- Natural sequence of words for the tour. -/
abbrev way (A : I → Tokens) (t : Vtx n) (i : I) := A i ∪ fill φ.Y t i

lemma fill_sub (t i) : fill φ.Y t i ⊆ φ.all i := by
  intro x hx
  obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩

theorem compare_way (h : φ.Valid s w)
    {A} (disj : ∀ᶠ i in s.U.f, Disjoint (A i) (φ.all i)) (E : Battery M) :
    ∀ᶠ i in s.U.f, (φ.box v (Batch.word A E)).compare (φ.tour (φ.way A) E) i := by
  apply compare_tour _ _ h
  filter_upwards [disj,h.gain] with i d g t
  rw [g]
  exact CatWords.add ⟨d.mono_right (φ.fill_sub t i),rfl⟩

theorem diamond_way (v : Viewer M) (h : φ.Valid s w)
    {A} (disj : ∀ᶠ i in s.U.f, Disjoint (A i) (φ.all i)) (E : Battery M) :
    ∀ᶠ i in s.U.f, (φ.tour (φ.way A) E).Diamond i := by
  filter_upwards [h.sound, φ.compare_way v h disj E] with i s c
  exact c.diamond (φ.box_diamond v s _)

end Flight
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
