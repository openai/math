module

public import OAI.NumberTheory.Langlands.Probe.Pencil
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Generation by integer-level lines

Thick propagation in one coordinate of a rational pencil. In particular,
if all the lines generate, so do the integer lines (hence also the dyadic
lines). Proof by cubes: for a level between integers, the direction
arrows in the unit-step cube factor through the next integer. The same
factorization applies to *partial totals*. Thus if the total belongs to
the thick subcategory (as holds on the full cube by the Koszul relations),
so do the lower-facet partial totals. Recurse down to the vertex.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pencil

open DG _root_.CategoryTheory Limits Cube

private lemma factor {C : TriCat} {S : C → Prop} (s : C.Thick S)
    {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g)
    (i : X ⟶ W) (j : W ⟶ Y) (e : f = i ≫ j) (w : S W) (z : S Z) : S X := by
  obtain ⟨U, a, u⟩ := C.fiber i
  obtain ⟨V, b, v⟩ := C.cone (a ≫ f)
  have r := s.mid (TriCat.tri.oct_ext u t v) w z
  obtain ⟨c,h⟩ := TriCat.tri.desc v (k := 𝟙 Y)
    (by rw [Category.comp_id, e, ← Category.assoc, TriCat.tri.comp u, zero_comp])
  exact s.left t.ext (s.retract ⟨b,c,h⟩ r) z

section
variable {C : Type} [Category C] [Preadditive C] [Linear ℚ C]

private def emptyIso (X : Vtx 0 ⥤ C) :
    cpx.single C (X.obj ⊥) ≅ tot X :=
  cpx.permIso _ _
    (show Unit ≃ Vtx 0 from ⟨fun _ => ⊥, fun _ => (), fun _ => rfl,
      fun _ => Subsingleton.elim _ _⟩)
    (by rintro ⟨⟩; change 0 = (codim _ : ℤ); simp [codim])
    (fun _ => Iso.refl _)
    (by
      rintro ⟨⟩ ⟨⟩
      change 𝟙 _ ≫ delta X ⊥ ⊥ = 0 ≫ 𝟙 _
      simp [delta, Cube.inc, Cube.sign])

private lemma closed {S : (cpx C).Obj → Prop} (s : (cpx C).triCat.Thick S)
    {n} (X : Vtx n ⥤ C) (h : ∀ v, S (cpx.single C (X.obj v))) : S (tot X) := by
  induction n with
  | zero => exact s.retract (emptyIso X).symm.retract (h _)
  | succ n ih =>
    obtain ⟨g,t⟩ := Cube.tri 0 X
    exact s.right ⟨_,_,t⟩ (ih _ (fun _ => h _)) (ih _ (fun _ => h _))

end

section
variable {C : Type} [Category C] [Preadditive C] [Linear ℚ C] {J : Type} [Fintype J]
  {S : (cpx C).Obj → Prop}

private lemma grid_thick (s : (cpx C).triCat.Thick S)
    (F : (J → ℚ) ⥤ C)
    (r : ℚ) (hr : r ∈ Set.Icc (0 : ℚ) 1)
    (sF : ∀ v : J → ℚ, ∀ m : ℕ, ∑ j, v j = (m : ℚ) + r → S (cpx.single C (F.obj v)))
    {n} (w : Vtx n ⥤ (J → ℚ))
    (low : ∀ a j, 0 ≤ w.obj a j)
    (unit : ∀ a, ∑ j, w.obj a j = (level a : ℚ))
    (thick : S (tot (w ⋙ F))) :
    S (cpx.single C (F.obj 0)) := by
  induction n with
  | zero =>
    have v := s.retract (emptyIso _).retract thick
    change S (cpx.single C (F.obj (w.obj ⊥))) at v
    have h := unit ⊥
    simp [level] at h
    have e : w.obj ⊥ = 0 := funext (fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => low ⊥ j)).mp h j (Finset.mem_univ j))
    rwa [e] at v
  | succ n ih =>
    let p := faceF 0 false ⋙ w
    let q := faceF 0 true ⋙ w
    let m : p ⟶ q := Functor.whiskerRight (link 0) w
    have mm (a) j : p.obj a j ≤ q.obj a j := (m.app a j).le
    have un (b : Bool) (a) : ∑ j, w.obj (face 0 b a) j =
        ((level a + (if b then 1 else 0) : ℕ) : ℚ) := by
      rw [unit]
      have h := level_add_codim a
      have h' := level_add_codim (face 0 b a)
      rw [codim_face] at h'
      congr 1
      cases b <;> simp at h' ⊢ <;> omega
    have up (a) : ∑ j, p.obj a j = (level a : ℚ) := un false a
    apply ih p (fun a j => low _ j) up
    have uq (a) : ∑ j, q.obj a j = ((level a + 1 : ℕ) : ℚ) := un true a
    have d := sub_nonneg.mpr hr.2
    let (x y : J → ℚ) : Subsingleton (x ⟶ y) := ⟨fun _ _ => funext fun _ => Subsingleton.elim ..⟩
    let mid : Vtx n ⥤ (J → ℚ) := {
      obj a j := (1-r) * p.obj a j + r * q.obj a j
      map f j := homOfLE (add_le_add (mul_le_mul_of_nonneg_left (p.map f j).le d)
        (mul_le_mul_of_nonneg_left (q.map f j).le hr.1))
      map_id _ := Subsingleton.elim ..
      map_comp _ _ := Subsingleton.elim ..
    }
    let u : p ⟶ mid := {
      app a j := homOfLE (show _ ≤ (1-r) * _ + _ from by
        linarith [mul_le_mul_of_nonneg_left (mm a j) hr.1])
      naturality _ _ _ := Subsingleton.elim ..
    }
    let v : mid ⟶ q := {
      app a j := homOfLE (show (1-r) * _ + _ ≤ _ from by
        linarith [mul_le_mul_of_nonneg_left (mm a j) d])
      naturality _ _ _ := Subsingleton.elim ..
    }
    obtain ⟨g,t⟩ := Cube.tri 0 (w ⋙ F)
    change (cpx C).triCat.tri ((totFunctor n C).map (Functor.whiskerRight m F)) g at t
    refine factor s t ((totFunctor _ _).map (Functor.whiskerRight u F))
      ((totFunctor _ _).map (Functor.whiskerRight v F)) ?_ ?_ thick
    · rw [show m = u ≫ v from Subsingleton.elim .., Functor.whiskerRight_comp, Functor.map_comp]
      rfl
    · apply closed
      · exact s
      intro a
      apply sF _ (level a)
      simp only [mid, Finset.sum_add_distrib, ← Finset.mul_sum, up, uq, Nat.cast_add, Nat.cast_one]
      ring

end

variable {ι : Type} (d : ι → ℕ)

private def grid (x : ι → ℚ) (i : ι) :
    (Fin (d i + 1) → ℚ) ⥤ Line ℚ d where
  obj a := bundle d (x + axis i (∑ j, a j))
  map {a b} f := (Monom.along d i (b-a) (fun j => sub_nonneg.mpr (f j).le) _ _
    (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, map_sub, add_sub_add_left_eq_sub])).edge
  map_id a := by
    rw [← Monom.edge_id]
    congr 1
    exact Subsingleton.elim ..
  map_comp {a b c} _ _ := by
    rw [← Monom.edge_comp]
    congr 1
    apply Monom.ext
    classical
    let M j := Fin (d j+1) → ℚ
    change Pi.single (M := M) i (c-a) =
      Pi.single (M := M) i (b-a) + Pi.single (M := M) i (c-b)
    rw [← Pi.single_add, add_comm (b-a), sub_add_sub_cancel]

private def weights (i : ι) : Vtx (d i + 1) ⥤ (Fin (d i + 1) → ℚ) where
  obj s := Koszul.weight d i 1 s
  map {s t} f j := homOfLE (by
    have := (f j).le
    unfold Koszul.weight
    revert this
    cases s j <;> cases t j <;> simp)
  map_id _ := funext fun _ => Subsingleton.elim ..
  map_comp _ _ := funext fun _ => Subsingleton.elim ..

private lemma weight_grid (x) (i) :
    weights d i ⋙ grid d x i = koszul d x i zero_le_one := rfl

variable {d} {T : DGCat.{0}} [Stable T] (α : Pencil d T) {S : T.Obj → Prop}

/-- If a thick subcategory contains a forward step-one sequence of lines starting
at distance at most one, it contains this line. -/
lemma thick_offset (s : T.triCat.Thick S) (x : ι → ℚ) (i : ι) {r : ℚ}
    (hr : r ∈ Set.Icc (0 : ℚ) 1)
    (h : ∀ m : ℕ, S (beam α (x + axis i ((m:ℚ)+r)))) : S (beam α x) := by
  let F := (spec ℚ d).read α
  have fe := ((spec ℚ d).under α).exact
  have q : S (F.obj (cpx.single _ ((grid d x i).obj 0))) := by
    refine grid_thick (s.comap fe) _ r hr ?_ (weights d i) ?_ ?_ ?_
    · intro v m e
      change S (beam α (x + axis i (∑ j, v j)))
      rw [e]
      exact h m
    · intro a j
      change 0 ≤ if a j then (1 : ℚ) else 0
      split <;> simp
    · intro a
      simp [level, weights, Koszul.weight]
    · rw [weight_grid]
      exact s.retract ((kills α x i zero_le_one).iso (isZero_zero _)).retract s.zero
  change S (beam α (x + axis i (∑ _ : Fin (d i+1), (0 : ℚ)))) at q
  simpa using q

lemma thick_integer [Finite ι] (s : T.triCat.Thick S) (a : ι → ℚ)
    (h : ∀ x : ι → ℤ, S (beam α (fun i => a i + x i))) (x : ι → ℚ) : S (beam α x) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ t : Finset ι, (∀ i ∉ t, ∃ m : ℤ, x i = a i + m) → S (beam α x) from
    this Finset.univ (by simp)
  intro t
  induction t using Finset.induction_on generalizing x with
  | empty =>
    intro k
    choose m hm using fun i => k i (by simp)
    rw [funext hm]
    exact h m
  | @insert i t _ ih =>
    intro k
    refine thick_offset α s x i (r := _ - (x i - a i))
      ⟨sub_nonneg.mpr (Int.le_ceil _), ?_⟩ ?_
    · linarith [Int.ceil_lt_add_one (x i - a i)]
    intro m
    apply ih
    intro j hj
    rw [Pi.add_apply]
    obtain rfl | w := eq_or_ne j i
    · refine ⟨m + ⌈x j - a j⌉, ?_⟩
      rw [axis_here, Int.cast_add, Int.cast_natCast]
      ring
    · rw [axis_away w, add_zero]
      exact k j (by simp [w,hj])

lemma Generates.integers [Finite ι] {α : Pencil d T}
    (g : Generates α) (s : T.triCat.Thick S)
    (h : ∀ x : ι → ℤ, S (beam α (fun i => x i))) : ∀ X, S X :=
  g S s (thick_integer α s (fun _ => 0) (by simpa using h))

end OAI.NumberTheory.Langlands.Probe.Pencil
