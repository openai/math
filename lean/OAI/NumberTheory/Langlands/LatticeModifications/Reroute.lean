module

public import OAI.NumberTheory.Langlands.LatticeModifications.PktPerm
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Shank

/-!
# Rerouting by ribbons

For naturality of the passive ribbon maps for rebracketing
and braiding. Instead of unwrapping many dependent grade
transports, we compute using carrier descriptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}
variable {x y z : Atom N G} {p q r : Pkt N G}

namespace Car

/-- Agreement of two presentations of a carrier, even if grades
don't match definitionally. -/
def Like (f : Car R A g X Y) (f' : Car R A h X Y) :=
  ∃ e : g = h, f.regrade e = f'

namespace Like
variable {f : Car R A g X Y} {f' : Car R A h X Y}

theorem refl (f : Car R A g X Y) : f.Like f :=
  ⟨rfl,rfl⟩

theorem eq {t : Car R A g X Y} (h : f.Like t) : f = t :=
  h.choose_spec

theorem trans {t : Car R A k X Y} (h : f.Like f') (d : f'.Like t) : f.Like t := by
  rcases h with ⟨rfl,rfl⟩
  exact d

theorem symm (h : f.Like f') : f'.Like f := by
  rcases h with ⟨rfl,rfl⟩
  exact refl _

theorem regrade (h : f.Like f') (e : g=k) :
    (f.regrade e).Like f' := by cases e; exact h

theorem thenTo {a b c : G} {t : Car R A a Y Z} {t' : Car R A b Y Z}
    (l : f.Like f') (r : t.Like t') (p : g+a=k) (q : h+b=c) :
    (f.thenTo t p).Like (f'.thenTo t' q) := by
  rcases l with ⟨rfl,rfl⟩
  rcases r with ⟨rfl,rfl⟩
  cases p; cases q
  exact refl _

theorem seq {y₀ : Ent R A x y} {t : Ent R A y z}
    {u : Car R A g x.aux y.aux} {v : Car R A h y.aux z.aux}
    (l : y₀.Like u) (r : t.Like v) (e : g+h=k) :
    (y₀.seq t).Like (u.thenTo v e) :=
  thenTo l r _ _

theorem whiskL (h : f.Like f') (Z : N) :
    (f.whiskL Z).Like (f'.whiskL Z) := by
  rcases h with ⟨rfl,rfl⟩; exact refl _

theorem whiskR (h : f.Like f') (Z : N) :
    (f.whiskR Z).Like (f'.whiskR Z) := by
  rcases h with ⟨rfl,rfl⟩; exact refl _

variable {f : Ent R A x y} {f' : Car R A g x.aux y.aux}

theorem wl (h : f.Like f') (z : Atom N G) :
    (f.wl z).Like (f'.whiskL z.aux) :=
  (whiskL h _).regrade _

theorem wr (h : f.Like f') (z : Atom N G) :
    (f.wr z).Like (f'.whiskR z.aux) :=
  (whiskR h _).regrade _

end Like

variable (R A)
theorem like_ofEq (e : x.g = y.g) (m : Mor (F x.aux) (F y.aux)) :
    (Ent.ofEq R A e m).Like (pure R A m) :=
  (Like.refl _).regrade _

end Car

theorem Ent.square {x' y' : Atom N G}
    {s : Ent R A x x'} {t : Ent R A y y'}
    {i : Mor (F x.aux) (F x'.aux)} {j : Mor (F y.aux) (F y'.aux)}
    {f : Ent R A x y} {d : Ent R A x' y'}
    {F₁ : Car R A g x.aux y.aux} {F₂ : Car R A g x'.aux y'.aux}
    (a : s.Like (Car.pure R A i)) (b : t.Like (Car.pure R A j))
    (lf : f.Like F₁) (ld : d.Like F₂)
    (eq : i ≫ₐ F₂.arr = F₁.arr ≫ₐ A.wr j (R.v g)) :
    s.seq d = f.seq t := by
  have lhs := a.seq ld (zero_add g)
  have rhs := lf.seq b (add_zero g)
  have E : (Car.pure R A i).thenTo F₂ (zero_add g) =
      F₁.thenTo (Car.pure R A j) (add_zero g) := by
    apply Car.ext
    rw [Car.arr_thenTo, Car.arr_thenTo, Car.arr_pure, Mor.seq_assoc,
      Car.eta_act, Car.act_pure, eq]
  rw [E] at lhs
  exact (lhs.trans rhs.symm).eq

namespace PktPerm
variable (R A) (d : PktPerm p q)

theorem hom_same (i) :
    (d.hom R A).at i (d.reindex i) = d.forth R A i :=
  Mat.rows_same ..

theorem inv_same (i) :
    (d.inv R A).at (d.reindex i) i = d.back R A i :=
  Mat.cols_same ..

theorem hom_inv : (d.hom R A).seq (d.inv R A) = Mat.id _ _ _ := by
  apply Mat.eq_id
  · intro i
    rw [hom, Mat.rows_seq_at, inv_same, forth, back, Ent.ofEq_seq, ← F.map_seq,
      IsoA.hom_inv, AF.map_aid]
    rfl
  · intro i j e
    rw [hom, Mat.rows_seq_at, inv, Mat.cols_ne (h := (d.reindex.injective.ne e).symm),
      Ent.seq_zero]

variable {R A}

/-- Evaluate an entry after a ribbon. -/
theorem seq_hom_at (f : Mat R A r p) (i j) :
    (f.seq (d.hom R A)).at i (d.reindex j) =
      (f.at i j).seq (d.forth R A j) := by
  rw [Mat.seq_at]; apply sum_only j
  · rw [hom_same]
  · intro t ht
    rw [hom, Mat.rows_ne (h := d.reindex.injective.ne ht.symm), Ent.seq_zero]

variable (R A)

theorem inv_hom : (d.inv R A).seq (d.hom R A) = Mat.id _ _ _ := by
  apply Mat.eq_id
  · intro j
    obtain ⟨i,rfl⟩ := d.reindex.surjective j
    rw [seq_hom_at, inv_same, back, forth, Ent.ofEq_seq, ← F.map_seq,
      IsoA.inv_hom, AF.map_aid]
    rfl
  · intro i j e
    obtain ⟨k,rfl⟩ := d.reindex.surjective j
    rw [seq_hom_at, inv, Mat.cols_ne (h := e.symm), Ent.zero_seq]

theorem like_forth (i) :
    (d.forth R A i).Like (Car.pure R A (F.map (d.iso i).hom)) :=
  Car.like_ofEq ..

variable {R A} {p' q' r' : Pkt N G}

theorem natural (d : PktPerm p p') (e : PktPerm q q')
    {f : Mat R A p q} {g : Mat R A p' q'}
    (h : ∀ i j, (d.forth R A i).seq (g.at (d.reindex i) (e.reindex j)) =
      (f.at i j).seq (e.forth R A j)) :
    (d.hom R A).seq g = f.seq (e.hom R A) := by
  apply Mat.ext; intro i j
  obtain ⟨j,rfl⟩ := e.reindex.surjective j
  rw [seq_hom_at, hom, Mat.rows_seq_at, h]

theorem left_nat (f : Mat R A p p') :
    ((left p).hom R A).seq f = (f.wl _).seq ((left p').hom R A) := by
  apply natural
  rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  rw [Mat.wl_same]
  apply Ent.square (like_forth ..) (like_forth ..)
    ((Car.Like.refl _).wl _) (Car.Like.refl _)
  simp only [left, Car.whiskL, Car.arr_mk]
  streams A [aid _] <;> strings

theorem right_nat (f : Mat R A p p') :
    ((right p).hom R A).seq f = (f.wr _).seq ((right p').hom R A) := by
  apply natural
  rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  rw [Mat.wr_same]
  apply Ent.square (like_forth ..) (like_forth ..)
    ((Car.Like.refl _).wr _) (Car.Like.refl _)
  simp only [right, Car.whiskR, Car.whiskL, Car.arr_mk]
  streams A [aid _] <;> strings

theorem braid_left (f : Mat R A p p') (q) :
    ((braid p q).hom R A).seq (f.wl _) = (f.wr q).seq ((braid p' q).hom R A) := by
  apply natural
  rintro ⟨i,j⟩ ⟨k,l⟩
  change Ent.seq _ ((f.wl _).at (j,i) (l,k)) = _
  by_cases e : j = l
  · subst l; rw [Mat.wl_same, Mat.wr_same]
    refine Ent.square (like_forth ..) (like_forth ..)
      ((Car.Like.refl _).wr _) ((Car.Like.refl _).wl _) ?_
    simp only [braid, Car.whiskR, Car.whiskL, Car.arr_mk]
    streams A [aid _] <;> strings
  · rw [Mat.wl_ne _ _ _ _ e, Mat.wr_ne _ _ _ _ e, Ent.zero_seq, Ent.seq_zero]

theorem braid_right (p) (f : Mat R A q q') :
    ((braid p q).hom R A).seq (f.wr _) = (f.wl p).seq ((braid p q').hom R A) := by
  apply natural
  rintro ⟨j,i⟩ ⟨l,k⟩
  change Ent.seq _ ((f.wr _).at (i,j) (k,l)) = _
  by_cases e : j = l
  · subst l; rw [Mat.wr_same, Mat.wl_same]
    refine Ent.square (like_forth ..) (like_forth ..)
      ((Car.Like.refl _).wl _) ((Car.Like.refl _).wr _) ?_
    simp only [braid, Car.whiskR, Car.whiskL, Car.arr_mk]
    streams A [aid _] <;> strings
  · rw [Mat.wr_ne _ _ _ _ e, Mat.wl_ne _ _ _ _ e, Ent.zero_seq, Ent.seq_zero]

theorem assoc_mid (p) (f : Mat R A q q') (r) :
    ((assoc p q r).hom R A).seq ((f.wr r).wl p) =
      ((f.wl p).wr r).seq ((assoc p q' r).hom R A) := by
  apply natural
  rintro ⟨⟨i,j⟩,k⟩ ⟨⟨a,b⟩,c⟩
  change Ent.seq _ (((f.wr r).wl p).at (i,j,k) (a,b,c)) = _
  by_cases x : i = a <;> by_cases y : k = c
  · subst a c
    rw [Mat.wl_same, Mat.wr_same, Mat.wr_same, Mat.wl_same]
    refine Ent.square (like_forth ..) (like_forth ..)
      (((Car.Like.refl _).wl _).wr _) (((Car.Like.refl _).wr _).wl _) ?_
    simp only [assoc, Car.whiskR, Car.whiskL, Car.arr_mk]
    streams A [(tBraid _ _).hom] <;> strings

-- off-diagonal
  · subst a
    rw [Mat.wl_same, Mat.wr_ne _ _ _ _ y, Mat.wr_ne _ _ _ _ y, Ent.wl_zero,
      Ent.zero_seq, Ent.seq_zero]
  · subst c
    rw [Mat.wr_same, Mat.wl_ne _ _ _ _ x, Mat.wl_ne _ _ _ _ x, Ent.wr_zero,
      Ent.zero_seq, Ent.seq_zero]
  · rw [Mat.wl_ne _ _ _ _ x, Mat.wr_ne _ _ _ _ y, Ent.zero_seq, Ent.seq_zero]

theorem assoc_left (f : Mat R A p p') (q r) :
    ((assoc p q r).hom R A).seq (f.wr _) =
      ((f.wr q).wr r).seq ((assoc p' q r).hom R A) := by
  apply natural
  rintro ⟨⟨i,j⟩,k⟩ ⟨⟨a,b⟩,c⟩
  change Ent.seq _ ((f.wr (q.mul r)).at (i,j,k) (a,b,c)) = _
  by_cases y : k = c
  · subst c; rw [Mat.wr_same]
    by_cases x : j = b
    · subst b; rw [Mat.wr_same, Mat.wr_same]
      refine Ent.square (like_forth ..) (like_forth ..)
        (((Car.Like.refl _).wr _).wr _) ((Car.Like.refl _).wr _) ?_
      simp only [assoc, Car.whiskR, Car.whiskL, Car.arr_mk]
      streams A [aid _] <;> strings
    · rw [Mat.wr_ne _ _ _ _ (fun h => x (congrArg Prod.fst h)),
        Mat.wr_ne _ _ _ _ x, Ent.wr_zero, Ent.zero_seq, Ent.seq_zero]
  · rw [Mat.wr_ne _ _ _ _ (fun h => y (congrArg Prod.snd h)), Mat.wr_ne _ _ _ _ y,
      Ent.zero_seq, Ent.seq_zero]

theorem assoc_right (p q) (f : Mat R A r r') :
    ((assoc p q r).hom R A).seq ((f.wl q).wl p) =
      (f.wl (p.mul q)).seq ((assoc p q r').hom R A) := by
  apply natural
  rintro ⟨⟨i,j⟩,k⟩ ⟨⟨a,b⟩,c⟩
  change Ent.seq _ (((f.wl q).wl p).at (i,j,k) (a,b,c)) = _
  by_cases x : i = a
  · subst a; rw [Mat.wl_same]
    by_cases y : j = b
    · subst b; rw [Mat.wl_same, Mat.wl_same]
      refine Ent.square (like_forth ..) (like_forth ..)
        ((Car.Like.refl _).wl _) (((Car.Like.refl _).wl _).wl _) ?_
      simp only [assoc, Car.whiskL, Car.arr_mk]
      streams A [(tBraid _ _).hom] <;> strings
    · rw [Mat.wl_ne _ _ _ _ y, Ent.wl_zero,
        Mat.wl_ne _ _ _ _ (fun h => y (congrArg Prod.snd h)), Ent.zero_seq, Ent.seq_zero]
  · rw [Mat.wl_ne _ _ _ _ x, Mat.wl_ne _ _ _ _ (fun h => x (congrArg Prod.fst h)),
      Ent.zero_seq, Ent.seq_zero]

end PktPerm

end OAI.NumberTheory.Langlands.LatticeModifications
