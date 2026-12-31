module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic
import Mathlib.Data.Fintype.BigOperators

/-!
# Whiskering entries

Bifunctoriality on commuting pairs; elementary laws.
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

theorem whiskL_add (Z : N) (f g' : Car R A g X Y) :
    (f + g').whiskL Z = f.whiskL Z + g'.whiskL Z := by
  apply ext; simp [whiskL, arr_add, A.wl_add, Mor.add_seq]

theorem whiskR_add (Z : N) (f g' : Car R A g X Y) :
    (f + g').whiskR Z = f.whiskR Z + g'.whiskR Z := by
  apply ext; simp [whiskR, whiskL_add, arr_add, Mor.add_seq, Mor.seq_add]

theorem whiskL_thenTo (W : N) (f : Car R A g X Y) (t : Car R A h Y Z)
    (e : g+h=k) :
    (f.thenTo t e).whiskL W = (f.whiskL W).thenTo (t.whiskL W) e := by
  apply ext
  simp only [whiskL, arr_thenTo, arr_mk, act, Graded.join]
  streams A [aid _, (tBraid _ _).hom] <;> strings

theorem whiskR_thenTo (W : N) (f : Car R A g X Y) (t : Car R A h Y Z)
    (e : g+h=k) :
    (f.thenTo t e).whiskR W = (f.whiskR W).thenTo (t.whiskR W) e := by
  apply ext
  simp only [whiskR, whiskL, arr_thenTo, arr_mk, act, Graded.join]
  streams A [aid _, (tBraid _ _).hom] <;> strings

/-- Collect two fees. -/
def collect (R : Graded N G) (X Y : N) (e : g+h=k) :
    Mor ((X ⊗ₒ R.v g) ⊗ₒ (Y ⊗ₒ R.v h)) ((X ⊗ₒ Y) ⊗ₒ R.v k) :=
  (tAssoc _ _ _).hom ≫ₐ
  X ◁ₐ ((tAssoc _ _ _).inv ≫ₐ (tBraid _ _).hom ▷ₐ _ ≫ₐ
    (tAssoc _ _ _).hom) ≫ₐ
  (tAssoc _ _ _).inv ≫ₐ (X ⊗ₒ Y) ◁ₐ R.mul e

variable {X' Y' : N}

theorem pair (f : Car R A g X X') (t : Car R A h Y Y') (e : g+h=k) :
    ((f.whiskR Y).thenTo (t.whiskL X') e).arr =
      A.wr f.arr Y ≫ₐ A.wl (X' ⊗ₒ R.v g) t.arr ≫ₐ F.map (collect R X' Y' e) := by
  simp only [whiskR, whiskL, arr_thenTo, arr_mk, act, Graded.join, collect]
  rw [R.braid e ((add_comm h g).trans e)]
  streams A [aid _, aid _] <;> strings

theorem pair' (f : Car R A g X X') (t : Car R A h Y Y') (e : g+h=k) :
    ((t.whiskL X).thenTo (f.whiskR Y') ((add_comm h g).trans e)).arr =
      A.wl X t.arr ≫ₐ A.wr f.arr (Y' ⊗ₒ R.v h) ≫ₐ F.map (collect R X' Y' e) := by
  simp only [whiskR, whiskL, arr_thenTo, arr_mk, act, Graded.join, collect]
  streams A [aid _, aid _] <;> strings

theorem interchange (f : Car R A g X X') (t : Car R A h Y Y') (e : g+h=k)
    (d : h+g=k) (h : A.Commute f.arr t.arr) :
    (f.whiskR Y).thenTo (t.whiskL X') e = (t.whiskL X).thenTo (f.whiskR Y') d := by
  apply ext
  rw [pair, pair' f t e, ← Mor.seq_assoc, h.eq, Mor.seq_assoc]

end Car

namespace Ent
variable {ι : Type*}

theorem wl_add (f g : Ent R A x y) (z) :
    (f+g).wl z = f.wl z + g.wl z := by
  rw [wl, Car.whiskL_add, Car.regrade_add]
  rfl

theorem wl_sum (t : Finset ι) (f : ι → Ent R A x y) (z) :
    (∑ i ∈ t, f i).wl z = ∑ i ∈ t, (f i).wl z :=
  apply_sum_additive _ (fun _ _ => wl_add ..) _ _

theorem wl_id (x z) :
    (id R A x).wl z = id R A _ := by
  rw [id, wl_ofEq, A.wl_aid]
  rfl

theorem wl_seq (f : Ent R A x y) (g : Ent R A y z) (t) :
    (f.seq g).wl t = (f.wl t).seq (g.wl t) := by
  unfold seq wl
  rw [Car.whiskL_thenTo, Car.thenTo_change, Car.regrade_thenTo, Car.thenTo_regrade]

theorem wr_add (f g : Ent R A x y) (z) :
    (f+g).wr z = f.wr z + g.wr z := by
  rw [wr, Car.whiskR_add, Car.regrade_add]
  rfl

theorem wr_sum (t : Finset ι) (f : ι → Ent R A x y) (z) :
    (∑ i ∈ t, f i).wr z = ∑ i ∈ t, (f i).wr z :=
  apply_sum_additive (fun a => wr a z) (fun _ _ => wr_add ..) t f

theorem wr_id (x z) :
    (id R A x).wr z = id R A _ := by
  rw [id, wr_ofEq, A.wr_aid]
  rfl

theorem wr_seq (f : Ent R A x y) (g : Ent R A y z) (t) :
    (f.seq g).wr t = (f.wr t).seq (g.wr t) := by
  unfold seq wr
  rw [Car.whiskR_thenTo, Car.thenTo_change, Car.regrade_thenTo, Car.thenTo_regrade]

theorem interchange {x' y' : Atom N G} (f : Ent R A x x') (g : Ent R A y y')
    (h : A.Commute f.arr g.arr) :
    (f.wr y).seq (g.wl x') = (g.wl x).seq (f.wr y') := by
  unfold seq wl wr
  simp only [Car.regrade_thenTo, Car.thenTo_regrade]
  exact Car.interchange _ _ _ _ h

end Ent

namespace Mat

theorem wl_same (f : Mat R A p q) (r : Pkt N G) (k i j) :
    (f.wl r).at (k,i) (k,j) = (f.at i j).wl (r.term k) := by
  simp only [Mat.at, wl, onlyAt_same]

theorem wr_same (f : Mat R A p q) (r : Pkt N G) (k i j) :
    (f.wr r).at (i,k) (j,k) = (f.at i j).wr (r.term k) := by
  simp only [Mat.at, wr, onlyAt_same]

theorem wl_ne (f : Mat R A p q) (r : Pkt N G) {k l} (i j) (e : k ≠ l) :
    (f.wl r).at (k,i) (l,j) = 0 := by
  simp only [Mat.at, wl, onlyAt_ne _ _ e]

theorem wr_ne (f : Mat R A p q) (r : Pkt N G) {k l} (i j) (e : k ≠ l) :
    (f.wr r).at (i,k) (j,l) = 0 := by
  simp only [Mat.at, wr, onlyAt_ne _ _ e]

variable {s : Pkt N G}

/-- Split a matrix-indexed sum when the packet is a product. -/
theorem split {H : Type*} [AddCommMonoid H] (f : (p.mul q).idx → H) :
    ∑ i, f i = ∑ j, ∑ k, f (j,k) :=
  Fintype.sum_prod_type _

theorem split' {H : Type*} [AddCommMonoid H] (f : (p.mul q).idx → H) :
    ∑ i, f i = ∑ k, ∑ j, f (j,k) :=
  Fintype.sum_prod_type_right _

theorem wl_seq_at (f : Mat R A p q) (g : Mat R A (s.mul q) r) (k i j) :
    ((f.wl s).seq g).at (k,i) j =
      ∑ h, ((f.at i h).wl (s.term k)).seq (g.at (k,h) j) := by
  rw [seq_at, split']
  refine Finset.sum_congr rfl (fun h _ => sum_only k ?_ ?_)
  · rw [wl_same]
  · intro t e
    rw [wl_ne _ _ _ _ e, Ent.zero_seq]

theorem wr_seq_at (f : Mat R A p q) (g : Mat R A (q.mul s) r) (k i j) :
    ((f.wr s).seq g).at (i,k) j =
      ∑ h, ((f.at i h).wr (s.term k)).seq (g.at (h,k) j) := by
  rw [seq_at, split]
  refine Finset.sum_congr rfl (fun h _ => sum_only k ?_ ?_)
  · rw [wr_same]
  · intro t e
    rw [wr_ne _ _ _ _ e, Ent.zero_seq]

theorem wl_add (f g : Mat R A p q) (r) :
    (f+g).wl r = f.wl r + g.wl r := by
  apply ext; rintro ⟨j,u⟩ ⟨k,v⟩; rw [add_at]
  by_cases e : j = k
  · subst k; rw [wl_same, wl_same, wl_same, add_at, Ent.wl_add]
  · simp only [wl_ne _ _ _ _ e, add_zero]

theorem wl_seq (f : Mat R A p q) (g : Mat R A q r) (s) :
    (f.seq g).wl s = (f.wl s).seq (g.wl s) := by
  apply ext; rintro ⟨j,u⟩ ⟨k,v⟩; rw [wl_seq_at]
  by_cases e : j = k
  · subst k
    simp only [wl_same, seq_at, Ent.wl_sum, Ent.wl_seq]
  · simp only [wl_ne _ _ _ _ e, Ent.seq_zero, Finset.sum_const_zero]

theorem wl_id (p s) :
    (id R A p).wl s = id _ _ _ := by
  apply eq_id
  · rintro ⟨u,v⟩; rw [wl_same, id_same, Ent.wl_id]; rfl
  · rintro ⟨j,u⟩ ⟨k,v⟩ h
    by_cases e : j = k
    · subst k
      rw [wl_same, id_ne (h := show u ≠ v from by rintro rfl; exact h rfl), Ent.wl_zero]
    · exact wl_ne _ _ _ _ e

theorem wr_add (f g : Mat R A p q) (r) :
    (f+g).wr r = f.wr r + g.wr r := by
  apply ext; rintro ⟨u,j⟩ ⟨v,k⟩; rw [add_at]
  by_cases e : j = k
  · subst k; rw [wr_same, wr_same, wr_same, add_at, Ent.wr_add]
  · simp only [wr_ne _ _ _ _ e, add_zero]

theorem wr_seq (f : Mat R A p q) (g : Mat R A q r) (s) :
    (f.seq g).wr s = (f.wr s).seq (g.wr s) := by
  apply ext; rintro ⟨u,j⟩ ⟨v,k⟩; rw [wr_seq_at]
  by_cases e : j = k
  · subst k
    simp only [wr_same, seq_at, Ent.wr_sum, Ent.wr_seq]
  · simp only [wr_ne _ _ _ _ e, Ent.seq_zero, Finset.sum_const_zero]

theorem wr_id (p s) :
    (id R A p).wr s = id _ _ _ := by
  apply eq_id
  · rintro ⟨u,v⟩; rw [wr_same, id_same, Ent.wr_id]; rfl
  · rintro ⟨u,j⟩ ⟨v,k⟩ h
    by_cases e : j = k
    · subst k
      rw [wr_same, id_ne (h := show u ≠ v from by rintro rfl; exact h rfl), Ent.wr_zero]
    · exact wr_ne _ _ _ _ e

theorem wr_wl_at (f : Mat R A p q) (g : Mat R A r s) (i j k l) :
    ((f.wr r).seq (g.wl q)).at (i,k) (j,l) =
      ((f.at i j).wr (r.term k)).seq ((g.at k l).wl (q.term j)) := by
  rw [wr_seq_at]
  apply sum_only j
  · rw [wl_same]
  · intro t e; rw [wl_ne _ _ _ _ e.symm, Ent.seq_zero]

theorem wl_wr_at (f : Mat R A p q) (g : Mat R A r s) (i j k l) :
    ((g.wl p).seq (f.wr s)).at (i,k) (j,l) =
      ((g.at k l).wl (p.term i)).seq ((f.at i j).wr (s.term l)) := by
  rw [wl_seq_at]
  apply sum_only l
  · rw [wr_same]
  · intro t e; rw [wr_ne _ _ _ _ e.symm, Ent.seq_zero]

theorem Commute.interchange {f : Mat R A p q} {g : Mat R A r s} (h : f.Commute g) :
    (f.wr r).seq (g.wl q) = (g.wl p).seq (f.wr s) := by
  apply ext; rintro ⟨i,k⟩ ⟨j,l⟩
  rw [wr_wl_at, wl_wr_at]
  exact Ent.interchange _ _ (h i j k l)

end Mat

end OAI.NumberTheory.Langlands.LatticeModifications
